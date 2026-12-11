import KrakenRefinement.Model.Forms.Vex.MoveMem
import KrakenRefinement.Model.Forms.Vex.MoveA

/-!
# The VEX.256 store to memory (`VEX.L = 1`), model side (after the I-7 fix)

Until round 4 stage P4 the model wrote the low 16 bytes of a ymm register and 16 zero bytes for a
VEX.256 store (issue I-7, `Model/Forms/Vex/StoreI7.lean`). With the translator fix
(REGEN-2026-NOTES item 21) `wme_size` takes a 256-bit value and the store writes all 32 bytes:

* `memKey_add_inj32`, `getElem?_wrN32_self`: the 32 keys of a 32-byte write are distinct;
* `wml256_run`: the 32-byte write (the model's `app_view` branch), as `wrN 32`;
* `wme_size32_run`: the 32-byte effective-address write without an alignment check;
* `vmov_b_mem_run_y` (`VEX 11`/`7F`, `vmovups`/`vmovdqu [m], ymm`): the 32 bytes at `ea` are read
  (the value is dropped), then the low 256 bits of `zmm[reg]` (`ymmVal`) are written there, and
  `rip` advances past the displacement. The VEX.L = 0 twin is `vmov_b_mem_run`;
* `vmova_b_mem_run_y` (`VEX 29`/`66 7F`, `vmovaps`/`vmovdqa [m], ymm`): the same, from the
  aligned-move handler, which does not check the alignment in user mode with `AC` clear (as at
  VEX.L = 0, `vmova_b_mem_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

theorem memKey_add_inj32 (x : BitVec 64) {j k : Nat} (hj : j < 32) (hk : k < 32)
    (h : memKey (x + BitVec.ofNat 64 j) = memKey (x + BitVec.ofNat 64 k)) : j = k := by
  rw [memKey_add_ofNat x (by omega), memKey_add_ofNat x (by omega)] at h
  omega

theorem getElem?_wrN32_self (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64)
    (v : BitVec (8 * 32)) {j : Nat} (hj : j < 32) :
    (wrN 32 m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := 32) v j) :=
  getElem?_wbMem_self m _ _ 32 (fun _ ha _ hb => memKey_add_inj32 x ha hb) hj

/-- The low 256 bits of `ymm[d]` in the model's register file `Z`. -/
def ymmVal (Z : Vector (BitVec 512) 32) (d : BitVec 4) : BitVec 256 :=
  (Z[d.toNat]'(by omega)).setWidth 256

variable [SailChoice]

theorem wml256_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 31, Canonical (x + BitVec.ofNat 64 k)) (v : BitVec 256) :
    (wml256 (x.setWidth 48) v).run σ = .ok () { σ with mem := wrN 32 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h31 := (canonical_iff _).1 (hc 31 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h31
  have hx := (canonical_iff _).1 hc0
  have e31 : (bits_of_int (31 + x.toInt) 49).toInt = 31 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [wml256, run_bind, canonical_address_p_run, ht, e31]
  have h31' : -(2^47 : Int) ≤ 31 + x.toInt ∧ 31 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h31', assert_true_run,
    ↓reduceIte]
  rw [run_bind, readReg_run h.app_view]
  simp only [↓reduceIte]
  rw [wb_run 32 _ _ v h.app_view hrip]
  · simp only [wrN, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

/-- The 32-byte effective-address write without an alignment check. -/
theorem wme_size32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 31, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 256) (kw) :
    (wme_size .Mode_64bit 32 x seg v false kw).run σ =
      .ok () { σ with mem := wrN 32 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int ((v.toNatInt : Nat) : Int) 256 = v := by
    rw [BitVec.toNatInt, bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 32 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wml_size, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    address_aligned_p32_run, BitVec.truncate_eq_setWidth]
  exact wml256_run h hrip hc _

/-- The store handler (`VEX 11`/`7F`) at VEX.L = 1 with a memory destination: the 32 bytes at
`ea` are read (the value is dropped), then the low 256 bits of `zmm[reg]` are written there, and
`rip` advances past the displacement. -/
theorem vmov_b_mem_run_y {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 1#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 31, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 32, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovups_vmovupd_vmovdqu_vex_b .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 32 σ.mem ea (ymmVal Z
                 (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)) } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have hrd := fun seg hs => operand_zmm_mem_run (n := n) h 3 32 seg
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (rme_size32_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  have hw := fun seg hs => wme_size32_run h hrip hcea seg hs
    ((Z[iR.toNat]'(by omega)).setWidth 256) { mem_ptr? := false }
  have hv : bits_of_int (((BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      ((Z[iR.toNat]'(by omega)).setWidth 256) 512) 256)).toNat : Nat) : Int) 256 =
      (Z[iR.toNat]'(by omega)).setWidth 256 := by
    rw [bits_of_int_toNatInt_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]
  simp only [x86_vmovups_vmovupd_vmovdqu_vex_b, run_bind, select_segment_register_pf hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c32, t32,
    zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

/-- The store handler (`VEX 29`/`66 7F`) at VEX.L = 1 with a memory destination: the 32 bytes at
`ea` are read (the value is dropped), then the low 256 bits of `zmm[reg]` are written there, and
`rip` advances past the displacement. -/
theorem vmova_b_mem_run_y {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 1#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 31, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 32, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovaps_vmovapd_vmovdqa_vex_b .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 32 σ.mem ea (ymmVal Z
                 (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)) } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have hrd := fun seg hs => operand_zmm_mem_run_ac (n := n) h 3 32 seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (rme_size32_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  have hw := fun seg hs => wme_size32_run h hrip hcea seg hs
    ((Z[iR.toNat]'(by omega)).setWidth 256) { mem_ptr? := false }
  have hv : bits_of_int (((BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      ((Z[iR.toNat]'(by omega)).setWidth 256) 512) 256)).toNat : Nat) : Int) 256 =
      (Z[iR.toNat]'(by omega)).setWidth 256 := by
    rw [bits_of_int_toNatInt_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]
  simp only [x86_vmovaps_vmovapd_vmovdqa_vex_b, run_bind, select_segment_register_pf hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c32, t32,
    zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

end KrakenRefinement.Model.Vex
