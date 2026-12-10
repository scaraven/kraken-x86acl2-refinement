import KrakenRefinement.Model.Forms.Vex.Move
import KrakenRefinement.Model.Forms.Sse.MoveMem
import KrakenRefinement.Model.Forms.Vex.Mem
import KrakenRefinement.Model.Forms.Vex.DecodeMem

/-!
# C-1 `vmovups`/`vmovdqu` with a memory operand, model side

The two VEX move handlers of `Model/Forms/Vex/Move.lean` at mod ≠ 11, after decode, from an
effective-address run `hea` (any ModRM/SIB/displacement form, `n` displacement bytes):

* `operand_zmm_mem_run`: `x86_operand_from_modr_m_and_sib_bytes` at register type 2/3 on a memory
  operand: the `nb` bytes at `ea` (16 or 32), read without an alignment check (`inst_ac? = false`
  in both handlers);
* `vmov_a_mem_run` (load, `VEX 10`/`6F`): `zmm[reg]` gets the bytes read, zero-extended from 128
  (VEX.L = 0) or 256 (VEX.L = 1) bits;
* `vmov_b_mem_run` (store, `VEX 11`/`7F`) at VEX.L = 0: the handler first reads the 16
  destination bytes (and drops the value), then writes the low 128 bits of `xmm[reg]` there. The
  VEX.L = 1 store is stated in `Model/Forms/Vex/StoreY.lean` (`vmov_b_mem_run_y`): until the
  round 4 stage P4 translator fix it wrote the low 128 bits and 16 zero bytes (issue I-7).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- The model state after a VEX load of `v` into `zmm[d]` (bits from `B` up cleared) and
`rip := x`. -/
def vecLoad (σ : XState) (Z : Vector (BitVec 512) 32) (d : BitVec 4) {B : Nat} (v : BitVec B)
    (x : BitVec 64) : XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat (Sail.BitVec.zeroExtend v 512)
      (by omega))).insert .rip x }

theorem operand_zmm_mem_run {σ : XState} (h : UserMode64 σ) (rt nb seg : Nat)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit nb ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit rt nb false false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

omit [SailChoice] in
theorem truncate_zeroExtend_256 (w : BitVec 256) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend w 512) 256 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]

/-- The load handler (`VEX 10`/`6F`) with a memory source: `zmm[reg]` gets the low `lBits d.l`
bits of `w`, the `rme_size` result at operand size 16 (VEX.L = 0) or 32 (VEX.L = 1), with the
bits above cleared; then `rip` advances past the displacement. -/
theorem vmov_a_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    {w : BitVec 256} (hr : ∀ seg, (seg == 4 || seg == 5) = false →
      (rme_size .Mode_64bit (if d.l = 1#1 then 32 else 16) ea seg ":R" false
        { mem_ptr? := false }).run σ = .ok w σ)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovups_vmovupd_vmovdqu_vex_a .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      (vecLoad σ Z (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)
        (w.setWidth (lBits d.l)) (pc + BitVec.ofNat 64 (L + n))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have hrd := fun rt seg hs => operand_zmm_mem_run (n := n) h rt _ seg
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea (hr seg hs)
  rcases l_cases d.l with hl | hl <;>
  · simp +decide only [hl, ↓reduceIte] at hr hrd
    rw [hl]
    simp +decide only [x86_vmovups_vmovupd_vmovdqu_vex_a, run_bind,
      select_segment_register_pf hseg hadr, rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd,
      hadr, BitVec.reduceBEq, hl, lBits]
    simp +decide only [↓reduceIte, run_bind, hR, c16, c32, t16, t32,
      hrd _ _ (seg_ok _), truncate_zeroExtend_256, e48, hip,
      check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iR _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iR _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn
      (Sse.log_insert_zmms h _)

/-- The store handler (`VEX 11`/`7F`) at VEX.L = 0 with a memory destination: the 16 bytes at
`ea` are read (the value is dropped), then the low 128 bits of `xmm[reg]` are written there, and
`rip` advances past the displacement. -/
theorem vmov_b_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 0#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovups_vmovupd_vmovdqu_vex_b .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 16 σ.mem ea (Sse.xmmVal Z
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
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have hrd := fun seg hs => operand_zmm_mem_run (n := n) h 2 16 seg
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (Sse.rme_size16_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  have hw := fun seg hs => Sse.wme_size16_run h hrip hcea seg hs
    ((Z[iR.toNat]'(by omega)).setWidth 128) { mem_ptr? := false }
  have hv : bits_of_int (((BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      ((Z[iR.toNat]'(by omega)).setWidth 128) 512) 256)).toNat : Nat) : Int) 256 =
      BitVec.setWidth 256 ((Z[iR.toNat]'(by omega)).setWidth 128) := by
    rw [bits_of_int_toNatInt_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]
  simp only [x86_vmovups_vmovupd_vmovdqu_vex_b, run_bind, select_segment_register_pf hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c16, t16,
    zmmi_size_run hz iR 16#7 128 (.inl ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

end KrakenRefinement.Model.Vex
