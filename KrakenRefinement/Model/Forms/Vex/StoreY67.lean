import KrakenRefinement.Model.Forms.Vex.StoreY
import KrakenRefinement.Model.Lib.Vec67Vex

/-!
# The VEX.256 store to memory at address size 32 (`67`), model side

`vmov_b_mem_run_y67`, `vmova_b_mem_run_y67`: `vmov_b_mem_run_y`, `vmova_b_mem_run_y`
(`Model/Forms/Vex/StoreY.lean`) with `hadr : _get_prefixes_adr pf = 0x67#8`,
`select_segment_register_pf67` and the effective address at `p4 = true`, as
`Model/Lib/Vec67Vex.lean` does for the VEX.L = 0 stores (`vmov_b_mem_run67`,
`vmova_b_mem_run67`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Vec67 KrakenRefinement.Model.Addr32 KrakenRefinement.Model.AddrAny

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- `vmov_b_mem_run_y` at address size 32 (`adr = 67`). -/
theorem vmov_b_mem_run_y67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 1#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48)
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
  have hrd := fun seg hs => operand_zmm_mem_run67 (n := n) h 3 32 seg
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
  simp only [x86_vmovups_vmovupd_vmovdqu_vex_b, run_bind, select_segment_register_pf67 hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c32, t32,
    zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

/-- `vmova_b_mem_run_y` at address size 32 (`adr = 67`). -/
theorem vmova_b_mem_run_y67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 1#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48)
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
  have hrd := fun seg hs => operand_zmm_mem_run_ac67 (n := n) h 3 32 seg true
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
  simp only [x86_vmovaps_vmovapd_vmovdqa_vex_b, run_bind, select_segment_register_pf67 hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c32, t32,
    zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes


end KrakenRefinement.Model.Vex
