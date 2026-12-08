import KrakenRefinement.Model.Forms.Narrow.Dispatch
import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Lib.AluRR32

/-!
# Stage E8 (`Narrow`), model side: the ALU handlers on two registers at operand size 1 or 2

`nalu_eg_exec_run` (E-G, `op r/m, reg`) and `nalu_ge_exec_run` (G-E, `op reg, r/m`) at mod = 11,
after decode, for any prefix vector `pf` without segment or address-size override, reduced to their
last two actions. The operand size `sz`, the two register reads, the spec result and the register
write (none for `cmp`/`test`) are hypotheses, so one lemma serves the low-byte, high-byte and 16-bit
registers (`Model/Forms/Narrow/Regs.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Narrow

variable [SailChoice]

theorem nalu_eg_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr pf rex op modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ)
    (hsrc : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok b σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n a b f).run σ' = .ok (r, out, undef) σ')
    {σW : XState}
    (hw : if (n == 8 || n == 7) = true then σW = σ else
      (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) r
        rex).run σ = .ok () σW) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σW := by
  rw [hdisp]
  simp only [run_bind, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g, hsz, hsrc,
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hdst,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    hspec, hn]
  cases hw7 : (n == 8 || n == 7)
  · simp only [hw7, Bool.false_eq_true, ↓reduceIte] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, hw, run_bind]
  · simp only [hw7, ↓reduceIte] at hw
    subst hw
    simp only [↓reduceIte]
    rw [run_bind]

theorem nalu_ge_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr pf rex op modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok a σ)
    (hsrc : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok b σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n a b f).run σ' = .ok (r, out, undef) σ')
    {σW : XState}
    (hw : if (n == 8) = true then σW = σ else
      (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2) r
        rex).run σ = .ok () σW) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σW := by
  rw [hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e, hsz, hdst,
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    hspec]
  cases hw8 : (n == 8)
  · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, hw, run_bind]
  · simp only [hw8, ↓reduceIte] at hw
    subst hw
    simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.Narrow
