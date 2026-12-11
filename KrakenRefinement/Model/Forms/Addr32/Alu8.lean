import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Forms.NarrowMem.Alu8

/-!
# Address size 32, model side: `cmp m8, imm8` and `xor m8, imm8` (`67 [REX] 80 /7 ib`, `/6 ib`)

`alu67_ei_mem8_exec_run`: the address-64 `alu_ei_mem8_exec_run` with `adr = 67` and the
effective-address run at `p4 = true` (`effaddr_p4_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Addr32

variable [SailChoice]

/-- `67 80 /d ib` with a memory operand, after decode: `alu_ei_mem8_exec_run` at address size
32. -/
theorem alu67_ei_mem8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x80#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex 0x80#8 modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : Canonical ea) (g : Nat → BitVec 8) (hm : σ.mem[memKey ea]? = some (g 0))
    (f : Nat → BitVec 8) (hb : σ.mem[memKey (pc + BitVec.ofNat 64 (L + d))]? = some (f 0))
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 1 n ((rbAcc 1 g 1).setWidth 64)
      ((BitVec.ofInt 8 (rbAcc 1 f 1).toInt).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x80#8 modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d + 1)).setWidth 48)).run
        { σ with mem := aluMem8 n σ.mem ea r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcd1 : Canonical (pc + BitVec.ofNat 64 (L + d + 1)) := hc (L + d + 1) (Nat.le_refl _)
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i]
  simp only [BitVec.reduceBEq, Bool.true_or, select_operand_size, ↓reduceIte,
    run_pure, check_range_run 1 4 1 (by omega) (by omega), select_segment_register_pf67 hseg hadr,
    hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true,
    ↓reduceIte, effaddr_imm_irrel true _ rex _ _ sib (bits_of_int 1 3) hnr, hea, run_pure,
    alignment_checking_enabled_p_run h, Bool.and_false, show Int.toNat 1 = 1 from rfl,
    rme_size1_run h hrip hcea g hm _ (seg_ok _)]
  have hz : ∀ σ', (binary_logext (ash_left_int 1 3)
      (BitVec.toNatInt
        (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) 32))).run σ' =
      .ok (rbAcc 1 f 1).toInt σ' := logext8 _
  rw [bits_of_int_natCast, add_to_iptr_off σ pc L d hcL (by omega) hcd]
  simp only [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + d)).setWidth 48) 64 =
    pc + BitVec.ofNat 64 (L + d) from hcd,
    rme_size1_run h hrip hcd f hb 1 (by decide) _ _ _, hz,
    show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc (L + d) 1 hcd (by decide) hcd1, truncate_signExtend_49,
    check_instruction_length_ok (L + d + 1) hL hc0 hcd1,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 1 g 1) 256)
      512) 64 = (rbAcc 1 g 1).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, bits_loghead8, hspec]
  unfold aluMem8
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, hm3,
      alignment_checking_enabled_p_run h, Bool.and_false,
      run_bind, run_pure, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _)]
    have e5 : (Sail.BitVec.zeroExtend r 128).setWidth 8 = r.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.zeroExtend]
    rw [e5]
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.Addr32
