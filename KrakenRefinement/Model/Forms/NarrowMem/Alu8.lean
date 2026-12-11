import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Forms.AluImm.AluRI8

/-!
# B4 `NarrowMem`, model side: `cmp m8, imm8` and `xor m8, imm8` (`80 /7 ib`, `80 /6 ib`)

* `subFlags8 a b f`: the rflags word of an 8-bit `sub`/`cmp` (the 8-bit twin of `subFlags32`);
  `gpr_sub_spec_1_run`, and `gpr_sub_spec_size1_run` / `gpr_xor_spec_size1_run` for
  `gpr_arith_logic_spec 1` with operation 8 (`cmp`) and 5 (`xor`);
* `aluMem8 n m ea r`: the memory after operation `n` (unchanged for `cmp`/`test`);
* `alu_ei_mem8_exec_run`: the E-I handler at operand size 1 with a memory operand, after decode,
  reduced to its last two actions (the twin of `alu_ei_r8_exec_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.NarrowMem

/-- The rflags word after the 8-bit `a - b` from flags `f`. -/
def subFlags8 (a b : BitVec 8) (f : BitVec 32) : BitVec 32 :=
  let r := a - b
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_af
    (_update_rflagsbits_pf (_update_rflagsbits_cf f
      (bool_to_bits ((r.toNat : Int) != (a.toNat : Int) - b.toNat)))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (((r.toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int))))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb))
      (bool_to_bits (r.toInt != a.toInt - b.toInt))

private theorem pow_7 : ((2 : Int) ^i ((8 : Int) -i 1)) = 128 := rfl

section
variable (a b : BitVec 8)

theorem sub8_res : Sail.BitVec.truncate (bits_of_int (a.toInt - b.toInt) 9) 8 = a - b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), BitVec.toInt_sub]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  split <;> split <;> omega

theorem sub8_cf_eq : bool_to_bits (a.toNatInt <b b.toNatInt) =
    bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat) := by
  congr 1
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub8_of_eq :
    bool_to_bits (!(((-(2 ^i (8 -i 1))) ≤b (bits_of_int (a.toInt - b.toInt) 9).toInt) &&
      ((bits_of_int (a.toInt - b.toInt) 9).toInt <b 2 ^i (8 -i 1)))) =
    bool_to_bits ((a - b).toInt != a.toInt - b.toInt) := by
  congr 1
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_sub, pow_7]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem sub_af_spec8_eq : sub_af_spec8 a b = bool_to_bits
    ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
      ((b.toNat % 16 : Nat) : Int)) := by
  simp only [sub_af_spec8, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toInt_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  simp only [Int.bmod]
  rw [Bool.eq_iff_iff]; simp; split <;> omega

end

variable [SailChoice]

theorem gpr_sub_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_sub_spec_1 a b f).run σ = .ok (a - b, subFlags8 a b f, 0#32) σ := by
  simp only [gpr_sub_spec_1, pf_spec8, of_spec8, signed_byte_p_int, logbitp_int, run_bind,
    run_pure]
  simp only [subFlags8, sub8_res, sub8_cf_eq, sub_af_spec8_eq, sf_spec8_eq, zf_spec8_eq]
  rw [← pf8_eq, ← sub8_of_eq]
  rfl

/-- `cmp` (8) at operand size 1, on 64-bit values. -/
theorem gpr_sub_spec_size1_run (x y : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 1 8 x y f).run σ =
      .ok ((x.setWidth 8 - y.setWidth 8).setWidth 64,
        subFlags8 (x.setWidth 8) (y.setWidth 8) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_1, run_bind]
  rw [show Sail.BitVec.truncate x 8 = x.setWidth 8 from rfl,
    show Sail.BitVec.truncate y 8 = y.setWidth 8 from rfl, gpr_sub_spec_1_run]
  rfl

/-- `xor` (5) at operand size 1, on 64-bit values. -/
theorem gpr_xor_spec_size1_run (x y : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 1 5 x y f).run σ =
      .ok ((x.setWidth 8 ^^^ y.setWidth 8).setWidth 64,
        logicFlags8 (x.setWidth 8 ^^^ y.setWidth 8) f, afMask) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_1, run_bind]
  rw [show Sail.BitVec.truncate x 8 = x.setWidth 8 from rfl,
    show Sail.BitVec.truncate y 8 = y.setWidth 8 from rfl, gpr_xor_spec_1_run]
  rfl

/-- The memory after the 8-bit operation `n` with result `r` at `ea`: `cmp` (8) and `test` (7)
write nothing. -/
def aluMem8 (n : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (ea : BitVec 64) (r : BitVec 64) :
    Std.ExtHashMap Nat (BitVec 8) :=
  if (n == 8 || n == 7) = true then m else wrN 1 m ea (r.setWidth 8)

/-- `80 /d ib` with a memory operand, after decode (`L` bytes up to and including ModRM/SIB, then
`d` displacement bytes and the immediate byte): the E-I handler for operation `n` (`hdisp`),
reduced to its last two actions. -/
theorem alu_ei_mem8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x80#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex 0x80#8 modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    run_pure, check_range_run 1 4 1 (by omega) (by omega), select_segment_register_pf hseg hadr,
    hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true,
    ↓reduceIte, effaddr_imm_irrel false _ rex _ _ sib (bits_of_int 1 3) hnr, hea, run_pure,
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

end KrakenRefinement.Model.NarrowMem
