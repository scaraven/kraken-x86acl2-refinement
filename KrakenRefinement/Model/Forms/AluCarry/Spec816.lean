import KrakenRefinement.Model.Forms.AluCarry.Spec
import KrakenRefinement.Model.Forms.Narrow.Spec

/-!
# Stage S4 (`adc`/`sbb` at operand sizes 1 and 2), model side

The 8- and 16-bit twins of `Model/Forms/AluCarry/Spec.lean` (sizes 4 and 8): the spec runs
`gpr_adc_spec_1_run`, `gpr_sbb_spec_1_run`, `gpr_adc_spec_2_run`, `gpr_sbb_spec_2_run` in the
shape `adcRes`/`adcFlags`, `sbbRes`/`sbbFlags`, and the entry points `adc_spec_816`/`sbb_spec_816`
of `gpr_arith_logic_spec 1|2 2|6` on zero-extended operands. The per-flag lemmas are the size-4
proofs with the widths changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluCarry

open KrakenRefinement.Model KrakenRefinement.Model.AluReg KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Narrow

private theorem pow_16 : ((2 : Int) ^i (16 : Int)) = 65536 := rfl
private theorem pow_15 : ((2 : Int) ^i ((16 : Int) -i 1)) = 32768 := rfl
private theorem pow_8 : ((2 : Int) ^i (8 : Int)) = 256 := rfl
private theorem pow_7 : ((2 : Int) ^i ((8 : Int) -i 1)) = 128 := rfl

section W16
variable (a b : BitVec 16) {c : Nat} (hc : c ≤ 1)
include hc

theorem adc16_res : Sail.BitVec.truncate
    (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 17) 16 = adcRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [adcRes_toNat a b hc]
  simp [BitVec.toNatInt, BitVec.toNat_setWidth]
  have := a.isLt; have := b.isLt
  omega

theorem adc16_cf_eq : ((0 ≤b (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 17).toNatInt) &&
    ((bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 17).toNatInt <b 2 ^i 16)) =
    ((adcRes a b c).toNat == a.toNat + b.toNat + c) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_16]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 17 (Int.ofNat a.toNat + (Int.ofNat b.toNat + (c : Int)))).toNat =
      a.toNat + b.toNat + c := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, adcRes_toNat a b hc, Bool.eq_iff_iff]; simp; omega

theorem adc16_of_eq : ((-(2 ^i (16 -i 1)) ≤b (bits_of_int (a.toInt + (b.toInt + (c : Int)))
    17).toInt) &&
    ((bits_of_int (a.toInt + (b.toInt + (c : Int))) 17).toInt <b 2 ^i (16 -i 1))) =
    ((adcRes a b c).toInt == a.toInt + b.toInt + (c : Int)) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, adcRes, BitVec.toInt_add, pow_15]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hci : (BitVec.ofNat 16 c).toInt = (c : Int) := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rfl
    · rfl
  rw [hci]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem adc16_af_eq (x : BitVec 1) (hx : x.toNat = c) : adc_af_spec16 a b x =
    bool_to_bits ((adcRes a b c).toNat % 16 != a.toNat % 16 + b.toNat % 16 + c) := by
  simp only [adc_af_spec16, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, adcRes_toNat a b hc, hx]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sbb16_inner_s : (bits_of_int (b.toInt + (c : Int)) 17).toInt = b.toInt + c := by
  rw [bits_of_int_eq, BitVec.toInt_ofInt]
  have := b.toInt_lt; have := b.le_toInt
  simp only [Int.bmod] at *; split <;> omega

theorem sbb16_inner_u : (bits_of_int ((c : Int) + b.toNatInt) 17).toNatInt = c + b.toNat := by
  rw [bits_of_int_eq]
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have := b.isLt
  omega

theorem sbbRes_toNat16 : (sbbRes a b c : BitVec 16).toNat =
    (a.toNat + 2 * 2 ^ 16 - b.toNat - c) % 2 ^ 16 := by
  simp only [sbbRes, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem sbb16_res : Sail.BitVec.truncate
    (bits_of_int (a.toInt - (b.toInt + (c : Int))) 18) 16 = sbbRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [sbbRes_toNat16 a b hc, BitVec.toNat_setWidth]
  have hv := ofInt_toNat_cast 18 (a.toInt - (b.toInt + (c : Int)))
  generalize (BitVec.ofInt 18 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
  have := a.isLt; have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hv
  split at hv <;> split at hv <;> omega

theorem sbb16_cf_eq : (a.toNatInt <b ((c : Int) + (b.toNat : Int))) =
    (((sbbRes a b c).toNat : Int) != (a.toNat : Int) - b.toNat - c) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sbbRes_toNat16 a b hc]
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, bne_iff_ne, ne_eq]
  have := a.isLt; have := b.isLt
  omega

theorem sbb16_of_eq : ((-(2 ^i (16 -i 1)) ≤b
      (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 18) 17).toInt) &&
    ((Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 18) 17).toInt <b
      2 ^i (16 -i 1))) =
    ((sbbRes a b c).toInt == a.toInt - b.toInt - (c : Int)) := by
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hv : (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 18) 17).toInt =
      a.toInt - b.toInt - c := by
    simp only [bits_of_int_eq, Sail.BitVec.truncate, BitVec.toInt_setWidth]
    have hv := ofInt_toNat_cast 18 (a.toInt - (b.toInt + (c : Int)))
    generalize (BitVec.ofInt 18 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
    simp only [Int.bmod] at *; split <;> omega
  have hs : (sbbRes a b c).toInt = (a.toInt - b.toInt - c).bmod (2 ^ 16) := by
    rw [sbbRes, BitVec.toInt_sub, BitVec.toInt_sub]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp
    · simp only [show (BitVec.ofNat 16 1).toInt = 1 from rfl]
      simp only [Int.bmod] at *; split <;> split <;> omega
  rw [hv, hs, pow_15]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> omega

theorem sbb16_af_eq (x : BitVec 1) (hx : x.toNat = c) : sbb_af_spec16 a b x =
    bool_to_bits ((((sbbRes a b c).toNat % 16 : Nat) : Int) !=
      ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int) - c) := by
  simp only [sbb_af_spec16, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  have e1 : (Sail.BitVec.zeroExtend x 4).toNat = c := by
    simp [Sail.BitVec.zeroExtend, hx]; omega
  have ha : (BitVec.extractLsb 3 0 a).toNat = a.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  have hb : (BitVec.extractLsb 3 0 b).toNat = b.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  simp only [Int.ofNat_eq_natCast, e1, ha, hb]
  rw [show ∀ z : BitVec 6, ((z.toNat : Int) >b 15) = (z.toNatInt >b 15) from fun _ => rfl,
    logand63_af _ (by omega) (by omega), sbbRes_toNat16 a b hc]
  congr 1
  have := a.isLt; have := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

end W16

section W8
variable (a b : BitVec 8) {c : Nat} (hc : c ≤ 1)
include hc

theorem adc8_res : Sail.BitVec.truncate
    (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 9) 8 = adcRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [adcRes_toNat a b hc]
  simp [BitVec.toNatInt, BitVec.toNat_setWidth]
  have := a.isLt; have := b.isLt
  omega

theorem adc8_cf_eq : ((0 ≤b (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 9).toNatInt) &&
    ((bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 9).toNatInt <b 2 ^i 8)) =
    ((adcRes a b c).toNat == a.toNat + b.toNat + c) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_8]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 9 (Int.ofNat a.toNat + (Int.ofNat b.toNat + (c : Int)))).toNat =
      a.toNat + b.toNat + c := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, adcRes_toNat a b hc, Bool.eq_iff_iff]; simp; omega

theorem adc8_of_eq : ((-(2 ^i (8 -i 1)) ≤b (bits_of_int (a.toInt + (b.toInt + (c : Int)))
    9).toInt) &&
    ((bits_of_int (a.toInt + (b.toInt + (c : Int))) 9).toInt <b 2 ^i (8 -i 1))) =
    ((adcRes a b c).toInt == a.toInt + b.toInt + (c : Int)) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, adcRes, BitVec.toInt_add, pow_7]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hci : (BitVec.ofNat 8 c).toInt = (c : Int) := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rfl
    · rfl
  rw [hci]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem adc8_af_eq (x : BitVec 1) (hx : x.toNat = c) : adc_af_spec8 a b x =
    bool_to_bits ((adcRes a b c).toNat % 16 != a.toNat % 16 + b.toNat % 16 + c) := by
  simp only [adc_af_spec8, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, adcRes_toNat a b hc, hx]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sbb8_inner_s : (bits_of_int (b.toInt + (c : Int)) 9).toInt = b.toInt + c := by
  rw [bits_of_int_eq, BitVec.toInt_ofInt]
  have := b.toInt_lt; have := b.le_toInt
  simp only [Int.bmod] at *; split <;> omega

theorem sbb8_inner_u : (bits_of_int ((c : Int) + b.toNatInt) 9).toNatInt = c + b.toNat := by
  rw [bits_of_int_eq]
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have := b.isLt
  omega

theorem sbbRes_toNat8 : (sbbRes a b c : BitVec 8).toNat =
    (a.toNat + 2 * 2 ^ 8 - b.toNat - c) % 2 ^ 8 := by
  simp only [sbbRes, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem sbb8_res : Sail.BitVec.truncate
    (bits_of_int (a.toInt - (b.toInt + (c : Int))) 10) 8 = sbbRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [sbbRes_toNat8 a b hc, BitVec.toNat_setWidth]
  have hv := ofInt_toNat_cast 10 (a.toInt - (b.toInt + (c : Int)))
  generalize (BitVec.ofInt 10 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
  have := a.isLt; have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hv
  split at hv <;> split at hv <;> omega

theorem sbb8_cf_eq : (a.toNatInt <b ((c : Int) + (b.toNat : Int))) =
    (((sbbRes a b c).toNat : Int) != (a.toNat : Int) - b.toNat - c) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sbbRes_toNat8 a b hc]
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, bne_iff_ne, ne_eq]
  have := a.isLt; have := b.isLt
  omega

theorem sbb8_of_eq : ((-(2 ^i (8 -i 1)) ≤b
      (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 10) 9).toInt) &&
    ((Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 10) 9).toInt <b
      2 ^i (8 -i 1))) =
    ((sbbRes a b c).toInt == a.toInt - b.toInt - (c : Int)) := by
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hv : (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 10) 9).toInt =
      a.toInt - b.toInt - c := by
    simp only [bits_of_int_eq, Sail.BitVec.truncate, BitVec.toInt_setWidth]
    have hv := ofInt_toNat_cast 10 (a.toInt - (b.toInt + (c : Int)))
    generalize (BitVec.ofInt 10 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
    simp only [Int.bmod] at *; split <;> omega
  have hs : (sbbRes a b c).toInt = (a.toInt - b.toInt - c).bmod (2 ^ 8) := by
    rw [sbbRes, BitVec.toInt_sub, BitVec.toInt_sub]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp
    · simp only [show (BitVec.ofNat 8 1).toInt = 1 from rfl]
      simp only [Int.bmod] at *; split <;> split <;> omega
  rw [hv, hs, pow_7]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> omega

theorem sbb8_af_eq (x : BitVec 1) (hx : x.toNat = c) : sbb_af_spec8 a b x =
    bool_to_bits ((((sbbRes a b c).toNat % 16 : Nat) : Int) !=
      ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int) - c) := by
  simp only [sbb_af_spec8, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  have e1 : (Sail.BitVec.zeroExtend x 4).toNat = c := by
    simp [Sail.BitVec.zeroExtend, hx]; omega
  have ha : (BitVec.extractLsb 3 0 a).toNat = a.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  have hb : (BitVec.extractLsb 3 0 b).toNat = b.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  simp only [Int.ofNat_eq_natCast, e1, ha, hb]
  rw [show ∀ z : BitVec 6, ((z.toNat : Int) >b 15) = (z.toNatInt >b 15) from fun _ => rfl,
    logand63_af _ (by omega) (by omega), sbbRes_toNat8 a b hc]
  congr 1
  have := a.isLt; have := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

end W8
variable [SailChoice]

theorem gpr_adc_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_adc_spec_2 a b f).run σ =
      .ok (adcRes a b (cfIn f), adcFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_adc_spec_2, cf_spec16, pf_spec16, of_spec16, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [adc16_res a b hc, adc16_cf_eq a b hc, adc16_of_eq a b hc, adcFlags, updFlags,
    adc16_af_eq a b hc _ rfl, sf_spec16_eq, zf_spec16_eq]
  rw [← pf16_eq]
  rfl

theorem gpr_sbb_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_sbb_spec_2 a b f).run σ =
      .ok (sbbRes a b (cfIn f), sbbFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_sbb_spec_2, pf_spec16, of_spec16,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [sbb16_inner_s b hc, sbb16_inner_u b hc, sbb16_res a b hc, sbb16_cf_eq a b hc,
    sbb16_of_eq a b hc, sbb16_af_eq a b hc _ rfl, sbbFlags, updFlags, sf_spec16_eq, zf_spec16_eq]
  rw [← pf16_eq]
  rfl


theorem gpr_adc_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_adc_spec_1 a b f).run σ =
      .ok (adcRes a b (cfIn f), adcFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_adc_spec_1, cf_spec8, pf_spec8, of_spec8, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [adc8_res a b hc, adc8_cf_eq a b hc, adc8_of_eq a b hc, adcFlags, updFlags,
    adc8_af_eq a b hc _ rfl, sf_spec8_eq, zf_spec8_eq]
  rw [← pf8_eq]
  rfl

theorem gpr_sbb_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_sbb_spec_1 a b f).run σ =
      .ok (sbbRes a b (cfIn f), sbbFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_sbb_spec_1, pf_spec8, of_spec8,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [sbb8_inner_s b hc, sbb8_inner_u b hc, sbb8_res a b hc, sbb8_cf_eq a b hc,
    sbb8_of_eq a b hc, sbb8_af_eq a b hc _ rfl, sbbFlags, updFlags, sf_spec8_eq, zf_spec8_eq]
  rw [← pf8_eq]
  rfl


/-- `adc` (operation 2) at operand size 1 or 2 on zero-extended operands. -/
theorem adc_spec_816 (x y : BitVec 8) (u v : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 1 2 (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((adcRes x y (cfIn f)).setWidth 64, adcFlags x y (cfIn f) f, 0#32) σ ∧
    (gpr_arith_logic_spec 2 2 (u.setWidth 64) (v.setWidth 64) f).run σ =
      .ok ((adcRes u v (cfIn f)).setWidth 64, adcFlags u v (cfIn f) f, 0#32) σ := by
  constructor
  · rw [spec1_eq]; simp only [gpr_arith_logic_spec_1, run_bind, gpr_adc_spec_1_run, run_pure]; rfl
  · rw [spec2_eq]; simp only [gpr_arith_logic_spec_2, run_bind, gpr_adc_spec_2_run, run_pure]; rfl

/-- `sbb` (operation 6) at operand size 1 or 2 on zero-extended operands. -/
theorem sbb_spec_816 (x y : BitVec 8) (u v : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 1 6 (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((sbbRes x y (cfIn f)).setWidth 64, sbbFlags x y (cfIn f) f, 0#32) σ ∧
    (gpr_arith_logic_spec 2 6 (u.setWidth 64) (v.setWidth 64) f).run σ =
      .ok ((sbbRes u v (cfIn f)).setWidth 64, sbbFlags u v (cfIn f) f, 0#32) σ := by
  constructor
  · rw [spec1_eq]; simp only [gpr_arith_logic_spec_1, run_bind, gpr_sbb_spec_1_run, run_pure]; rfl
  · rw [spec2_eq]; simp only [gpr_arith_logic_spec_2, run_bind, gpr_sbb_spec_2_run, run_pure]; rfl

end KrakenRefinement.Model.AluCarry
