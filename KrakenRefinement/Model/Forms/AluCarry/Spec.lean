import KrakenRefinement.Model.Forms.AluReg.Spec32

/-!
# Batch `AluCarry` (EXTEND-ABC A-1), model side: the `adc`/`sbb` spec runs

`gpr_arith_logic_spec sz 2` (`adc`) and `gpr_arith_logic_spec sz 6` (`sbb`) at operand sizes 8
and 4. The carry-in is rflags bit 0 (`cfIn f`). The result and the six flags are stated as
`adcRes`/`adcFlags` and `sbbRes`/`sbbFlags`: `updFlags` of Boolean conditions in the shape of
Kraken's `adc`/`sbb` (`v.unsigned != a.unsigned + b.unsigned + c`, ...), so the Kraken side
compares Booleans, not model terms. Both operations report no undefined flag.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluCarry

open KrakenRefinement.Model KrakenRefinement.Model.AluReg

/-- The carry-in of `adc`/`sbb`: rflags bit 0, as a number (0 or 1). -/
def cfIn (f : BitVec 32) : Nat := (_get_rflagsbits_cf f).toNat

theorem cfIn_le (f : BitVec 32) : cfIn f ≤ 1 := by
  have := (_get_rflagsbits_cf f).isLt; simp [cfIn]; omega

/-- `a + b + c` (the `adc` result, `a` the destination). -/
def adcRes {w : Nat} (a b : BitVec w) (c : Nat) : BitVec w := a + b + BitVec.ofNat w c

/-- `a - b - c` (the `sbb` result, `a` the destination). -/
def sbbRes {w : Nat} (a b : BitVec w) (c : Nat) : BitVec w := a - b - BitVec.ofNat w c

/-- The rflags word after `adc` of `a`, `b` and carry `c` from flags `f`. -/
def adcFlags {w : Nat} (a b : BitVec w) (c : Nat) (f : BitVec 32) : BitVec 32 :=
  updFlags f (bool_to_bits ((adcRes a b c).toNat != a.toNat + b.toNat + c))
    (bool_to_bits (bitCount ((adcRes a b c).toNat % 256) % 2 == 0))
    (bool_to_bits ((adcRes a b c).toNat % 16 != a.toNat % 16 + b.toNat % 16 + c))
    (bool_to_bits (adcRes a b c == 0)) (bool_to_bits (adcRes a b c).msb)
    (bool_to_bits ((adcRes a b c).toInt != a.toInt + b.toInt + (c : Int)))

/-- The rflags word after `sbb` of `a`, `b` and borrow `c` from flags `f`. -/
def sbbFlags {w : Nat} (a b : BitVec w) (c : Nat) (f : BitVec 32) : BitVec 32 :=
  updFlags f (bool_to_bits (((sbbRes a b c).toNat : Int) != (a.toNat : Int) - b.toNat - c))
    (bool_to_bits (bitCount ((sbbRes a b c).toNat % 256) % 2 == 0))
    (bool_to_bits ((((sbbRes a b c).toNat % 16 : Nat) : Int) !=
      ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int) - c))
    (bool_to_bits (sbbRes a b c == 0)) (bool_to_bits (sbbRes a b c).msb)
    (bool_to_bits ((sbbRes a b c).toInt != a.toInt - b.toInt - (c : Int)))

/-! ## The flag conditions, generic in the width -/

section Generic
variable {w : Nat} (a b : BitVec w) {c : Nat} (hc : c ≤ 1)
include hc

theorem adcRes_toNat : (adcRes a b c).toNat = (a.toNat + b.toNat + c) % 2 ^ w := by
  have : c < 2 ^ w ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left; have := Nat.one_lt_two_pow (n := w) (by omega); omega
  simp only [adcRes, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases this with h | rfl
  · rw [Nat.mod_eq_of_lt h, Nat.mod_add_mod]
  · simp

end Generic

/-! ## `logand_int` on the `sbb` AF operand

The model's `sbb` AF (`sbb_af_spec*`) masks `dst[3:0] - (src[3:0] + cf)` with `logand_int 63`,
a `while` loop. `Lean.Loop.forIn_eq_of_monadTail` unfolds it one iteration at a time; the operand
lies in `[-16, 15]`, so the 32 cases are evaluated. -/

/-- Evaluates `logand_int` on literals by unfolding its `while` loop. -/
macro "logand_eval" : tactic => `(tactic| (
  unfold logand_int
  simp only [Id.run, forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp (config := {decide := true}) [isEven,
    floor2])))

/-- The model's `sbb` AF test is the sign of the 4-bit difference. -/
theorem logand63_af (y : Int) (h1 : -16 ≤ y) (h2 : y ≤ 15) :
    ((bits_of_int (logand_int 63 y) 6).toNatInt >b 15) = decide (y < 0) := by
  have : y = (-16) ∨ y = (-15) ∨ y = (-14) ∨ y = (-13) ∨ y = (-12) ∨ y = (-11) ∨
      y = (-10) ∨ y = (-9) ∨ y = (-8) ∨ y = (-7) ∨ y = (-6) ∨ y = (-5) ∨ y = (-4) ∨
      y = (-3) ∨ y = (-2) ∨ y = (-1) ∨
      y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨
      y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> logand_eval <;> decide

private theorem pow_64 : ((2 : Int) ^i (64 : Int)) = 18446744073709551616 := rfl

theorem ofInt_toNat_cast (n : Nat) (v : Int) :
    (((BitVec.ofInt n v).toNat : Nat) : Int) = v % ((2 ^ n : Nat) : Int) := by
  rw [BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos n; omega))]
private theorem pow_63 : ((2 : Int) ^i ((64 : Int) -i 1)) = 9223372036854775808 := rfl

section W64
variable (a b : BitVec 64) {c : Nat} (hc : c ≤ 1)
include hc

theorem adc64_res : Sail.BitVec.truncate
    (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 65) 64 = adcRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [adcRes_toNat a b hc]
  simp [BitVec.toNatInt, BitVec.toNat_setWidth]
  have := a.isLt; have := b.isLt
  omega

theorem adc64_cf_eq : ((0 ≤b (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 65).toNatInt) &&
    ((bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 65).toNatInt <b 2 ^i 64)) =
    ((adcRes a b c).toNat == a.toNat + b.toNat + c) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_64]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 65 (Int.ofNat a.toNat + (Int.ofNat b.toNat + (c : Int)))).toNat =
      a.toNat + b.toNat + c := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, adcRes_toNat a b hc, Bool.eq_iff_iff]; simp; omega

theorem adc64_of_eq : ((-(2 ^i (64 -i 1)) ≤b (bits_of_int (a.toInt + (b.toInt + (c : Int)))
    65).toInt) &&
    ((bits_of_int (a.toInt + (b.toInt + (c : Int))) 65).toInt <b 2 ^i (64 -i 1))) =
    ((adcRes a b c).toInt == a.toInt + b.toInt + (c : Int)) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, adcRes, BitVec.toInt_add, pow_63]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hci : (BitVec.ofNat 64 c).toInt = (c : Int) := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rfl
    · rfl
  rw [hci]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem adc64_af_eq (x : BitVec 1) (hx : x.toNat = c) : adc_af_spec64 a b x =
    bool_to_bits ((adcRes a b c).toNat % 16 != a.toNat % 16 + b.toNat % 16 + c) := by
  simp only [adc_af_spec64, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, adcRes_toNat a b hc, hx]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sbb64_inner_s : (bits_of_int (b.toInt + (c : Int)) 65).toInt = b.toInt + c := by
  rw [bits_of_int_eq, BitVec.toInt_ofInt]
  have := b.toInt_lt; have := b.le_toInt
  simp only [Int.bmod] at *; split <;> omega

theorem sbb64_inner_u : (bits_of_int ((c : Int) + b.toNatInt) 65).toNatInt = c + b.toNat := by
  rw [bits_of_int_eq]
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have := b.isLt
  omega

theorem sbbRes_toNat : (sbbRes a b c : BitVec 64).toNat =
    (a.toNat + 2 * 2 ^ 64 - b.toNat - c) % 2 ^ 64 := by
  simp only [sbbRes, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem sbb64_res : Sail.BitVec.truncate
    (bits_of_int (a.toInt - (b.toInt + (c : Int))) 66) 64 = sbbRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [sbbRes_toNat a b hc, BitVec.toNat_setWidth]
  have hv := ofInt_toNat_cast 66 (a.toInt - (b.toInt + (c : Int)))
  generalize (BitVec.ofInt 66 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
  have := a.isLt; have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hv
  split at hv <;> split at hv <;> omega

theorem sbb64_cf_eq : (a.toNatInt <b ((c : Int) + (b.toNat : Int))) =
    (((sbbRes a b c).toNat : Int) != (a.toNat : Int) - b.toNat - c) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sbbRes_toNat a b hc]
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, bne_iff_ne, ne_eq]
  have := a.isLt; have := b.isLt
  omega

theorem sbb64_of_eq : ((-(2 ^i (64 -i 1)) ≤b
      (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 66) 65).toInt) &&
    ((Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 66) 65).toInt <b
      2 ^i (64 -i 1))) =
    ((sbbRes a b c).toInt == a.toInt - b.toInt - (c : Int)) := by
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hv : (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 66) 65).toInt =
      a.toInt - b.toInt - c := by
    simp only [bits_of_int_eq, Sail.BitVec.truncate, BitVec.toInt_setWidth]
    have hv := ofInt_toNat_cast 66 (a.toInt - (b.toInt + (c : Int)))
    generalize (BitVec.ofInt 66 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
    simp only [Int.bmod] at *; split <;> omega
  have hs : (sbbRes a b c).toInt = (a.toInt - b.toInt - c).bmod (2 ^ 64) := by
    rw [sbbRes, BitVec.toInt_sub, BitVec.toInt_sub]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp
    · simp only [show (BitVec.ofNat 64 1).toInt = 1 from rfl]
      simp only [Int.bmod] at *; split <;> split <;> omega
  rw [hv, hs, pow_63]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> omega

theorem sbb64_af_eq (x : BitVec 1) (hx : x.toNat = c) : sbb_af_spec64 a b x =
    bool_to_bits ((((sbbRes a b c).toNat % 16 : Nat) : Int) !=
      ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int) - c) := by
  simp only [sbb_af_spec64, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  have e1 : (Sail.BitVec.zeroExtend x 4).toNat = c := by
    simp [Sail.BitVec.zeroExtend, hx]; omega
  have ha : (BitVec.extractLsb 3 0 a).toNat = a.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  have hb : (BitVec.extractLsb 3 0 b).toNat = b.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  simp only [Int.ofNat_eq_natCast, e1, ha, hb]
  rw [show ∀ z : BitVec 6, ((z.toNat : Int) >b 15) = (z.toNatInt >b 15) from fun _ => rfl,
    logand63_af _ (by omega) (by omega), sbbRes_toNat a b hc]
  congr 1
  have := a.isLt; have := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

end W64

private theorem pow_32 : ((2 : Int) ^i (32 : Int)) = 4294967296 := rfl
private theorem pow_31 : ((2 : Int) ^i ((32 : Int) -i 1)) = 2147483648 := rfl

section W32
variable (a b : BitVec 32) {c : Nat} (hc : c ≤ 1)
include hc

theorem adc32_res : Sail.BitVec.truncate
    (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 33) 32 = adcRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [adcRes_toNat a b hc]
  simp [BitVec.toNatInt, BitVec.toNat_setWidth]
  have := a.isLt; have := b.isLt
  omega

theorem adc32_cf_eq : ((0 ≤b (bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 33).toNatInt) &&
    ((bits_of_int (a.toNatInt + (b.toNatInt + (c : Int))) 33).toNatInt <b 2 ^i 32)) =
    ((adcRes a b c).toNat == a.toNat + b.toNat + c) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_32]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 33 (Int.ofNat a.toNat + (Int.ofNat b.toNat + (c : Int)))).toNat =
      a.toNat + b.toNat + c := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, adcRes_toNat a b hc, Bool.eq_iff_iff]; simp; omega

theorem adc32_of_eq : ((-(2 ^i (32 -i 1)) ≤b (bits_of_int (a.toInt + (b.toInt + (c : Int)))
    33).toInt) &&
    ((bits_of_int (a.toInt + (b.toInt + (c : Int))) 33).toInt <b 2 ^i (32 -i 1))) =
    ((adcRes a b c).toInt == a.toInt + b.toInt + (c : Int)) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, adcRes, BitVec.toInt_add, pow_31]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hci : (BitVec.ofNat 32 c).toInt = (c : Int) := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rfl
    · rfl
  rw [hci]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem adc32_af_eq (x : BitVec 1) (hx : x.toNat = c) : adc_af_spec32 a b x =
    bool_to_bits ((adcRes a b c).toNat % 16 != a.toNat % 16 + b.toNat % 16 + c) := by
  simp only [adc_af_spec32, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, adcRes_toNat a b hc, hx]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sbb32_inner_s : (bits_of_int (b.toInt + (c : Int)) 33).toInt = b.toInt + c := by
  rw [bits_of_int_eq, BitVec.toInt_ofInt]
  have := b.toInt_lt; have := b.le_toInt
  simp only [Int.bmod] at *; split <;> omega

theorem sbb32_inner_u : (bits_of_int ((c : Int) + b.toNatInt) 33).toNatInt = c + b.toNat := by
  rw [bits_of_int_eq]
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have := b.isLt
  omega

theorem sbbRes_toNat32 : (sbbRes a b c : BitVec 32).toNat =
    (a.toNat + 2 * 2 ^ 32 - b.toNat - c) % 2 ^ 32 := by
  simp only [sbbRes, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem sbb32_res : Sail.BitVec.truncate
    (bits_of_int (a.toInt - (b.toInt + (c : Int))) 34) 32 = sbbRes a b c := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [sbbRes_toNat32 a b hc, BitVec.toNat_setWidth]
  have hv := ofInt_toNat_cast 34 (a.toInt - (b.toInt + (c : Int)))
  generalize (BitVec.ofInt 34 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
  have := a.isLt; have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hv
  split at hv <;> split at hv <;> omega

theorem sbb32_cf_eq : (a.toNatInt <b ((c : Int) + (b.toNat : Int))) =
    (((sbbRes a b c).toNat : Int) != (a.toNat : Int) - b.toNat - c) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sbbRes_toNat32 a b hc]
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, bne_iff_ne, ne_eq]
  have := a.isLt; have := b.isLt
  omega

theorem sbb32_of_eq : ((-(2 ^i (32 -i 1)) ≤b
      (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 34) 33).toInt) &&
    ((Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 34) 33).toInt <b
      2 ^i (32 -i 1))) =
    ((sbbRes a b c).toInt == a.toInt - b.toInt - (c : Int)) := by
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  have hv : (Sail.BitVec.truncate (bits_of_int (a.toInt - (b.toInt + (c : Int))) 34) 33).toInt =
      a.toInt - b.toInt - c := by
    simp only [bits_of_int_eq, Sail.BitVec.truncate, BitVec.toInt_setWidth]
    have hv := ofInt_toNat_cast 34 (a.toInt - (b.toInt + (c : Int)))
    generalize (BitVec.ofInt 34 (a.toInt - (b.toInt + (c : Int)))).toNat = v at hv ⊢
    simp only [Int.bmod] at *; split <;> omega
  have hs : (sbbRes a b c).toInt = (a.toInt - b.toInt - c).bmod (2 ^ 32) := by
    rw [sbbRes, BitVec.toInt_sub, BitVec.toInt_sub]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp
    · simp only [show (BitVec.ofNat 32 1).toInt = 1 from rfl]
      simp only [Int.bmod] at *; split <;> split <;> omega
  rw [hv, hs, pow_31]
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> omega

theorem sbb32_af_eq (x : BitVec 1) (hx : x.toNat = c) : sbb_af_spec32 a b x =
    bool_to_bits ((((sbbRes a b c).toNat % 16 : Nat) : Int) !=
      ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int) - c) := by
  simp only [sbb_af_spec32, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  have e1 : (Sail.BitVec.zeroExtend x 4).toNat = c := by
    simp [Sail.BitVec.zeroExtend, hx]; omega
  have ha : (BitVec.extractLsb 3 0 a).toNat = a.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  have hb : (BitVec.extractLsb 3 0 b).toNat = b.toNat % 16 := by
    simp [BitVec.extractLsb_toNat]
  simp only [Int.ofNat_eq_natCast, e1, ha, hb]
  rw [show ∀ z : BitVec 6, ((z.toNat : Int) >b 15) = (z.toNatInt >b 15) from fun _ => rfl,
    logand63_af _ (by omega) (by omega), sbbRes_toNat32 a b hc]
  congr 1
  have := a.isLt; have := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

end W32

variable [SailChoice]

theorem gpr_adc_spec_8_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_adc_spec_8 a b f).run σ =
      .ok (adcRes a b (cfIn f), adcFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_adc_spec_8, cf_spec64, pf_spec64, of_spec64, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [adc64_res a b hc, adc64_cf_eq a b hc, adc64_of_eq a b hc, adcFlags, updFlags,
    adc64_af_eq a b hc _ rfl, sf_spec64_eq, zf_spec_eq]
  rw [← pf_eq]
  rfl

theorem gpr_sbb_spec_8_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_sbb_spec_8 a b f).run σ =
      .ok (sbbRes a b (cfIn f), sbbFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_sbb_spec_8, pf_spec64, of_spec64,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [sbb64_inner_s b hc, sbb64_inner_u b hc, sbb64_res a b hc, sbb64_cf_eq a b hc,
    sbb64_of_eq a b hc, sbb64_af_eq a b hc _ rfl, sbbFlags, updFlags, sf_spec64_eq, zf_spec_eq]
  rw [← pf_eq]
  rfl

theorem gpr_adc_spec_4_run' (a b : BitVec 32) (f : BitVec 32) (σ : XState) :
    (gpr_adc_spec_4 a b f).run σ =
      .ok (adcRes a b (cfIn f), adcFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_adc_spec_4, cf_spec32, pf_spec32, of_spec32, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [adc32_res a b hc, adc32_cf_eq a b hc, adc32_of_eq a b hc, adcFlags, updFlags,
    adc32_af_eq a b hc _ rfl, sf_spec32_eq, zf_spec32_eq]
  rw [← pf32_eq]
  rfl

theorem gpr_sbb_spec_4_run' (a b : BitVec 32) (f : BitVec 32) (σ : XState) :
    (gpr_sbb_spec_4 a b f).run σ =
      .ok (sbbRes a b (cfIn f), sbbFlags a b (cfIn f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (_get_rflagsbits_cf f) = ((cfIn f : Nat) : Int) := rfl
  have hc := cfIn_le f
  simp only [gpr_sbb_spec_4, pf_spec32, of_spec32,
    signed_byte_p_int, logbitp_int, run_bind, run_pure, hcf]
  simp only [sbb32_inner_s b hc, sbb32_inner_u b hc, sbb32_res a b hc, sbb32_cf_eq a b hc,
    sbb32_of_eq a b hc, sbb32_af_eq a b hc _ rfl, sbbFlags, updFlags, sf_spec32_eq, zf_spec32_eq]
  rw [← pf32_eq]
  rfl

/-! ## The operation-number entry points, on 64-bit register values -/

theorem gpr_adc_spec_8_run' (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 8 2 a b f).run σ =
      .ok (adcRes a b (cfIn f), adcFlags a b (cfIn f) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_adc_spec_8_run]

theorem gpr_sbb_spec_8_run' (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 8 6 a b f).run σ =
      .ok (sbbRes a b (cfIn f), sbbFlags a b (cfIn f) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_sbb_spec_8_run]

/-- `adc` at operand size 4, on 64-bit register values. -/
theorem gpr_adc_spec_4_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 2 a b f).run σ =
      .ok ((adcRes (a.setWidth 32) (b.setWidth 32) (cfIn f)).setWidth 64,
        adcFlags (a.setWidth 32) (b.setWidth 32) (cfIn f) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, run_bind]
  rw [gpr_adc_spec_4_run']
  rfl

/-- `sbb` at operand size 4, on 64-bit register values. -/
theorem gpr_sbb_spec_4_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 6 a b f).run σ =
      .ok ((sbbRes (a.setWidth 32) (b.setWidth 32) (cfIn f)).setWidth 64,
        sbbFlags (a.setWidth 32) (b.setWidth 32) (cfIn f) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, run_bind]
  rw [gpr_sbb_spec_4_run']
  rfl

end KrakenRefinement.Model.AluCarry
