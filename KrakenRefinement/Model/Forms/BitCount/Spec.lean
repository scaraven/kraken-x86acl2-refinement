import KrakenRefinement.Model.Parity
import KrakenRefinement.Model.Lib.Simd

/-!
# Stage S1, model side: the bit-count functions of `tzcnt`, `lzcnt`, `bsr` and `popcnt`

The model computes the four results by fuelled recursions over natural numbers
(`Out/Bit.lean`: `tzcnt_fuel`, `lzcnt_fuel`, `bsr_fuel`) and by `logcount_int`; Kraken by
`BitVec.ctz`, `BitVec.clz` and `BitVec.cpop`. Both are related here to three functions on natural
numbers:
* `tzFrom n bits i`: the index of the lowest set bit of `n` at or above `i`, or `bits` if there is
  none below `bits`;
* `lzFrom n bits j`: `bits - 1 - k` for the highest set bit `k < j` of `n`, or `bits` if none;
* `bitCount` (`Model/Parity.lean`) and `Nat.log2`.
The model lemmas (`tzcnt_eq`, `lzcnt_eq`, `bsr_eq`; `popcnt`'s `logcount_int_ofNat` is in
`Model/Parity.lean`) need fuel above the width, which the model's 1024 is; the Kraken lemmas (`toNat_ctz`, `toNat_clz`, `toNat_cpop'`,
`toNat_bsr`) hold at every width. Nothing evaluates a concrete value.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.BitCount

/-- The lowest set bit of `n` at or above `i`, or `bits` if none is below `bits`. -/
def tzFrom (n bits i : Nat) : Nat :=
  if bits ≤ i then bits else if n.testBit i then i else tzFrom n bits (i + 1)
termination_by bits - i

/-- `bits - (k + 1)` for the highest set bit `k < j` of `n`, or `bits` if none. -/
def lzFrom (n bits : Nat) : Nat → Nat
  | 0 => bits
  | j + 1 => if n.testBit j then bits - (j + 1) else lzFrom n bits j

/-! ## The model -/

section Model
variable [SailChoice]

omit [SailChoice] in
theorem nat_of_int_nat [SailChoice] (n : Nat) : (nat_of_int (n : Int) : SailM Nat) = pure n :=
  Simd.nat_of_int_natCast n

omit [SailChoice] in
theorem extract_bit (i n : Nat) :
    BitVec.extractLsb' i 1 (BitVec.ofInt (i + 1 + 1) (n : Int)) = BitVec.ofBool (n.testBit i) := by
  apply BitVec.eq_of_toNat_eq
  have e : BitVec.ofInt (i + 1 + 1) (n : Int) = BitVec.ofNat (i + 1 + 1) n := by simp
  rw [e, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have h1 : n % 2 ^ (i + 1 + 1) / 2 ^ i % 2 ^ 1 = n / 2 ^ i % 2 := by
    rw [Nat.pow_one, show i + 1 + 1 = i + 2 by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 2)]
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem logbitp_int_natCast (i n : Nat) :
    (logbitp_int (i : Int) (n : Int) : SailM Bool) = pure (n.testBit i) := by
  simp only [logbitp_int, PreSail.assert, PreSail.sail_assert, show ((i : Int) ≥b 0) = true by simp, ↓reduceIte,
    pure_bind, bits_to_bool, Sail.get_slice_int, Int.toNat_natCast, extract_bit]
  cases n.testBit i <;> rfl

theorem tzcnt_fuel_eq (n bits : Nat) : ∀ (d i : Nat) (fuel : Int), i + d = bits →
    (d : Int) < fuel → (tzcnt_fuel fuel bits i n : SailM Nat) = pure (tzFrom n bits i) := by
  intro d
  induction d with
  | zero =>
    intro i fuel hi hf
    rw [tzcnt_fuel, tzFrom]
    simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega, show i = bits by omega]
  | succ d ih =>
    intro i fuel hi hf
    rw [tzcnt_fuel, tzFrom]
    push_cast at hf
    simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega, show i ≤ bits by omega,
      show bits ≠ i by omega, show ¬ bits ≤ i by omega, logbitp_int_natCast]
    by_cases hb : n.testBit i
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [show (1 : Int) + (i : Int) = ((i + 1 : Nat) : Int) by push_cast; omega,
        nat_of_int_nat, pure_bind]
      exact ih (i + 1) (fuel - 1) (by omega) (by omega)

/-- The model's `tzcnt bits 0 n` is `tzFrom n bits 0` for `bits < 1024`. -/
theorem tzcnt_eq (n bits : Nat) (hb : bits < 1024) :
    (tzcnt bits 0 n : SailM Nat) = pure (tzFrom n bits 0) :=
  tzcnt_fuel_eq n bits bits 0 1024 (by omega) (by omega)

theorem lzcnt_fuel_eq (n bits : Nat) : ∀ (j : Nat) (fuel : Int), j ≤ bits →
    (j : Int) < fuel → (lzcnt_fuel fuel bits j n : SailM Nat) = pure (lzFrom n bits j) := by
  intro j
  induction j with
  | zero =>
    intro fuel hj hf
    rw [lzcnt_fuel]
    simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega, lzFrom]
  | succ j ih =>
    intro fuel hj hf
    rw [lzcnt_fuel]
    push_cast at hf
    simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega, show j + 1 ≤ bits by omega,
      logbitp_int_natCast]
    by_cases hb : n.testBit j
    · simp only [hb, ↓reduceIte, lzFrom]
      rw [show (bits : Int) - ((j : Int) + 1) = ((bits - (j + 1) : Nat) : Int) by omega,
        nat_of_int_nat]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, lzFrom, nat_of_int_nat, pure_bind]
      exact ih (fuel - 1) (by omega) (by omega)

/-- The model's `lzcnt bits bits n` is `lzFrom n bits bits` for `bits < 1024`. -/
theorem lzcnt_eq (n bits : Nat) (hb : bits < 1024) :
    (lzcnt bits bits n : SailM Nat) = pure (lzFrom n bits bits) :=
  lzcnt_fuel_eq n bits bits 1024 (Nat.le_refl _) (by omega)

omit [SailChoice] in
theorem logtail_one (n : Nat) : logtail_int 1 (n : Int) = ((n / 2 : Nat) : Int) := by
  simp only [logtail_int, _shr_int_general, Int.shiftr]
  simp [Sail.Nat.iterate]

theorem bsr_fuel_eq : ∀ (n : Nat) (fuel : Int), 0 < n → (Nat.log2 n : Int) < fuel →
    (bsr_fuel fuel n : SailM Nat) = pure (Nat.log2 n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro fuel hn hf
  rw [bsr_fuel]
  by_cases h : n = 1
  · subst h; simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega]
  · have hl : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2_def]; simp [show ¬ n < 2 by omega]
    simp [PreSail.assert, PreSail.sail_assert, show ¬ fuel ≤ 0 by omega, h, logtail_one]
    rw [show (n : Int) / 2 = ((n / 2 : Nat) : Int) by omega, nat_of_int_nat, pure_bind,
      ih (n / 2) (by omega) (fuel - 1) (by omega) (by omega)]
    simp only [pure_bind]
    rw [show (1 : Int) + ((Nat.log2 (n / 2) : Nat) : Int) = ((Nat.log2 n : Nat) : Int) by
        rw [hl]; push_cast; omega, nat_of_int_nat, if_neg (by omega)]
    rfl

/-- The model's `bsr n` is `Nat.log2 n` for `0 < n < 2 ^ 1024`. -/
theorem bsr_eq (n : Nat) (hn : 0 < n) (hlt : n < 2 ^ 1024) :
    (bsr n : SailM Nat) = pure (Nat.log2 n) := by
  apply bsr_fuel_eq n 1024 hn
  have := Nat.log2_lt (show n ≠ 0 by omega) |>.mpr hlt
  omega

end Model

/-! ## Kraken -/

theorem testBit_div (n i : Nat) : n.testBit i = decide (n / 2 ^ i % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem testBit_toNat {w : Nat} (x : BitVec w) (i : Nat) : x.toNat.testBit i = x.getLsbD i := rfl

theorem toNat_clzAuxRec {w : Nat} (x : BitVec w) : ∀ n, n < w →
    (x.clzAuxRec n).toNat = lzFrom x.toNat w (n + 1) := by
  intro n
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  induction n with
  | zero =>
    intro h
    rw [BitVec.clzAuxRec_zero, lzFrom, lzFrom, testBit_toNat]
    split <;> simp [Nat.mod_eq_of_lt (show w - 1 < 2 ^ w by omega), Nat.mod_eq_of_lt hw]
  | succ n ih =>
    intro h
    rw [BitVec.clzAuxRec_succ, lzFrom, testBit_toNat]
    split
    · simp [Nat.mod_eq_of_lt (show w - 1 - (n + 1) < 2 ^ w by omega)]; omega
    · exact ih (by omega)

/-- Kraken's `clz` is `lzFrom` over all `w` bits. -/
theorem toNat_clz {w : Nat} (x : BitVec w) : x.clz.toNat = lzFrom x.toNat w w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [lzFrom, BitVec.toNat_of_zero_length]
  · rw [BitVec.clz, toNat_clzAuxRec x (w - 1) (by omega), Nat.sub_add_cancel hw]

theorem lzFrom_rev {w : Nat} (x : BitVec w) : ∀ j, j ≤ w →
    lzFrom x.reverse.toNat w j = tzFrom x.toNat w (w - j) := by
  intro j
  induction j with
  | zero => intro _; rw [lzFrom, tzFrom]; simp
  | succ j ih =>
    intro h
    rw [lzFrom, testBit_toNat, BitVec.getLsbD_reverse, ih (by omega)]
    conv => rhs; rw [tzFrom]
    rw [if_neg (show ¬ w ≤ w - (j + 1) by omega), testBit_toNat, BitVec.getMsbD_eq_getLsbD,
      show w - (j + 1) + 1 = w - j by omega]
    simp only [show j < w by omega, decide_true, Bool.true_and, show w - 1 - j = w - (j + 1) by
      omega]

/-- Kraken's `ctz` is `tzFrom` from bit 0. -/
theorem toNat_ctz {w : Nat} (x : BitVec w) : x.ctz.toNat = tzFrom x.toNat w 0 := by
  rw [BitVec.ctz, toNat_clz, lzFrom_rev x w (Nat.le_refl _), Nat.sub_self]

theorem bitCount_zero : bitCount 0 = 0 := by rw [bitCount]; simp

theorem bitCount_ne {n : Nat} (h : n ≠ 0) : bitCount n = n % 2 + bitCount (n / 2) := by
  rw [bitCount]; simp [h]

theorem bitCount_lt2 {n : Nat} (h : n < 2) : bitCount n = n := by
  match n, h with
  | 0, _ => exact bitCount_zero
  | 1, _ => rw [bitCount_ne (by decide)]; simp [bitCount_zero]

theorem bitCount_add (a b n : Nat) (ha : a < 2 ^ n) :
    bitCount (a + 2 ^ n * b) = bitCount a + bitCount b := by
  induction n generalizing a with
  | zero => simp at ha; subst ha; simp [bitCount_zero]
  | succ n ih =>
    by_cases h0 : a + 2 ^ (n + 1) * b = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by
        rcases Nat.eq_zero_or_pos b with h | h
        · exact h
        · have : 0 < 2 ^ (n + 1) * b := Nat.mul_pos (Nat.two_pow_pos _) h; omega
      subst ha0 hb0; simp [bitCount_zero]
    · rw [bitCount_ne h0]
      have e0 : 2 ^ (n + 1) * b = 2 ^ n * b * 2 := by rw [Nat.pow_succ, Nat.mul_right_comm]
      have e1 : (a + 2 ^ (n + 1) * b) % 2 = a % 2 := by rw [e0]; omega
      have e2 : (a + 2 ^ (n + 1) * b) / 2 = a / 2 + 2 ^ n * b := by rw [e0]; omega
      rw [e1, e2, ih (a / 2) (by rw [Nat.pow_succ] at ha; omega)]
      by_cases ha0 : a = 0
      · subst ha0; simp [bitCount_zero]
      · rw [bitCount_ne ha0]; omega

theorem cpopNatRec_eq_bitCount {w : Nat} (x : BitVec w) : ∀ n acc, n ≤ w →
    x.cpopNatRec n acc = acc + bitCount (x.toNat % 2 ^ n) := by
  intro n
  induction n with
  | zero => intro acc _; simp [BitVec.cpopNatRec, Nat.mod_one, bitCount_zero]
  | succ n ih =>
    intro acc h
    rw [BitVec.cpopNatRec, ih _ (by omega)]
    have hb : (x.getLsbD n).toNat = x.toNat / 2 ^ n % 2 := by
      rw [← testBit_toNat, testBit_div]
      rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ n) with h | h <;> simp [h]
    have hsplit : x.toNat % 2 ^ (n + 1) = x.toNat % 2 ^ n + 2 ^ n * (x.getLsbD n).toNat := by
      rw [hb, Nat.mod_pow_succ]
    rw [hsplit, bitCount_add _ _ n (Nat.mod_lt _ (Nat.two_pow_pos _))]
    have := bitCount_lt2 (show (x.getLsbD n).toNat < 2 by cases x.getLsbD n <;> simp)
    omega

/-- Kraken's `cpop` is `bitCount`. -/
theorem toNat_cpop' {w : Nat} (x : BitVec w) : x.cpop.toNat = bitCount x.toNat := by
  rw [BitVec.toNat_cpop, cpopNatRec_eq_bitCount x w 0 (Nat.le_refl _), Nat.mod_eq_of_lt x.isLt]
  simp

theorem lzFrom_log2 (n bits : Nat) : ∀ j, j ≤ bits → 0 < n → n < 2 ^ j →
    lzFrom n bits j = bits - 1 - Nat.log2 n := by
  intro j
  induction j with
  | zero => intro _ h0 hlt; simp at hlt; omega
  | succ j ih =>
    intro hj h0 hlt
    rw [lzFrom]
    by_cases hb : n.testBit j
    · rw [if_pos hb]
      have : Nat.log2 n = j := by
        apply Nat.le_antisymm
        · have := (Nat.log2_lt (show n ≠ 0 by omega)).mpr hlt; omega
        · apply (Nat.le_log2 (show n ≠ 0 by omega)).mpr
          rw [testBit_div] at hb
          apply Nat.le_of_not_lt; intro hc
          rw [Nat.div_eq_of_lt hc] at hb; simp at hb
      omega
    · rw [if_neg hb]
      apply ih (by omega) h0
      rw [testBit_div] at hb
      rw [Nat.pow_succ] at hlt
      have h1 : n / 2 ^ j < 2 := Nat.div_lt_of_lt_mul hlt
      apply Nat.lt_of_not_le; intro hc
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by omega : 1 * 2 ^ j ≤ n)
      simp at hb; omega

/-- For a nonzero `x`, Kraken's `bsr` result `(w - 1) - clz x` is `Nat.log2 x`. -/
theorem toNat_bsr {w : Nat} (x : BitVec w) (hx : x ≠ 0) :
    (BitVec.ofNat w (w - 1) - x.clz).toNat = Nat.log2 x.toNat := by
  have h0 : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hx
    · exact h
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := x.isLt; simp at this; omega
    · exact h
  have hl := (Nat.log2_lt (show x.toNat ≠ 0 by omega)).mpr x.isLt
  rw [BitVec.toNat_sub, toNat_clz, lzFrom_log2 _ _ w (Nat.le_refl _) h0 x.isLt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show w - 1 < 2 ^ w by have := @Nat.lt_two_pow_self w; omega)]
  have : w < 2 ^ w := Nat.lt_two_pow_self
  rw [show 2 ^ w - (w - 1 - Nat.log2 x.toNat) + (w - 1) =
    2 ^ w + Nat.log2 x.toNat by omega]
  simp [Nat.mod_eq_of_lt (show Nat.log2 x.toNat < 2 ^ w by omega)]

end KrakenRefinement.Model.BitCount
