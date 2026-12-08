import KrakenRefinement.Model.Arith

/-!
# String instructions, model side: pointer and count arithmetic

`ptrOf a v` is a string pointer register `v` read at address size `a` (4 or 8 bytes);
`ptrStep a v δ` is `v` moved by `δ` at that size, as the model writes it back. `ptr8_next` and
`ptr4_next` turn the model's 49-bit computation into these.
-/

open Sail Out Out.Functions

namespace KrakenRefinement.Model.Rep

/-- A pointer register read at address size `a` bytes. -/
def ptrOf (a : Nat) (v : BitVec 64) : BitVec 64 := if a = 4 then (v.setWidth 32).setWidth 64 else v

/-- A pointer register moved by `δ` at address size `a` bytes. -/
def ptrStep (a : Nat) (v : BitVec 64) (δ : Int) : BitVec 64 :=
  if a = 4 then (v.setWidth 32 + BitVec.ofInt 32 δ).setWidth 64 else v + BitVec.ofInt 64 δ

/-- The pointer step of an `n`-byte string operation under direction flag `df`. -/
def strDelta (n : Nat) (df : Bool) : Int := if df then -(n : Int) else n

theorem setWidth48_signExtend65 (v : BitVec 64) :
    (BitVec.signExtend 65 v).setWidth 48 = v.setWidth 48 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 65 by omega, show i < 64 by omega]

theorem setWidth48_zeroExtend65 (v : BitVec 64) :
    (BitVec.setWidth 65 v).setWidth 48 = v.setWidth 48 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp

theorem ptr8_next {v : BitVec 64} (hv : Canonical v) {δ : Int} (h1 : -8 ≤ δ) (h2 : δ ≤ 8) :
    Sail.BitVec.signExtend (bits_of_int (δ + (Sail.BitVec.truncate
      (Sail.BitVec.signExtend v 65) 48).toInt) 49) 64 = v + BitVec.ofInt 64 δ := by
  have hc := (canonical_iff v).1 hv
  have ht : (Sail.BitVec.truncate (Sail.BitVec.signExtend v 65) 48).toInt = v.toInt := by
    rw [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.truncate_eq_setWidth,
      setWidth48_signExtend65]
    exact toInt_setWidth48_of_canonical hv
  rw [ht, bits_of_int_eq, Sail.BitVec.signExtend]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_add,
    BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have e2 : δ.bmod (2 ^ 64) = δ := Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2, Int.add_comm, Int.bmod_eq_of_le (by omega) (by omega)]

theorem ptr4_next (v : BitVec 64) (δ : Int) :
    Sail.BitVec.zeroExtend (Sail.BitVec.truncate (bits_of_int (δ + (Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 65) 48).toInt) 49) 32) 64 =
      (v.setWidth 32 + BitVec.ofInt 32 δ).setWidth 64 := by
  have ht : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 65)
      48).toInt = ((v.setWidth 32).toNat : Int) := by
    rw [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.truncate_eq_setWidth,
      setWidth48_zeroExtend65, BitVec.toInt_eq_toNat_of_msb]
    · simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  rw [ht, bits_of_int_eq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  have e : BitVec.setWidth 32 (BitVec.ofInt 49 (δ + ((v.setWidth 32).toNat : Int))) =
      BitVec.ofInt 32 (δ + ((v.setWidth 32).toNat : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
  rw [e, BitVec.ofInt_add, BitVec.add_comm]
  congr 2
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem cnt8_dec (v : BitVec 64) :
    bits_of_int (BitVec.toNatInt v - 1) 64 = v + BitVec.ofInt 64 (-1) := by
  rw [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast]
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
theorem setWidth32_ofInt64 (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
theorem cnt4_dec (v : BitVec 64) :
    (((bits_of_int (BitVec.toNatInt ((v.setWidth 32).setWidth 64) - 1) 64).setWidth 32).setWidth 64)
      = (v.setWidth 32 + BitVec.ofInt 32 (-1)).setWidth 64 := by
  have e1 : BitVec.toNatInt ((v.setWidth 32).setWidth 64) = ((v.setWidth 32).toNat : Int) := by
    rw [BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toNat_setWidth_of_le (by omega)]
  rw [e1, bits_of_int_eq, setWidth32_ofInt64, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem df_beq (fl : BitVec 32) : (_get_rflagsbits_df fl == 0#1) = !fl[10] := by
  simp only [_get_rflagsbits_df, Sail.BitVec.extractLsb]
  have : ∀ b : BitVec 1, (b == 0#1) = !b[0] := by decide
  rw [this]; simp

theorem val_setWidth (n : Nat) (hn : n ≤ 16) (x : BitVec (8 * n)) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 256) 128).setWidth (8 * n) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth]
  simp [hi, show i < 128 by omega, show i < 256 by omega]

end KrakenRefinement.Model.Rep
