import KrakenRefinement.Model.Common

/-!
# Single-bit rflags fields: read after write

The model's rflags accessors `_get_rflagsbits_X`/`_update_rflagsbits_X` are `extractLsb v i i`
and `updateSubrange v i i x`. These lemmas, used with `simp (disch := decide)`, read a field
through a chain of updates of other fields without unfolding to bits.
-/

open Sail Out Out.Functions

namespace KrakenRefinement.Model

/-- Reading bit `i` back after writing it. -/
theorem extract_update_same (v : BitVec 32) (i : Nat) (hi : i < 32) (x : BitVec (i - i + 1)) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange v i i x) i i = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  obtain rfl : k = 0 := by omega
  simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', hi]

/-- Writing bit `j` leaves bit `i ≠ j` alone. -/
theorem extract_update_ne (v : BitVec 32) (i j : Nat) (hij : i ≠ j) (x : BitVec (j - j + 1)) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange v j j x) i i =
      Sail.BitVec.extractLsb v i i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  obtain rfl : k = 0 := by omega
  simp only [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · by_cases h : i < 32
    · simp [h, h']
    · simp [h, h', BitVec.getLsbD_of_ge v i (by omega)]
  · by_cases h : i < 32
    · simp [h, Nat.not_lt_of_gt h', show ¬ i - j = 0 by omega,
        BitVec.getLsbD_of_ge x (i - j) (by omega)]
    · simp [h, BitVec.getLsbD_of_ge v i (by omega)]

/-- `rflagsMerge f u` (what `write_user_rflags u 0` stores) is `u` when `u` is `f` with CF PF
AF ZF SF OF replaced. -/
theorem rflagsMerge_upd (f : BitVec 32) (c p a z s o : BitVec 1) :
    rflagsMerge f (_update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
      (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f c) p) a) z) s) o) =
    _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
      (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f c) p) a) z) s) o := by
  simp only [rflagsMerge, _get_rflagsbits_cf, _get_rflagsbits_pf, _get_rflagsbits_af,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf,
    _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf,
    _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]

/-- Bit `i` after `updateSubrange' v lo L y`: from `y` inside the field, from `v` outside. -/
theorem getLsbD_updateSubrange' {w : Nat} (v : BitVec w) (lo L : Nat) (y : BitVec L) (i : Nat) :
    (Sail.BitVec.updateSubrange' v lo L y).getLsbD i =
      if lo ≤ i ∧ i < lo + L ∧ i < w then y.getLsbD (i - lo) else v.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hi : i < w
  · by_cases h1 : lo ≤ i <;> by_cases h2 : i < lo + L
    · simp [-BitVec.getLsbD_eq_getElem, hi, h1, h2, show ¬ i < lo by omega,
        show i - lo < L by omega, show i - lo < w by omega]
    · simp [-BitVec.getLsbD_eq_getElem, hi, h1, h2, show ¬ i < lo by omega,
        show ¬ i - lo < L by omega,
        BitVec.getLsbD_of_ge y (i - lo) (by omega)]
    · simp [-BitVec.getLsbD_eq_getElem, hi, h1, h2, show i < lo by omega]
    · omega
  · simp [-BitVec.getLsbD_eq_getElem, hi, BitVec.getLsbD_of_ge v i (by omega)]

/-- A one-bit field read as a Boolean. -/
theorem extractLsb_eq_ofBool (v : BitVec 32) (i : Nat) :
    Sail.BitVec.extractLsb v i i = BitVec.ofBool (v.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  obtain rfl : k = 0 := by omega
  simp [-BitVec.getLsbD_eq_getElem, Sail.BitVec.extractLsb]

@[simp] theorem one_beq_ofBool (b : Bool) : (1#1 == BitVec.ofBool b) = b := by cases b <;> rfl
@[simp] theorem zero_beq_ofBool (b : Bool) : (0#1 == BitVec.ofBool b) = !b := by cases b <;> rfl
@[simp] theorem ofBool_beq_ofBool (a b : Bool) : (BitVec.ofBool a == BitVec.ofBool b) =
    (a == b) := by
  cases a <;> cases b <;> rfl

/-- The six status flags `write_user_rflags` and the arithmetic forms write: CF PF AF ZF SF OF. -/
def StatusBit (i : Nat) : Prop := i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 11

/-- A word that agrees with `f` outside the status bits agrees with it outside `flagMask`
(Frame's rflags clause). `flagMask` also contains DF (bit 10), which no pilot form writes. -/
theorem mask_eq_of_status (f g : BitVec 32) (hg : ∀ i, ¬ StatusBit i → g.getLsbD i = f.getLsbD i) :
    g &&& ~~~flagMask = f &&& ~~~flagMask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases hs : StatusBit i
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flagMask]
  · rw [hg i hs]

/-- Bit `i` after writing the one-bit field `j ≠ i`. -/
theorem getLsbD_update_bit_ne (v : BitVec 32) {i j : Nat} (h : i ≠ j) (x : BitVec (j - j + 1)) :
    (Sail.BitVec.updateSubrange v j j x).getLsbD i = v.getLsbD i := by
  rw [Sail.BitVec.updateSubrange, getLsbD_updateSubrange']
  simp only [Nat.sub_self, Nat.zero_add]
  exact ite_eq_right (by omega)

/-- `rflagsMerge f u` agrees with `f` outside CF PF AF ZF SF OF. -/
theorem getLsbD_rflagsMerge (f u : BitVec 32) {i : Nat} (hi : ¬ StatusBit i) :
    (rflagsMerge f u).getLsbD i = f.getLsbD i := by
  simp only [StatusBit, not_or] at hi
  obtain ⟨h0, h2, h4, h6, h7, h11⟩ := hi
  simp only [rflagsMerge, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of]
  rw [getLsbD_update_bit_ne _ h11, getLsbD_update_bit_ne _ h7, getLsbD_update_bit_ne _ h6,
    getLsbD_update_bit_ne _ h4, getLsbD_update_bit_ne _ h2, getLsbD_update_bit_ne _ h0]

/-- Frame's rflags clause for `write_user_rflags u 0`. -/
theorem rflagsMerge_mask (f u : BitVec 32) :
    rflagsMerge f u &&& ~~~flagMask = f &&& ~~~flagMask :=
  mask_eq_of_status f _ fun _ hi => getLsbD_rflagsMerge f u hi

end KrakenRefinement.Model
