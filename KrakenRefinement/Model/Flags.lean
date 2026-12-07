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
    · simp [h, Nat.not_lt_of_gt h', show ¬ i - j = 0 by omega, BitVec.getLsbD_of_ge x (i - j) (by omega)]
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

end KrakenRefinement.Model
