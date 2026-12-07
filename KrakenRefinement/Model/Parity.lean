import Out.Prelude
import Init.Internal.Order.While

/-!
# The model's `logcount_int` is a bit count

`logcount_int` (Out/Prelude) is emitted as a `while` loop, i.e. `Lean.Loop.forIn` in `Id`.
Since Lean v4.36 that loop has the unfolding lemma `Lean.Loop.forIn_eq_of_monadTail`
(`Init.Internal.Order.While`) for any monad with a `MonadTail` instance, and `Id` has one. So the
loop is not opaque: `logcount_int_ofNat` computes it by strong induction on the loop variable.
This is what makes the parity flag PF of the model's arithmetic instructions provable.
-/

open Sail Out Out.Functions

namespace KrakenRefinement.Model

/-- The number of set bits of a natural number. -/
def bitCount (n : Nat) : Nat := if n = 0 then 0 else n % 2 + bitCount (n / 2)
termination_by n
decreasing_by omega

theorem floor2_two (y : Nat) : floor2 (y : Int) 2 = ((y / 2 : Nat) : Int) := by
  simp only [floor2, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg y),
    Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg y)]
  have : (y : Int) % 2 ≥ 0 := by omega
  simp [this]

/-- Bit 0 of a natural number, read through the model's `get_slice_int`. -/
theorem get_slice_int_one_zero (y : Nat) :
    get_slice_int 1 (y : Int) 0 = BitVec.ofNat 1 (y % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : BitVec.ofInt (0 + 1 + 1) (y : Int) = BitVec.ofNat 2 y := by simp
  simp only [Sail.get_slice_int, e, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  omega

theorem isEven_natCast (y : Nat) : isEven (y : Int) = (y % 2 == 0) := by
  unfold isEven
  rw [get_slice_int_one_zero]
  by_cases h : y % 2 = 0
  · simp [h]
  · simp [show y % 2 = 1 by omega]

private theorem forIn_loop_eq {β : Type} (x : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk x f = Lean.Loop.forIn Lean.Loop.mk x f := rfl

/-- The `while` loop of `logcount_int` from `(c, y)` ends in `(c + bitCount y, 0)`. -/
theorem logcount_loop (y : Nat) (c : Int) :
    (forIn (m := Id) Lean.Loop.mk (c, (y : Int)) fun _ (s : Int × Int) =>
      if (s.snd >b 0) = true then
        pure (ForInStep.yield (if (!isEven s.snd) = true then s.fst + 1 else s.fst, floor2 s.snd 2))
      else pure (ForInStep.done s)) = ((c + bitCount y, 0) : Int × Int) := by
  induction y using Nat.strongRecOn generalizing c with
  | _ y ih =>
  rw [forIn_loop_eq, Lean.Loop.forIn_eq_of_monadTail]
  by_cases hy : y = 0
  · subst hy
    simp [bitCount]; rfl
  · have hpos : ((y : Int) >b 0) = true := by simp; omega
    simp only [hpos, ↓reduceIte, floor2_two, isEven_natCast]
    show Lean.Loop.forIn _ _ _ = _
    rw [← forIn_loop_eq, ih (y / 2) (by omega),
      show bitCount y = y % 2 + bitCount (y / 2) by rw [bitCount]; simp [hy]]
    by_cases h : y % 2 = 0
    · simp [h]
    · simp only [show y % 2 = 1 by omega, Nat.reduceBEq, Bool.not_false, ↓reduceIte]
      congr 1; omega

theorem logcount_int_ofNat (n : Nat) : logcount_int (n : Int) = bitCount n := by
  unfold logcount_int
  have : ((n : Int) <b 0) = false := by simp
  simp only [Id.run, this, Bool.false_eq_true, ↓reduceIte]
  exact (congrArg Prod.fst (logcount_loop n 0)).trans (by simp)

/-- Sanity anchor: the bit count is the familiar one on a few values. -/
example : bitCount 0 = 0 ∧ bitCount 0xFF = 8 ∧ bitCount 0b1011 = 3 := by
  simp [bitCount]

end KrakenRefinement.Model
