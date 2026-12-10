import Out

/-!
# The model's rotation primitives (after the I-6 translator fix)

`rotate_left_bits x w p` / `rotate_right_bits x w p` (`vendor/x86isa/Out/Prelude.lean`, the
translator's hand-written `prelude.sail`) rotate `x` by `mod p w`, as x86isa's `fast-rotate-left`
/ `fast-rotate-right` (logically ACL2's `rotate-left` / `rotate-right`) do. Until round 4 stage P4
they shifted by `p` and `w - p` without the reduction, which is a rotation only for `p ≤ w`
(issue I-6, REGEN-2026-NOTES item 20).

* `mod_natCast_rot`: the prelude's `mod` on naturals is `%`;
* `rotate_left_bits_natCast`, `rotate_right_bits_natCast`: at a positive width equal to the
  vector's, the primitives are `BitVec.rotateLeft` / `rotateRight` for every count.
-/

open Sail Out Out.Functions

namespace KrakenRefinement.Model

/-- The prelude's `mod` (ACL2's `mod`, floor division) on naturals is `%`. -/
theorem mod_natCast_rot (c w : Nat) :
    Functions.mod (c : Int) (w : Int) = ((c % w : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [Functions.mod, floor2]
  · have hw' : (0 : Int) < w := by omega
    have htm : 0 ≤ Int.tmod (c : Int) (w : Int) :=
      Int.tmod_nonneg _ (Int.natCast_nonneg _)
    simp only [Functions.mod, floor2, gt_iff_lt, hw', decide_true, ge_iff_le, htm, Bool.and_self,
      Bool.true_or, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg c)]
    rw [Int.natCast_emod, Int.emod_def, Int.mul_comm]

/-- At width `k > 0`, the model's left rotation is `rotateLeft` for every count. -/
theorem rotate_left_bits_natCast {k : Nat} (x : BitVec k) (c : Nat) (hk : 0 < k) :
    rotate_left_bits x (k : Int) (c : Int) = x.rotateLeft c := by
  have hm : c % k < k := Nat.mod_lt _ hk
  simp only [rotate_left_bits, mod_natCast_rot]
  rw [BitVec.rotateLeft_def]
  generalize c % k = m at hm ⊢
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rcases Nat.lt_or_eq_of_le (Nat.zero_le m) with hpos | rfl
  · rw [show -((k : Int) - (m : Int)) = Int.negSucc (k - m - 1) by rw [Int.negSucc_eq]; omega]
    simp only [show k - m - 1 + 1 = k - m by omega]
  · rw [show -((k : Int) - ((0 : Nat) : Int)) = Int.negSucc (k - 1) by
      rw [Int.negSucc_eq]; omega]
    simp only [show k - 1 + 1 = k - 0 by omega]

/-- At width `k > 0`, the model's right rotation is `rotateRight` for every count. -/
theorem rotate_right_bits_natCast {k : Nat} (x : BitVec k) (c : Nat) (hk : 0 < k) :
    rotate_right_bits x (k : Int) (c : Int) = x.rotateRight c := by
  have hm : c % k < k := Nat.mod_lt _ hk
  simp only [rotate_right_bits, mod_natCast_rot]
  rw [BitVec.rotateRight_def]
  generalize c % k = m at hm ⊢
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show ((k : Int) - (m : Int)) = Int.ofNat (k - m) by rw [Int.ofNat_eq_natCast]; omega]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [BitVec.or_comm]
  · rw [show -((m : Int)) = Int.negSucc (m - 1) by rw [Int.negSucc_eq]; omega]
    simp only [show m - 1 + 1 = m by omega]
    rw [BitVec.or_comm]

end KrakenRefinement.Model
