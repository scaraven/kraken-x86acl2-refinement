import Out

/-!
# lean-sail main against v6: the two definitions the model uses that changed

The vendored lean-sail moved from tag v6 (`c816ea7a`) to main (`e4745c82`, round 2 stage S3).
Of the lean-sail constants the vendored model reaches, two changed:
* `set_slice_int` (main `aa16711`): v6 cut the value to the slice width before the update
  (`set_slice_int_v6`, restated here), which made the model's `bts`/`btr`/`btc` (and the other
  `changeSlice_int` users) wrong, finding I-8. `set_slice_int_I8_main` and `set_slice_int_I8_v6`
  are the I-8 example (`bts %rcx, %rax` from rax = 0, rcx = 0x7f) on both;
* `PreSail.assert` (main `01bb54c`) became a wrapper of the new `sail_assert`, with v6's body:
  `assert_eq_v6`.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace KrakenRefinement.Model.LeanSail

/-- lean-sail v6's `set_slice_int` (`Sail/Common.lean` at `c816ea7a`), restated. -/
def set_slice_int_v6 (len : Nat) (n : Int) (lo : Nat) (x : BitVec len) : Int :=
  BitVec.toInt (BitVec.updateSubrange' (BitVec.ofInt len n) lo len x)

/-- Under main, setting bit 63 of 0 gives 2^63. -/
theorem set_slice_int_I8_main : set_slice_int 1 0 63 1#1 = 2 ^ 63 := by decide

/-- Under v6 the same call gives 0 (finding I-8). -/
theorem set_slice_int_I8_v6 : set_slice_int_v6 1 0 63 1#1 = 0 := by decide

/-- `PreSail.assert` is v6's definition, now through `sail_assert`. -/
theorem assert_eq_v6 {Register : Type} {RegisterType : Register → Type} [DecidableEq Register]
    [Hashable Register] {c : ChoiceSource} {ue : Type} (p : Bool) (s : String) :
    (PreSail.assert p s : PreSailM RegisterType c ue Unit) =
      if p then pure () else throw (.Assertion s) := rfl

end KrakenRefinement.Model.LeanSail
