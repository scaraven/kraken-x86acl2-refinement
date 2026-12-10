import KrakenRefinement.Sim.Forms.Rot816.Forms
import KrakenRefinement.Model.Lib.Rotate

/-!
# Stage E7 (`S_rot816`): the count bound, and issue I-6 fixed (round 4 stage P4)

The model's `rol`/`ror` at 8 and 16 bits rotate with `rotate_left_bits x w m` /
`rotate_right_bits x w m` (`vendor/x86isa/Out/Prelude.lean`) on the masked count `m` (0..31), and
its `rcl`/`rcr` rotate the `w + 1`-bit value CF:x the same way at width `w + 1`. Kraken rotates
with `BitVec.rotateLeft`/`rotateRight`, which reduce the count modulo the width.

Until round 4 stage P4 the two primitives did not reduce the count (issue I-6): they were
rotations exactly for `m ≤ w`, and this file proved that bound exact (`*_allOnes_ne`,
`*_exact_iff`: the all-ones operand was a counterexample at every larger count). Stage P4 fixed
the translator's primitives (`vendor/translator`, REGEN-2026-NOTES item 20); those 16 statements
are false for the fixed model and were removed.

* `{rol,ror,rcl,rcr}{8,16}_all`: the primitive equals Kraken's rotation on every operand at every
  count (`Model/Lib/Rotate.lean`).
* `{Rol,…}I{8,16}_iff`: the count condition of the batch predicates (unchanged; `S_rot816` keeps
  its bound; every count, and the `cl` forms, are the batch `S_rot816X` of
  `Sim/Forms/Rot816X.lean`).
* `*_count_test`: the Boolean classifier, over all 256 values of the count's low byte, accepts
  exactly the counts whose masked value is at most the bound (kernel evaluation).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Sim.Rot816.Excluded

theorem rotCount_lt (c : Int64) : rotCount c < 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The model's `rol r8` rotation (width 8) is Kraken's on every operand at every count. -/
theorem rol8_all (x : BitVec 8) (m : Nat) :
    rotate_left_bits x (8 : Int) ((m : Nat) : Int) = x.rotateLeft m :=
  Model.rotate_left_bits_natCast x m (by decide)

/-- The count condition of `RolI8`. -/
theorem RolI8_iff (aw : Width) (d : Reg64) (c : Int64) :
    RolI8 (.regular aw .W8 (.rol (.reg (.low d .W8)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 8 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rolI8B` over all 256 low bytes of the count. -/
theorem rol8_count_test :
    (List.range 256).all (fun n => Classify.rolI8B
      (.regular .W64 .W8 (.rol (.reg (.low .rax .W8)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 8)) = true := by
  decide +kernel

/-- The model's `ror r8` rotation (width 8) is Kraken's on every operand at every count. -/
theorem ror8_all (x : BitVec 8) (m : Nat) :
    rotate_right_bits x (8 : Int) ((m : Nat) : Int) = x.rotateRight m :=
  Model.rotate_right_bits_natCast x m (by decide)

/-- The count condition of `RorI8`. -/
theorem RorI8_iff (aw : Width) (d : Reg64) (c : Int64) :
    RorI8 (.regular aw .W8 (.ror (.reg (.low d .W8)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 8 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rorI8B` over all 256 low bytes of the count. -/
theorem ror8_count_test :
    (List.range 256).all (fun n => Classify.rorI8B
      (.regular .W64 .W8 (.ror (.reg (.low .rax .W8)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 8)) = true := by
  decide +kernel

/-- The model's `rcl r8` rotation (width 9) is Kraken's on every operand at every count. -/
theorem rcl8_all (x : BitVec 9) (m : Nat) :
    rotate_left_bits x (9 : Int) ((m : Nat) : Int) = x.rotateLeft m :=
  Model.rotate_left_bits_natCast x m (by decide)

/-- The count condition of `RclI8`. -/
theorem RclI8_iff (aw : Width) (d : Reg64) (c : Int64) :
    RclI8 (.regular aw .W8 (.rcl (.reg (.low d .W8)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 9 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rclI8B` over all 256 low bytes of the count. -/
theorem rcl8_count_test :
    (List.range 256).all (fun n => Classify.rclI8B
      (.regular .W64 .W8 (.rcl (.reg (.low .rax .W8)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 9)) = true := by
  decide +kernel

/-- The model's `rcr r8` rotation (width 9) is Kraken's on every operand at every count. -/
theorem rcr8_all (x : BitVec 9) (m : Nat) :
    rotate_right_bits x (9 : Int) ((m : Nat) : Int) = x.rotateRight m :=
  Model.rotate_right_bits_natCast x m (by decide)

/-- The count condition of `RcrI8`. -/
theorem RcrI8_iff (aw : Width) (d : Reg64) (c : Int64) :
    RcrI8 (.regular aw .W8 (.rcr (.reg (.low d .W8)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 9 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rcrI8B` over all 256 low bytes of the count. -/
theorem rcr8_count_test :
    (List.range 256).all (fun n => Classify.rcrI8B
      (.regular .W64 .W8 (.rcr (.reg (.low .rax .W8)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 9)) = true := by
  decide +kernel

/-- The model's `rol r16` rotation (width 16) is Kraken's on every operand at every count. -/
theorem rol16_all (x : BitVec 16) (m : Nat) :
    rotate_left_bits x (16 : Int) ((m : Nat) : Int) = x.rotateLeft m :=
  Model.rotate_left_bits_natCast x m (by decide)

/-- The count condition of `RolI16`. -/
theorem RolI16_iff (aw : Width) (d : Reg64) (c : Int64) :
    RolI16 (.regular aw .W16 (.rol (.reg (.low d .W16)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 16 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rolI16B` over all 256 low bytes of the count. -/
theorem rol16_count_test :
    (List.range 256).all (fun n => Classify.rolI16B
      (.regular .W64 .W16 (.rol (.reg (.low .rax .W16)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 16)) = true := by
  decide +kernel

/-- The model's `ror r16` rotation (width 16) is Kraken's on every operand at every count. -/
theorem ror16_all (x : BitVec 16) (m : Nat) :
    rotate_right_bits x (16 : Int) ((m : Nat) : Int) = x.rotateRight m :=
  Model.rotate_right_bits_natCast x m (by decide)

/-- The count condition of `RorI16`. -/
theorem RorI16_iff (aw : Width) (d : Reg64) (c : Int64) :
    RorI16 (.regular aw .W16 (.ror (.reg (.low d .W16)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 16 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rorI16B` over all 256 low bytes of the count. -/
theorem ror16_count_test :
    (List.range 256).all (fun n => Classify.rorI16B
      (.regular .W64 .W16 (.ror (.reg (.low .rax .W16)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 16)) = true := by
  decide +kernel

/-- The model's `rcl r16` rotation (width 17) is Kraken's on every operand at every count. -/
theorem rcl16_all (x : BitVec 17) (m : Nat) :
    rotate_left_bits x (17 : Int) ((m : Nat) : Int) = x.rotateLeft m :=
  Model.rotate_left_bits_natCast x m (by decide)

/-- The count condition of `RclI16`. -/
theorem RclI16_iff (aw : Width) (d : Reg64) (c : Int64) :
    RclI16 (.regular aw .W16 (.rcl (.reg (.low d .W16)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 17 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rclI16B` over all 256 low bytes of the count. -/
theorem rcl16_count_test :
    (List.range 256).all (fun n => Classify.rclI16B
      (.regular .W64 .W16 (.rcl (.reg (.low .rax .W16)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 17)) = true := by
  decide +kernel

/-- The model's `rcr r16` rotation (width 17) is Kraken's on every operand at every count. -/
theorem rcr16_all (x : BitVec 17) (m : Nat) :
    rotate_right_bits x (17 : Int) ((m : Nat) : Int) = x.rotateRight m :=
  Model.rotate_right_bits_natCast x m (by decide)

/-- The count condition of `RcrI16`. -/
theorem RcrI16_iff (aw : Width) (d : Reg64) (c : Int64) :
    RcrI16 (.regular aw .W16 (.rcr (.reg (.low d .W16)) (.imm8 (.int64 c)))) ↔ rotCount c ≤ 17 := by
  constructor
  · rintro ⟨_, _, _, h, hb⟩
    cases h
    exact hb
  · exact fun hb => ⟨_, _, _, rfl, hb⟩

/-- The classifier `rcrI16B` over all 256 low bytes of the count. -/
theorem rcr16_count_test :
    (List.range 256).all (fun n => Classify.rcrI16B
      (.regular .W64 .W16 (.rcr (.reg (.low .rax .W16)) (.imm8 (.int64 (Int64.ofNat n))))) ==
        decide (n &&& 31 ≤ 17)) = true := by
  decide +kernel

end KrakenRefinement.Sim.Rot816.Excluded
