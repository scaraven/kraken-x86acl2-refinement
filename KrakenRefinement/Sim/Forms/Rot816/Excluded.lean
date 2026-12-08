import KrakenRefinement.Sim.Forms.Rot816.Forms

/-!
# Stage E7 (`S_rot816`): the count bound is exact (issue I-6)

The model's `rol`/`ror` at 8 and 16 bits rotate with `rotate_left_bits x w m` /
`rotate_right_bits x w m` (`vendor/x86isa/Out/Prelude.lean:370-388`) on the masked count `m`
(0..31), and its `rcl`/`rcr` rotate the `w + 1`-bit value CF:x the same way at width `w + 1`.
Kraken rotates with `BitVec.rotateLeft`/`rotateRight`, which reduce the count modulo the width.

* `{rol,ror,rcl,rcr}{8,16}_exact_iff`: for a literal count `c`, the model's primitive equals
  Kraken's rotation on every operand if and only if `rotCount c` is at most the rotation width,
  which is the count condition of the batch predicate (`{Rol,…}I{8,16}_iff`). For every
  excluded count the all-ones operand is a counterexample (`*_allOnes_ne`, by kernel evaluation
  over the 32 masked counts); for `rcl`/`rcr` the differing `w + 1` bits are the result and CF.
* `*_count_test`: the Boolean classifier, over all 256 values of the count's low byte, accepts
  exactly the counts whose masked value is at most the bound (kernel evaluation).

What this file does not state: that the model's full step at an excluded count is the primitive
on the unreduced count (`vendor/x86isa/Out/RotateAndShift.lean`; checked by inspection and by the
hardware vectors in `test/hw/rot816`, where every excluded form has vectors on which the model is
wrong). `test/c2-aluImm/RolI8Finding.lean` carries that step for `rol r8, 9`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Sim.Rot816.Excluded

theorem rotCount_lt (c : Int64) : rotCount c < 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- At an excluded masked count, the model's `rol` primitive at width 8 is not Kraken's rotation
on the all-ones operand. -/
theorem rol8_allOnes_ne : ∀ m : Fin 32, 8 < m.val →
    rotate_left_bits (BitVec.allOnes 8) (8 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 8).rotateLeft m.val := by
  decide +kernel

/-- The model's `rol r8` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rol8_exact_iff (c : Int64) :
    (∀ x : BitVec 8,
      rotate_left_bits x (8 : Int) ((rotCount c : Nat) : Int) = x.rotateLeft (rotCount c)) ↔
      rotCount c ≤ 8 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rol8_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_left_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `ror` primitive at width 8 is not Kraken's rotation
on the all-ones operand. -/
theorem ror8_allOnes_ne : ∀ m : Fin 32, 8 < m.val →
    rotate_right_bits (BitVec.allOnes 8) (8 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 8).rotateRight m.val := by
  decide +kernel

/-- The model's `ror r8` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem ror8_exact_iff (c : Int64) :
    (∀ x : BitVec 8,
      rotate_right_bits x (8 : Int) ((rotCount c : Nat) : Int) = x.rotateRight (rotCount c)) ↔
      rotCount c ≤ 8 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact ror8_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_right_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `rcl` primitive at width 9 is not Kraken's rotation
on the all-ones operand. -/
theorem rcl8_allOnes_ne : ∀ m : Fin 32, 9 < m.val →
    rotate_left_bits (BitVec.allOnes 9) (9 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 9).rotateLeft m.val := by
  decide +kernel

/-- The model's `rcl r8` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rcl8_exact_iff (c : Int64) :
    (∀ x : BitVec 9,
      rotate_left_bits x (9 : Int) ((rotCount c : Nat) : Int) = x.rotateLeft (rotCount c)) ↔
      rotCount c ≤ 9 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rcl8_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_left_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `rcr` primitive at width 9 is not Kraken's rotation
on the all-ones operand. -/
theorem rcr8_allOnes_ne : ∀ m : Fin 32, 9 < m.val →
    rotate_right_bits (BitVec.allOnes 9) (9 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 9).rotateRight m.val := by
  decide +kernel

/-- The model's `rcr r8` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rcr8_exact_iff (c : Int64) :
    (∀ x : BitVec 9,
      rotate_right_bits x (9 : Int) ((rotCount c : Nat) : Int) = x.rotateRight (rotCount c)) ↔
      rotCount c ≤ 9 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rcr8_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_right_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `rol` primitive at width 16 is not Kraken's rotation
on the all-ones operand. -/
theorem rol16_allOnes_ne : ∀ m : Fin 32, 16 < m.val →
    rotate_left_bits (BitVec.allOnes 16) (16 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 16).rotateLeft m.val := by
  decide +kernel

/-- The model's `rol r16` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rol16_exact_iff (c : Int64) :
    (∀ x : BitVec 16,
      rotate_left_bits x (16 : Int) ((rotCount c : Nat) : Int) = x.rotateLeft (rotCount c)) ↔
      rotCount c ≤ 16 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rol16_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_left_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `ror` primitive at width 16 is not Kraken's rotation
on the all-ones operand. -/
theorem ror16_allOnes_ne : ∀ m : Fin 32, 16 < m.val →
    rotate_right_bits (BitVec.allOnes 16) (16 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 16).rotateRight m.val := by
  decide +kernel

/-- The model's `ror r16` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem ror16_exact_iff (c : Int64) :
    (∀ x : BitVec 16,
      rotate_right_bits x (16 : Int) ((rotCount c : Nat) : Int) = x.rotateRight (rotCount c)) ↔
      rotCount c ≤ 16 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact ror16_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_right_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `rcl` primitive at width 17 is not Kraken's rotation
on the all-ones operand. -/
theorem rcl16_allOnes_ne : ∀ m : Fin 32, 17 < m.val →
    rotate_left_bits (BitVec.allOnes 17) (17 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 17).rotateLeft m.val := by
  decide +kernel

/-- The model's `rcl r16` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rcl16_exact_iff (c : Int64) :
    (∀ x : BitVec 17,
      rotate_left_bits x (17 : Int) ((rotCount c : Nat) : Int) = x.rotateLeft (rotCount c)) ↔
      rotCount c ≤ 17 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rcl16_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_left_bits_eqLe x _ hc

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

/-- At an excluded masked count, the model's `rcr` primitive at width 17 is not Kraken's rotation
on the all-ones operand. -/
theorem rcr16_allOnes_ne : ∀ m : Fin 32, 17 < m.val →
    rotate_right_bits (BitVec.allOnes 17) (17 : Int) ((m.val : Nat) : Int) ≠
      (BitVec.allOnes 17).rotateRight m.val := by
  decide +kernel

/-- The model's `rcr r16` rotation is Kraken's on every operand exactly at the admitted counts. -/
theorem rcr16_exact_iff (c : Int64) :
    (∀ x : BitVec 17,
      rotate_right_bits x (17 : Int) ((rotCount c : Nat) : Int) = x.rotateRight (rotCount c)) ↔
      rotCount c ≤ 17 := by
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    exact rcr16_allOnes_ne ⟨rotCount c, rotCount_lt c⟩ hlt (h _)
  · intro hc x
    exact rotate_right_bits_eqLe x _ hc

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
