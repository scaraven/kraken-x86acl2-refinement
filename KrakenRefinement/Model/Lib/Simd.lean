import KrakenRefinement.Model.Common

/-!
# Packed 32-bit addition: the model's `simd_add_spec` against Kraken's `packedBinOp`

The model adds packed lanes with `simd_add_spec total chunk x y` (`Out/Padd.lean`), a recursion on
natural numbers with fuel 1024 that splits off the low `chunk` bits by `loghead_int`/`logtail_int`
and reassembles with `logapp`. Kraken adds them with `BitVec.packedBinOp 32 (· + ·) a b`, a
recursion on the width that splits off the low 32 bits by `take`/`drop`.

Both are equal to `addLanes k`, the sum lane by lane of the low `k` 32-bit lanes, on natural
numbers:
* `simd_add_spec_fuel_32`: the model at `32 * k` bits, for any fuel above `k`;
* `packedAdd_toNat`: Kraken at width `32 * k`;
* `simd_add_spec_packed`: the two together, the form a handler proof uses: for `a b : BitVec B`
  with `B = 32 * k`, `k < 1024`, `simd_add_spec B 32 a.toNat b.toNat` returns
  `(packedBinOp 32 (· + ·) a b).toNat`.

This holds at every multiple of 32 up to 32736 bits, so it serves the legacy `paddd` (128 bits, by
`simd_add_spec_packed (k := 4)`) as well as `vpaddd` (128 and 256 bits). `addLanes_comm` and
`packedAdd_comm` give the sum with the operands exchanged (the encoder's `swap` hint exchanges
the two sources). Nothing here evaluates a wide literal: all statements are by induction on the
lane count.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Simd

/-- The lane-wise sum, modulo `2 ^ 32` per lane, of the low `k` 32-bit lanes of `x` and `y`. -/
def addLanes : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
    (x % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * addLanes k (x / 2 ^ 32) (y / 2 ^ 32)

theorem addLanes_comm (k x y : Nat) : addLanes k x y = addLanes k y x := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [addLanes, ih (x / 2 ^ 32), Nat.add_comm (x % 2 ^ 32)]

theorem addLanes_lt (k x y : Nat) : addLanes k x y < 2 ^ (32 * k) := by
  induction k generalizing x y with
  | zero => simp [addLanes]
  | succ k ih =>
    simp only [addLanes]
    have := ih (x / 2 ^ 32) (y / 2 ^ 32)
    rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    have := Nat.mod_lt (x % 2 ^ 32 + y % 2 ^ 32) (show 2 ^ 32 > 0 by decide)
    omega

/-! ## The model -/

theorem loghead32 (i : Int) : loghead_int 32 i = i % 2 ^ 32 := by
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  simp
  omega

theorem iterate_div2 (y : Int) (k : Nat) :
    Sail.Nat.iterate (fun x : Int => x / 2) k y = y / 2 ^ k := by
  induction k generalizing y with
  | zero => simp [Sail.Nat.iterate]
  | succ k ih =>
    simp only [Sail.Nat.iterate, ih]
    rw [Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

theorem logtail32 (x : Nat) : logtail_int 32 (x : Int) = ((x / 2 ^ 32 : Nat) : Int) := by
  simp only [logtail_int, _shr_int_general, Int.shiftr]
  simp [iterate_div2]

variable [SailChoice]

theorem nat_of_int_natCast (n : Nat) : (nat_of_int (n : Int) : SailM Nat) = pure n := by
  simp [nat_of_int, assert]; rfl

/-- The model's packed add at `32 * k` bits and 32-bit lanes is `addLanes k`, given more fuel than
lanes. -/
theorem simd_add_spec_fuel_32 (k : Nat) (fuel : Int) (hf : (k : Int) < fuel) (x y : Nat) :
    simd_add_spec_fuel fuel (32 * k) 32 x y = pure (addLanes k x y) := by
  induction k generalizing fuel x y with
  | zero =>
    rw [simd_add_spec_fuel]
    have : (fuel ≤b 0) = false := by simp; omega
    simp [this, addLanes]
  | succ k ih =>
    rw [simd_add_spec_fuel]
    have h1 : (fuel ≤b 0) = false := by simp; omega
    have h2 : (32 * (k + 1) == 0) = false := by simp
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [show ((32 * (k + 1) : Nat) : Int) - ((32 : Nat) : Int) = ((32 * k : Nat) : Int) by
        push_cast; omega,
      nat_of_int_natCast, show ((32 : Nat) : Int) = 32 from rfl, logtail32, logtail32,
      nat_of_int_natCast, nat_of_int_natCast]
    simp only [pure_bind]
    rw [ih (fuel - 1) (by omega)]
    simp only [pure_bind, logapp, show ((32 : Nat) : Int) = 32 from rfl, loghead32,
      show (2 : Int) ^ 32 = 4294967296 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl]
    rw [← nat_of_int_natCast]
    congr 1
    rw [show ((2 : Int) ^ (32 : Int) : Int) = 4294967296 from rfl]
    simp only [addLanes, show (2 : Nat) ^ 32 = 4294967296 from rfl]
    generalize addLanes k (x / 4294967296) (y / 4294967296) = a
    omega

/-! ## Kraken -/

omit [SailChoice] in
theorem addLanes_succ (k x y : Nat) (hx : x < 2 ^ (32 * (k + 1))) (hy : y < 2 ^ (32 * (k + 1))) :
    (addLanes k (x >>> 32 % 2 ^ (32 * (k + 1) - 32)) (y >>> 32 % 2 ^ (32 * (k + 1) - 32)) *
        2 ^ 32 + (x % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32) % 2 ^ (32 * (k + 1)) =
      addLanes (k + 1) x y := by
  have e : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [show 32 * (k + 1) - 32 = 32 * k by omega, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  rw [e] at hx hy ⊢
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)]
  have hl := addLanes_lt k (x / 2 ^ 32) (y / 2 ^ 32)
  have := Nat.mod_lt (x % 2 ^ 32 + y % 2 ^ 32) (show 2 ^ 32 > 0 by decide)
  simp only [addLanes]
  rw [Nat.mod_eq_of_lt]
  · omega
  · generalize addLanes k (x / 2 ^ 32) (y / 2 ^ 32) = A at hl ⊢
    generalize (x % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32 = B at this ⊢
    generalize 2 ^ (32 * k) = P at hl
    omega

omit [SailChoice] in
/-- Kraken's packed 32-bit add at width `32 * k` is `addLanes k`. -/
theorem packedAdd_toNat (k : Nat) : ∀ (w : Nat) (_ : w = 32 * k) (a b : BitVec w),
    (BitVec.packedBinOp 32 (· + ·) a b).toNat = addLanes k a.toNat b.toNat := by
  induction k with
  | zero =>
    intro w hw a b
    subst hw
    have := a.isLt
    simp [addLanes] at this ⊢
    omega
  | succ k ih =>
    intro w hw a b
    rw [BitVec.packedBinOp]
    have hc : ¬ (32 = 0 ∨ w < 32) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hc)]
    simp only [BitVec.toNat_setWidth, BitVec.append_eq, BitVec.toNat_append, BitVec.take,
      BitVec.drop, BitVec.extractLsb'_toNat, BitVec.toNat_add]
    rw [ih (w - 32) (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
      Nat.shiftLeft_eq]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have ha := a.isLt
    have hb := b.isLt
    generalize a.toNat = x at ha ⊢
    generalize b.toNat = y at hb ⊢
    subst hw
    exact addLanes_succ k x y ha hb

omit [SailChoice] in
/-- Kraken's packed 32-bit add at a multiple of 32 bits is commutative. -/
theorem packedAdd_comm {w k : Nat} (hw : w = 32 * k) (a b : BitVec w) :
    BitVec.packedBinOp 32 (· + ·) a b = BitVec.packedBinOp 32 (· + ·) b a := by
  apply BitVec.eq_of_toNat_eq
  rw [packedAdd_toNat k w hw, packedAdd_toNat k w hw, addLanes_comm]

/-! ## Both -/

/-- The model's `simd_add_spec` at `B = 32 * k` bits (`k < 1024`) and 32-bit lanes is Kraken's
`packedBinOp 32 (· + ·)`. -/
theorem simd_add_spec_packed {B k : Nat} (hB : B = 32 * k) (hk : k < 1024) (a b : BitVec B) :
    simd_add_spec B 32 a.toNat b.toNat = pure (BitVec.packedBinOp 32 (· + ·) a b).toNat := by
  rw [simd_add_spec, packedAdd_toNat k B hB]
  generalize a.toNat = x
  generalize b.toNat = y
  subst hB
  exact simd_add_spec_fuel_32 k 1024 (by omega) x y

end KrakenRefinement.Model.Simd
