import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Flags

/-!
# What `rbAcc`, `wbByte` and `wr64` mean: little-endian bytes

`rbAcc`, `wbByte`, `wbMem` and `wr64` are the model's own loop accumulators (Memory.lean,
Mem64.lean). This file characterises them independently of the loop:

* `getLsbD_rbAcc`: bit `i` of the value read is bit `i % 8` of byte `i / 8`, so byte 0 is the
  least significant (`rbAcc_four`, `rbAcc_eight` give the `++` forms);
* `getLsbD_wbByte`: byte `k` written is bits `8k+7 .. 8k` of the value;
* `getElem?_wr64_self`/`getElem?_wr64_of_ne`: after `wr64 m x v`, key `memKey (x + k)` (`k < 8`)
  holds byte `k` of `v`, and every other key is unchanged;
* `rbAcc_wbByte`: reading the 8 bytes back gives `v`.
-/

open Sail Out

namespace KrakenRefinement.Model

theorem getLsbD_updateSubrange_byte {w : Nat} (v : BitVec w) (k : Nat) (hk : 8 * k + 8 ≤ w)
    (x : BitVec 8) (i : Nat) :
    (Sail.BitVec.updateSubrange v ((8 * (k : Int) + 7).toNat) ((8 * (k : Int)).toNat)
      (BitVec.setWidth _ x)).getLsbD i =
      if 8 * k ≤ i ∧ i < 8 * k + 8 then x.getLsbD (i - 8 * k) else v.getLsbD i := by
  rw [Sail.BitVec.updateSubrange, getLsbD_updateSubrange', BitVec.getLsbD_setWidth]
  have e1 : (8 * (k : Int) + 7).toNat = 8 * k + 7 := by omega
  have e2 : (8 * (k : Int)).toNat = 8 * k := by omega
  simp only [e1, e2, show 8 * k + 7 - 8 * k + 1 = 8 by omega]
  by_cases h1 : 8 * k ≤ i <;> by_cases h2 : i < 8 * k + 8
  · simp [-BitVec.getLsbD_eq_getElem, h1, h2, show i < w by omega, show i - 8 * k < 8 by omega]
  · simp [h2]
  · simp [h1]
  · omega

/-- Bit `i` of the first `k` bytes read: byte `i / 8`, bit `i % 8`, or zero above `8k`. -/
theorem getLsbD_rbAcc_le (n : Nat) (f : Nat → BitVec 8) (k : Nat) (hk : k ≤ n) (i : Nat) :
    (rbAcc n f k).getLsbD i = (decide (i < 8 * k) && (f (i / 8)).getLsbD (i % 8)) := by
  induction k with
  | zero => simp [-BitVec.getLsbD_eq_getElem, rbAcc]
  | succ k ih =>
    rw [rbAcc, getLsbD_updateSubrange_byte _ _ (by omega), ih (by omega)]
    by_cases h1 : 8 * k ≤ i <;> by_cases h2 : i < 8 * k + 8
    · have hq : i / 8 = k := by omega
      simp [-BitVec.getLsbD_eq_getElem, h1, h2, hq, show i - 8 * k = i % 8 by omega,
          show i < 8 * (k + 1) by omega]
    · simp [-BitVec.getLsbD_eq_getElem, h2, show ¬ i < 8 * k by omega,
        show ¬ i < 8 * (k + 1) by omega]
    · simp [-BitVec.getLsbD_eq_getElem, h1, show i < 8 * k by omega, show i < 8 * (k + 1) by omega]
    · omega

/-- Little-endian: bit `i` of an `n`-byte read is bit `i % 8` of byte `i / 8`. -/
theorem getLsbD_rbAcc (n : Nat) (f : Nat → BitVec 8) {i : Nat} (hi : i < 8 * n) :
    (rbAcc n f n).getLsbD i = (f (i / 8)).getLsbD (i % 8) := by
  simp [-BitVec.getLsbD_eq_getElem, getLsbD_rbAcc_le n f n (Nat.le_refl n) i, hi]

theorem rbAcc_four (f : Nat → BitVec 8) : rbAcc 4 f 4 = f 3 ++ f 2 ++ f 1 ++ f 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc 4 f hi]
  simp only [BitVec.getLsbD_append]
  have hm : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi8 : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  have : i / 8 < 4 := by omega
  generalize i / 8 = q at *
  generalize i % 8 = r at *
  subst hi8
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul] <;> repeat' split
  all_goals first | omega | rfl | (congr 1; omega)

/-- Bit `j < 8` of byte `k` written: bit `8k + j` of the value. -/
theorem getLsbD_wbByte {n : Nat} (v : BitVec (8 * n)) (k : Nat) {j : Nat} (hj : j < 8) :
    (wbByte v k).getLsbD j = v.getLsbD (8 * k + j) := by
  have e1 : (8 * (k : Int) + 7).toNat = 8 * k + 7 := by omega
  have e2 : (8 * (k : Int)).toNat = 8 * k := by omega
  simp [-BitVec.getLsbD_eq_getElem, wbByte, Sail.BitVec.extractLsb, e1, e2, hj, show j ≤ 7 by omega,
    Nat.add_comm]

/-- Reading back the bytes of a write gives the value written. -/
theorem rbAcc_wbByte {n : Nat} (v : BitVec (8 * n)) : rbAcc n (wbByte v) n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc n _ hi, getLsbD_wbByte v _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

/-- A key no write touches keeps its value. -/
theorem getElem?_wbMem_of_ne (m : Std.ExtHashMap Nat (BitVec 8)) (key : Nat → Nat)
    (byte : Nat → BitVec 8) (n q : Nat) (hq : ∀ k < n, key k ≠ q) :
    (wbMem m key byte n)[q]? = m[q]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wbMem, mem_getElem?_insert_ne (hq n (by omega)), ih (fun k hk => hq k (by omega))]

/-- With pairwise distinct keys, key `j < n` holds byte `j`. -/
theorem getElem?_wbMem_self (m : Std.ExtHashMap Nat (BitVec 8)) (key : Nat → Nat)
    (byte : Nat → BitVec 8) (n : Nat) (hinj : ∀ j < n, ∀ k < n, key j = key k → j = k)
    {j : Nat} (hj : j < n) : (wbMem m key byte n)[key j]? = some (byte j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [wbMem]
    by_cases h : j = n
    · subst h; simp
    · rw [mem_getElem?_insert_ne (fun e => h (hinj j hj n (by omega) e.symm)),
        ih (fun a ha b hb => hinj a (by omega) b (by omega)) (by omega)]

theorem memKey_add_ofNat (x : BitVec 64) {k : Nat} (hk : k < 2 ^ 48) :
    memKey (x + BitVec.ofNat 64 k) = (x.toNat + k) % 2 ^ 48 := by
  simp only [memKey, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 48 ∣ 2 ^ 64)]

/-- The 8 keys of an access are pairwise distinct. -/
theorem memKey_add_inj (x : BitVec 64) {j k : Nat} (hj : j < 8) (hk : k < 8)
    (h : memKey (x + BitVec.ofNat 64 j) = memKey (x + BitVec.ofNat 64 k)) : j = k := by
  rw [memKey_add_ofNat x (by omega), memKey_add_ofNat x (by omega)] at h
  omega

/-- After `wr64 m x v`, the key of byte `j` holds bits `8j+7 .. 8j` of `v`. -/
theorem getElem?_wr64_self (m : Std.ExtHashMap Nat (BitVec 8)) (x v : BitVec 64) {j : Nat}
    (hj : j < 8) : (wr64 m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := 8) v j) :=
  getElem?_wbMem_self m _ _ 8 (fun _ ha _ hb => memKey_add_inj x ha hb) hj

/-- After `wr64 m x v`, every key outside the 8 written ones is unchanged. -/
theorem getElem?_wr64_of_ne (m : Std.ExtHashMap Nat (BitVec 8)) (x v : BitVec 64) {q : Nat}
    (hq : ∀ k < 8, memKey (x + BitVec.ofNat 64 k) ≠ q) : (wr64 m x v)[q]? = m[q]? :=
  getElem?_wbMem_of_ne m _ _ 8 q hq

/-- The 8-byte form of `getLsbD_rbAcc`. -/
theorem rbAcc_eight (f : Nat → BitVec 8) :
    rbAcc 8 f 8 = f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc 8 f hi]
  simp only [BitVec.getLsbD_append]
  have : i / 8 < 8 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi8 : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  generalize i / 8 = q at *
  generalize i % 8 = r at *
  subst hi8
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul] <;> repeat' split
  all_goals first | omega | rfl | (congr 1; omega)

end KrakenRefinement.Model
