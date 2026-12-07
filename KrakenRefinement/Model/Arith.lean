import KrakenRefinement.Model.Memory

/-!
# Address arithmetic (DESIGN §1.2 "Instruction and stack pointer", "Memory keying")

`Canonical` (Statement/Defs) in terms of `toInt`; the model's `bits_of_int` is `BitVec.ofInt`;
`add_to_iptr` on a canonical rip; the app-view key `byteKey` of a 48-bit address is `memKey`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

theorem eq_bits_nat_eq_false {n k : Nat} {v : BitVec n} (hk : k < 2 ^ n)
    (h : v ≠ BitVec.ofNat n k) : eq_bits_nat v k = false := by
  have : v.toNat ≠ k := fun e => h (BitVec.eq_of_toNat_eq (by simp [e, Nat.mod_eq_of_lt hk]))
  simp [eq_bits_nat, BitVec.toNatInt]; omega

/-- The first address of a range of canonical addresses is canonical. -/
theorem canonical_of_offsets {x : BitVec 64} {n : Nat}
    (h : ∀ k ≤ n, Canonical (x + BitVec.ofNat 64 k)) : Canonical x := by
  simpa using h 0 (Nat.zero_le n)

/-- Shifting a range of canonical offsets from `x` by `a`. -/
theorem canonical_offsets_shift {x : BitVec 64} {a m n : Nat}
    (h : ∀ k ≤ n, Canonical (x + BitVec.ofNat 64 k)) (ham : a + m ≤ n) :
    ∀ k ≤ m, Canonical (x + BitVec.ofNat 64 a + BitVec.ofNat 64 k) := by
  intro k hk
  have := h (a + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem canonical_iff (a : BitVec 64) :
    Canonical a ↔ -(2 ^ 47 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 47 := by
  rw [Canonical, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
  have := a.isLt
  simp only [Int.bmod]
  generalize a.toNat = n at *
  constructor <;> intro h <;> split at * <;> omega

theorem bits_of_int_eq (x : Int) (n : Nat) : bits_of_int x n = BitVec.ofInt n x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, bits_of_int, Sail.get_slice_int, BitVec.toInt_eq_toNat_bmod]
  have h1 : ((2 : Int) ^ n) ∣ 2 ^ (0 + n + 1) := ⟨2, by rw [Nat.zero_add, Int.pow_succ]⟩
  have h2 : (0 : Int) ≤ x % 2 ^ (0 + n + 1) := Int.emod_nonneg _
      (Int.ne_of_gt (Int.pow_pos (by decide)))
  have : ((BitVec.extractLsb' 0 n (BitVec.ofInt (0 + n + 1) x)).toNat : Int) = x % 2 ^ n := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Int.natCast_emod]
    simp only [Int.natCast_pow, Int.cast_ofNat_Int]
    rw [
      Int.toNat_of_nonneg h2, Int.emod_emod_of_dvd _ h1]
  rw [this]; simpa [Int.natCast_pow] using Int.emod_bmod x (2 ^ n)

theorem toInt_setWidth48_of_canonical {a : BitVec 64} (h : Canonical a) :
    (a.setWidth 48).toInt = a.toInt := by
  rw [canonical_iff, BitVec.toInt_eq_toNat_bmod] at h
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
  have := a.isLt
  simp only [Int.bmod] at *
  generalize a.toNat = n at *
  split at * <;> split at * <;> omega

theorem sail_mask_signed_48 (a : BitVec 48) : sail_mask_signed 48 a = a := by
  simp [sail_mask_signed, Sail.BitVec.length, Sail.BitVec.truncate]

/-- The app-view key of byte `k` of an access at the 48-bit truncation of `a`. -/
theorem byteKey_setWidth (a : BitVec 64) (k : Nat) :
    byteKey (a.setWidth 48) k = memKey (a + BitVec.ofNat 64 k) := by
  simp only [byteKey, sail_mask_signed_48, BitVec.addInt, memKey, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 48 (k : Int) = BitVec.ofNat 48 k from by simp, BitVec.toNat_ofNat]
  omega

variable [SailChoice]

theorem add_to_iptr_run (σ : XState) {x : BitVec 64} (d : Nat) (hx : Canonical x) (hd : d < 2 ^ 47)
    (hxd : Canonical (x + BitVec.ofNat 64 d)) :
    (add_to_iptr .Mode_64bit (x.setWidth 48) (BitVec.ofNat 48 d)).run σ =
      .ok ((x + BitVec.ofNat 64 d).setWidth 48) σ := by
  have hdi : (BitVec.ofNat 48 d).toInt = d := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]; simp only [Int.bmod]; split <;> omega
  have hsum : (x + BitVec.ofNat 64 d).toInt = x.toInt + d := by
    rw [canonical_iff] at hx
    rw [BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod (BitVec.ofNat 64 d), BitVec.toNat_ofNat]
    simp only [Int.bmod]; split <;> split <;> omega
  have hc := hxd; rw [canonical_iff, hsum] at hc
  simp only [add_to_iptr, run_bind, in_64bit_mode, ↓reduceIte, canonical_address_p_run,
    toInt_setWidth48_of_canonical hx, hdi, bits_of_int_eq]
  generalize hv : x.toInt + (d : Int) = v at hc hsum
  have h49 : (BitVec.ofInt 49 v).toInt = v := by
    rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
  simp only [h49, decide_eq_true hc, ↓reduceIte, run_pure]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [toInt_setWidth48_of_canonical hxd, hsum, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth,
    BitVec.toInt_setWidth, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  simp only [Int.bmod]; split <;> omega

end KrakenRefinement.Model
