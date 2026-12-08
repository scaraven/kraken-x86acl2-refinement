import KrakenRefinement.Model.Common

/-!
# Vector registers: Kraken's `RegZmms` against the model's `zmms` vector (EXTEND-ABC §4.2)

`R` relates the two by `σ.regs.get? .zmms = some (zmmVec d.zmms)` (`RegsAgree`). This file has
what the SSE and VEX forms need on both sides of that equation:

* `mmIdx`, `zmmVec_set512`, `getElem_zmmVec`: a Kraken register write `set512 r v` is the model's
  vector update at index `mmIdx r`, and a Kraken read `get512 r` is the model's element there;
* `changeSlice_low`: the model's partial write of the low `m` bits of a register
  (`changeSlice_bits x 0 m v`) is Kraken's `replaceLow`;
* `xmmi_size16_run`, `write_xmmi_size16_run`: the model's legacy SSE register accessors at 16
  bytes (register type 1: the bits above 128 are kept).

The VEX accessors (register types 2 and 3, which clear the bits above 128 or 256) are not here
yet; they come with the first VEX form.

All bit-level statements are at abstract widths or are proved bitwise with `getLsbD`, never by
evaluating a 512-bit literal (EXTEND-ABC §7, risk "512-bit `zmmVec` terms").
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-! ## Register numbers -/

/-- The hardware number of a vector register. -/
def mmIdx : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12
  | .mm13 => 13 | .mm14 => 14 | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18
  | .mm19 => 19 | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23 | .mm24 => 24
  | .mm25 => 25 | .mm26 => 26 | .mm27 => 27 | .mm28 => 28 | .mm29 => 29 | .mm30 => 30
  | .mm31 => 31

theorem mmIdx_lt (r : RegMm) : mmIdx r < 32 := by cases r <;> decide

/-- A Kraken register write is the model's vector update at the register's number. -/
theorem zmmVec_set512 (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    zmmVec (z.set512 r v) = (zmmVec z).set (mmIdx r) v (mmIdx_lt r) := by
  cases r <;> rfl

/-- A Kraken register read is the model's vector element at the register's number. -/
theorem getElem_zmmVec (z : RegZmms) (r : RegMm) :
    (zmmVec z)[mmIdx r]'(mmIdx_lt r) = z.get512 r := by
  cases r <;> rfl

/-! ## Partial writes, at abstract widths -/

theorem append_eq_append {a b : Nat} (p : BitVec a) (q : BitVec b) : BitVec.append p q = p ++ q :=
  rfl

/-- The model's write of the low `m` bits of a register, `changeSlice_bits x 0 m v`, is Kraken's
`replaceLow`. -/
theorem changeSlice_low {n m : Nat} (hm : m ≤ n) (hm0 : 0 < m) (x : BitVec n) (v : BitVec m) :
    changeSlice_bits x 0 m v = x.replaceLow v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [changeSlice_bits, BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.replaceLow, BitVec.drop, append_eq_append]
  simp [BitVec.getLsbD_append, hi, show m - 1 + 1 = m by omega]
  by_cases him : i < m
  · simp [him]
  · simp [him, show i - m < n - m by omega, show m + (i - m) = i by omega,
      BitVec.getLsbD_of_ge v i (by omega), hi]

theorem bits_of_int_toNatInt {n : Nat} (v : BitVec n) :
    bits_of_int (((BitVec.toNatInt v).toNat : Nat) : Int) n = v := by
  simp [bits_of_int_eq, Sail.BitVec.toNatInt]

/-! ## The model's `zmms` vector -/

theorem getElem!_int {α : Type} [Inhabited α] (Z : Vector α 32) (i : Int) (hi : i.toNat < 32) :
    Z[i]! = Z[i.toNat]'hi := by
  simp [hi]; rfl

theorem toNatInt_zeroExtend5 (idx : BitVec 4) :
    (BitVec.toNatInt (Sail.BitVec.zeroExtend idx 5)).toNat = idx.toNat := by
  simp [Sail.BitVec.toNatInt, Sail.BitVec.zeroExtend]; omega

/-- The model's read of register `idx` (a 4-bit index, so 0..15). -/
theorem zmm_read (Z : Vector (BitVec 512) 32) (idx : BitVec 4) :
    Z[BitVec.toNatInt (Sail.BitVec.zeroExtend idx 5)]! = Z[idx.toNat]'(by omega) := by
  rw [getElem!_int _ _ (by rw [toNatInt_zeroExtend5]; omega)]; simp only [toNatInt_zeroExtend5]

theorem vectorUpdate_eq_set {α : Type} {n : Nat} (Z : Vector α n) (i : Nat) (h : i < n) (a : α) :
    vectorUpdate Z i a = Z.set i a h := by
  apply Vector.ext; intro j hj
  simp only [vectorUpdate, Vector.set!_eq_setIfInBounds, Vector.getElem_setIfInBounds,
    Vector.getElem_set]

variable [SailChoice]

/-- Legacy SSE read of `xmm[idx]` (16 bytes). -/
theorem xmmi_size16_run {σ : XState} {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (idx : BitVec 4) :
    (xmmi_size 0b10000#5 idx).run σ = .ok ((Z[idx.toNat]'(by omega)).setWidth 128) σ := by
  simp +decide only [xmmi_size, rx128, rz128, ↓reduceIte, run_bind, readReg_run hz, run_pure,
    zmm_read]; rfl

/-- Legacy SSE write of `xmm[idx]` (16 bytes, register type 1): bits 128-511 are kept. -/
theorem write_xmmi_size16_run {σ : XState} {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (idx : BitVec 4) (v : BitVec 128) :
    (write_xmmi_size 0b10000#5 idx (BitVec.toNatInt v)).run σ = .ok ()
      { σ with regs := σ.regs.insert .zmms (Z.set idx.toNat
          ((Z[idx.toNat]'(by omega)).replaceLow v) (by omega)) } := by
  simp +decide only [write_xmmi_size, wx128, wz128, ↓reduceIte, run_bind, readReg_run hz,
    run_pure, zmm_read]
  rw [writeReg_run, toNatInt_zeroExtend5, changeSlice_low (by omega) (by omega),
    bits_of_int_toNatInt, vectorUpdate_eq_set _ _ (by omega)]


/-! ## VEX register accessors (register types 2 and 3) -/

omit [SailChoice] in
/-- A VEX write of the low `m` bits after `loghead m` (register types 2/3) is a zero extension. -/
theorem changeSlice_loghead {n m : Nat} (hm : m ≤ n) (hm0 : 0 < m) (x : BitVec n)
    (v : BitVec m) :
    changeSlice_bits (Sail.BitVec.zeroExtend (loghead_bits m x) n) 0 m v =
      Sail.BitVec.zeroExtend v n := by
  rw [changeSlice_low hm hm0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.replaceLow, loghead_bits, sail_mask, Sail.BitVec.length,
    show (m ≤b n) = true from by simp [hm], ↓reduceIte, Sail.BitVec.truncate,
    Sail.BitVec.zeroExtend, BitVec.drop, append_eq_append]
  simp [BitVec.getLsbD_append, hi]
  by_cases him : i < m
  · simp [him]
  · simp [him, BitVec.getLsbD_of_ge v i (by omega)]

omit [SailChoice] in
theorem bits_of_int_toNatInt_setWidth {k : Nat} (v : BitVec k) (m : Nat) :
    bits_of_int (((BitVec.toNatInt v).toNat : Nat) : Int) m = v.setWidth m := by
  apply BitVec.eq_of_toNat_eq
  simp [bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_setWidth]

omit [SailChoice] in
theorem toNatInt_zeroExtend5' (idx : BitVec 4) :
    BitVec.toNatInt (Sail.BitVec.zeroExtend idx 5) = (idx.toNat : Int) := by
  have := toNatInt_zeroExtend5 idx
  have h0 : 0 ≤ BitVec.toNatInt (Sail.BitVec.zeroExtend idx 5) := by
    simp [BitVec.toNatInt]
  omega

/-- VEX read of `xmm[idx]` (`nb = 16`, `B = 128`) or `ymm[idx]` (`nb = 32`, `B = 256`),
zero-extended to 512 bits. -/
theorem zmmi_size_run {σ : XState} {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (idx : BitVec 4) (nb : BitVec 7) (B : Nat)
    (hB : nb = 16#7 ∧ B = 128 ∨ nb = 32#7 ∧ B = 256) :
    (zmmi_size nb (Sail.BitVec.zeroExtend idx 5)).run σ =
      .ok (Sail.BitVec.zeroExtend ((Z[idx.toNat]'(by omega)).setWidth B) 512) σ := by
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp +decide only [zmmi_size, rz128, rz256, ↓reduceIte, run_bind, readReg_run hz, run_pure,
      zmm_read]
    simp [Sail.BitVec.truncate]

/-- VEX write of `xmm[idx]` (`nb = 16`, register type 2) or `ymm[idx]` (`nb = 32`, register type
3): the low `B` bits of `v`, and every bit from `B` up cleared. -/
theorem write_zmmi_size_run {σ : XState} {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (idx : BitVec 4) {k : Nat} (v : BitVec k) (nb : BitVec 7)
    (rt : Int) (B : Nat) (hB : nb = 16#7 ∧ rt = 2 ∧ B = 128 ∨ nb = 32#7 ∧ rt = 3 ∧ B = 256) :
    (write_zmmi_size nb (Sail.BitVec.zeroExtend idx 5) (BitVec.toNatInt v).toNat
        { regtype := rt }).run σ = .ok ()
      { σ with regs := σ.regs.insert .zmms (Z.set idx.toNat
          (Sail.BitVec.zeroExtend (v.setWidth B) 512) (by omega)) } := by
  rcases hB with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp +decide only [write_zmmi_size, wz128, wz256, ↓reduceIte, run_bind, readReg_run hz,
      run_pure, zmm_read]
    rw [writeReg_run, toNatInt_zeroExtend5, changeSlice_loghead (by omega) (by omega),
      bits_of_int_toNatInt_setWidth, vectorUpdate_eq_set _ _ (by omega)]

end KrakenRefinement.Model
