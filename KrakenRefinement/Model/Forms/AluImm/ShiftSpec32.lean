import KrakenRefinement.Model.Forms.AluImm.ShiftSpec
import KrakenRefinement.Model.Lib.AluSpec32

/-!
# Stage C2 (B2 `AluImm`): the 32-bit `rol`/`shl`/`shr` specs, by count

For `rol_spec_32`, `sal_shl_spec_32` and `shr_spec_32` (through `shiftSpec k 4` on a
zero-extended 32-bit value `x`) and a count `c : BitVec 6` below 32 (the handler masks the count
to 5 bits without REX.W): the result, output flags and undefined mask for `c = 0` (nothing
changes), `c = 1` and `2 ≤ c < 32`. `shiftFlags32` is the 32-bit twin of `shiftFlags`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The flags `shl`/`shr` write at 32 bits for a count of at least 1: CF and the result's
PF ZF SF. -/
def shiftFlags32 (f : BitVec 32) (cf : Bool) (r : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

omit [SailChoice] in
theorem trunc_setWidth32 (x : BitVec 32) : Sail.BitVec.truncate (x.setWidth 64) 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem shl_res32 (a : BitVec 32) (c : BitVec 6) :
    bits_of_int (ash_left_int (BitVec.toNatInt a) (BitVec.toNatInt c).toNat) 32 =
      a <<< c.toNat := by
  simp only [ash_left_int, bits_of_int_eq, BitVec.toNatInt]
  apply BitVec.eq_of_toNat_eq
  have e : ((2 : Int) ^ ((c.toNat : Int))) = ((2 ^ c.toNat : Nat) : Int) := by
    change (2 : Int) ^ (((c.toNat : Nat) : Int).toNat) = _
    simp
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Int.ofNat_eq_natCast,
    Int.toNat_natCast]
  rw [e, ← Int.natCast_mul]
  norm_cast

omit [SailChoice] in
theorem shr_res32 (a : BitVec 32) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt a)
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33))) 32 = a >>> c.toNat := by
  have hc64 : c.toNat < 64 := c.isLt
  have ht : BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33) = -(c.toNat : Int) := by
    simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
    simp only [Int.bmod]; split <;> omega
  rw [ht]
  simp only [ash_int, bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : c.toNat = 0
  · simp [h0]
  · have h1 : (-(c.toNat : Int) == 0) = false := by simp; omega
    have h2 : (-(c.toNat : Int) >b 0) = false := by simp
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, Sail.Int.shiftr]
    rw [iterate_div2, show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp,
      ← Int.natCast_ediv, BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : a.toNat / 2 ^ c.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]

theorem pf_spec32_run (r : BitVec 32) (σ : XState) :
    (pf_spec32 r).run σ = .ok (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) σ := by
  simp only [pf_spec32, logbitp_int, run_bind, run_pure]
  rw [← pf32_eq]
  rfl

omit [SailChoice] in
theorem zf_spec32_toNat (r : BitVec 32) : zf_spec r.toNat = bool_to_bits (r == 0) := by
  have := zf_spec32_eq r
  simpa [BitVec.toNatInt] using this

omit [SailChoice] in
theorem extractLsb_3131 (r : BitVec 32) : Sail.BitVec.extractLsb r 31 31 = bool_to_bits r.msb :=
  sf_spec32_eq r

omit [SailChoice] in
theorem extractLsb_00_32 (r : BitVec 32) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  cases h : r.getLsbD 0 <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

omit [SailChoice] in
theorem logbit_31 (r : BitVec 32) : logbit_bits 31 r = bool_to_bits r.msb := by
  rw [← sf_spec32_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  simp [logbit_bits, sf_spec32, Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.access,
    BitVec.join1]
  have : r[31]! = r[31] := by simp
  rw [this]; cases r[31] <;> rfl

theorem bitslice32_run (a : BitVec 32) (low : Int) (h0 : 0 ≤ low) (h : low + 1 ≤ 32)
    (σ : XState) :
    (bitslice a low 1).run σ = .ok (bool_to_bits (a.getLsbD low.toNat)) σ := by
  have h2 : low + 1 ≤ ((32 : Nat) : Int) := by omega
  simp only [bitslice, Sail.BitVec.length, run_bind]
  simp only [ge_iff_le, h0, decide_true, Bool.and_true,
    show (0 : Int) < 1 by decide, h2,
    ↓reduceIte, run_pure]
  rw [show low + 1 - 1 = low by omega]
  have hA : ∀ (p : Bool) (m : String), p = true → (assert p m : SailM Unit).run σ = .ok () σ := by
    intro p m hp; subst hp; rfl
  rw [hA _ _ (by simp)]
  dsimp only
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  cases hb : a.getLsbD low.toNat <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

/-! ## `rol` at 32 bits -/

omit [SailChoice] in
theorem rotate_left_bits_eq32 (a : BitVec 32) (c : BitVec 6) (hc : c.toNat < 32) :
    rotate_left_bits a 32 (BitVec.toNatInt c) = a.rotateLeft c.toNat := by
  simp only [rotate_left_bits, BitVec.toNatInt]
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hc]
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show -(32 - Int.ofNat c.toNat) = Int.negSucc (31 - c.toNat) by
    rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega]
  simp only [show 31 - c.toNat + 1 = 32 - c.toNat by omega]

omit [SailChoice] in
theorem rotateLeft_zero32 (a : BitVec 32) : a.rotateLeft 0 = a := by
  have : a >>> 32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp [BitVec.rotateLeft_def, this]

theorem rol32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  rw [shiftSpec_rol]
  simp only [rol_spec, rol_spec_32, trunc_setWidth32, rotate_left_bits_eq32 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zero32]
  rfl

theorem rol32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 4 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateLeft 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft 1).getLsbD 0)))
        (bool_to_bits ((x.rotateLeft 1).getLsbD 0 != (x.rotateLeft 1).msb)), 0#32) σ := by
  rw [shiftSpec_rol]
  simp only [rol_spec, rol_spec_32, trunc_setWidth32, rotate_left_bits_eq32 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true, ↓reduceIte, run_bind,
    b_xor_run, run_pure, extractLsb_00_32, logbit_31, bits_xor]
  rfl

theorem rol32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 4 (x.setWidth 64) c f).run σ = .ok ((x.rotateLeft c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  rw [shiftSpec_rol]
  simp only [rol_spec, rol_spec_32, trunc_setWidth32, rotate_left_bits_eq32 x c hc32]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_00_32]
  rfl

/-! ## `shl` at 32 bits -/

theorem shl32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_32, trunc_setWidth32, shl_res32,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.shiftLeft_zero]
  rfl

theorem shl32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 4 (x.setWidth 64) 1#6 f).run σ = .ok ((x <<< 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags32 f x.msb (x <<< 1))
        (bool_to_bits (x.msb != (x <<< 1).msb)),
      afMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_32, trunc_setWidth32, shl_res32,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_3131, logbit_31, bits_xor,
    pf_spec32_run, zf_spec32_eq, sf_spec32_eq]
  rfl

theorem shl32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 4 (x.setWidth 64) c f).run σ = .ok ((x <<< c.toNat).setWidth 64,
      shiftFlags32 f (x.getLsbD (32 - c.toNat)) (x <<< c.toNat), afOfMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_32, trunc_setWidth32, shl_res32]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h32 : ¬ ((32 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice32_run x (32 - (c.toNat : Int)) (by omega) (by omega),
    show (32 - (c.toNat : Int)).toNat = 32 - c.toNat by omega,
    pf_spec32_run, Int.toNat_natCast, zf_spec32_toNat, sf_spec32_eq, run_pure]
  rfl

/-! ## `shr` at 32 bits -/

theorem shr32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_32, trunc_setWidth32, shr_res32, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.ushiftRight_zero]
  rfl

theorem shr32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 4 (x.setWidth 64) 1#6 f).run σ = .ok ((x >>> 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags32 f (x.getLsbD 0) (x >>> 1)) (bool_to_bits x.msb),
      afMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_32, trunc_setWidth32, shr_res32, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00_32, extractLsb_3131, pf_spec32_run,
    zf_spec32_eq, sf_spec32_eq]
  rfl

theorem shr32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 4 (x.setWidth 64) c f).run σ = .ok ((x >>> c.toNat).setWidth 64,
      shiftFlags32 f (x.getLsbD (c.toNat - 1)) (x >>> c.toNat), afOfMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_32, trunc_setWidth32, shr_res32]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h32 : ¬ ((32 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice32_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec32_run, Int.toNat_natCast, zf_spec32_toNat, sf_spec32_eq, run_pure]
  rfl

end KrakenRefinement.Model.AluImm
