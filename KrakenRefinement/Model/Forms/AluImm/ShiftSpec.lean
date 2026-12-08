import KrakenRefinement.Model.Forms.AluImm.Shift
import KrakenRefinement.Model.Forms.AddFlags

/-!
# Stage C2 (B2 `AluImm`): the 64-bit rotate and shift specs, by count

For `rol_spec_64`, `sal_shl_spec_64`, `shr_spec_64` (through `shiftSpec k 8`) and a count
`c : BitVec 6`, the result, output flags and undefined mask in three cases: `c = 0` (nothing
changes), `c = 1`, `2 ≤ c`. Each flag is given as `bool_to_bits` of a Boolean.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The undefined mask with OF set. -/
def ofMask : BitVec 32 := _update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1

/-- The undefined mask with AF and OF set. -/
def afOfMask : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1

omit [SailChoice] in
theorem rotate_left_bits_eq (a : BitVec 64) (c : BitVec 6) :
    rotate_left_bits a 64 (BitVec.toNatInt c) = a.rotateLeft c.toNat := by
  have hc := c.isLt
  simp only [rotate_left_bits, BitVec.toNatInt]
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt (by omega : c.toNat < 64)]
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show -(64 - Int.ofNat c.toNat) = Int.negSucc (63 - c.toNat) by
    rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega]
  simp only [show 63 - c.toNat + 1 = 64 - c.toNat by omega]

theorem b_xor_run (x y : BitVec 1) (σ : XState) :
    (b_xor (BitVec.toNatInt x) (BitVec.toNatInt y)).run σ =
      .ok (if x = y then 0 else 1) σ := by
  have hx : x = 0#1 ∨ x = 1#1 := by bv_omega
  have hy : y = 0#1 ∨ y = 1#1 := by bv_omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

omit [SailChoice] in
theorem extractLsb_00 (r : BitVec 64) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  cases h : r.getLsbD 0 <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

omit [SailChoice] in
theorem rotateLeft_zero' (a : BitVec 64) : a.rotateLeft 0 = a := by
  have : a >>> 64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp [BitVec.rotateLeft_def, this]

theorem shiftSpec_rol (sz a c f) : shiftSpec 0 sz a c f = rol_spec sz a c f := rfl
theorem shiftSpec_shl (sz a c f) : shiftSpec 4 sz a c f = sal_shl_spec sz a c f := rfl
theorem shiftSpec_shr (sz a c f) : shiftSpec 5 sz a c f = shr_spec sz a c f := rfl

theorem rol64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  simp only [shiftSpec, ↓reduceIte, rol_spec, rol_spec_64, rotate_left_bits_eq]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.toNat_ofNat, Nat.zero_mod, rotateLeft_zero']
  rfl

omit [SailChoice] in
theorem logbit_63 (r : BitVec 64) : logbit_bits 63 r = bool_to_bits r.msb := by
  rw [← sf_spec64_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  simp [logbit_bits, sf_spec64, Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.access,
    BitVec.join1]
  have : r[63]! = r[63] := by simp
  rw [this]; cases r[63] <;> rfl

omit [SailChoice] in
theorem bits_xor (p q : Bool) :
    bits_of_int (if bool_to_bits p = bool_to_bits q then 0 else 1) 1 = bool_to_bits (p != q) := by
  cases p <;> cases q <;> decide

omit [SailChoice] in
theorem eq_bits_nat_c (c : BitVec 6) (k : Nat) (hk : k < 64) (h : c.toNat ≠ k) :
    eq_bits_nat c k = false :=
  eq_bits_nat_eq_false (by simpa using hk) (fun e => h (by rw [e]; simp; omega))

theorem rol64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 8 a 1#6 f).run σ = .ok (a.rotateLeft 1,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits ((a.rotateLeft 1).getLsbD 0)))
        (bool_to_bits ((a.rotateLeft 1).getLsbD 0 != (a.rotateLeft 1).msb)), 0#32) σ := by
  simp only [shiftSpec, ↓reduceIte, rol_spec, rol_spec_64, rotate_left_bits_eq]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_00, logbit_63, bits_xor]
  rfl

theorem rol64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpec 0 8 a c f).run σ = .ok (a.rotateLeft c.toNat,
      _update_rflagsbits_cf f (bool_to_bits ((a.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  simp only [shiftSpec, ↓reduceIte, rol_spec, rol_spec_64, rotate_left_bits_eq]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_00]
  rfl

theorem pf_spec64_run (r : BitVec 64) (σ : XState) :
    (pf_spec64 r).run σ = .ok (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) σ := by
  simp only [pf_spec64, logbitp_int, run_bind, run_pure]
  rw [← pf_eq]
  rfl

omit [SailChoice] in
theorem shl_res (a : BitVec 64) (c : BitVec 6) :
    bits_of_int (ash_left_int (BitVec.toNatInt a) (BitVec.toNatInt c).toNat) 64 =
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

/-- The flags `shl`/`shr` write for a count of at least 1: CF and the result's PF ZF SF. -/
def shiftFlags (f : BitVec 32) (cf : Bool) (r : BitVec 64) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

theorem shl64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_64, shl_res, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.shiftLeft_zero]
  rfl

omit [SailChoice] in
theorem zf_spec_toNat (r : BitVec 64) :
    zf_spec (BitVec.toNatInt r).toNat = bool_to_bits (r == 0) := by
  have := zf_spec_eq r
  simpa [BitVec.toNatInt] using this

omit [SailChoice] in
theorem zf_spec_toNat' (r : BitVec 64) : zf_spec r.toNat = bool_to_bits (r == 0) := by
  have := zf_spec_toNat r
  simpa [BitVec.toNatInt] using this

omit [SailChoice] in
theorem extractLsb_6363 (r : BitVec 64) : Sail.BitVec.extractLsb r 63 63 = bool_to_bits r.msb :=
  sf_spec64_eq r

theorem bitslice_run (a : BitVec 64) (low : Int) (h0 : 0 ≤ low) (h : low + 1 ≤ 64) (σ : XState) :
    (bitslice a low 1).run σ = .ok (bool_to_bits (a.getLsbD low.toNat)) σ := by
  have h2 : low + 1 ≤ ((64 : Nat) : Int) := by omega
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

theorem shl64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 8 a 1#6 f).run σ = .ok (a <<< 1,
      _update_rflagsbits_of (shiftFlags f a.msb (a <<< 1)) (bool_to_bits (a.msb != (a <<< 1).msb)),
      afMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_64, shl_res, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_6363, logbit_63, bits_xor, pf_spec64_run,
    zf_spec_toNat, sf_spec64_eq]
  rfl

theorem shl64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpec 4 8 a c f).run σ = .ok (a <<< c.toNat,
      shiftFlags f (a.getLsbD (64 - c.toNat)) (a <<< c.toNat), afOfMask) σ := by
  have hc64 : c.toNat < 64 := c.isLt
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_64, shl_res]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h64 : ¬ ((64 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice_run a (64 - (c.toNat : Int)) (by omega) (by omega),
    show (64 - (c.toNat : Int)).toNat = 64 - c.toNat by omega,
    pf_spec64_run, Int.toNat_natCast, zf_spec_toNat', sf_spec64_eq, run_pure]
  rfl

omit [SailChoice] in
theorem iterate_div2 (n : Nat) (x : Int) :
    Sail.Nat.iterate (fun x : Int => x / 2) n x = x / 2 ^ n := by
  induction n generalizing x with
  | zero => simp [Sail.Nat.iterate]
  | succ k ih =>
    rw [Sail.Nat.iterate, ih, Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

omit [SailChoice] in
theorem shr_res (a : BitVec 64) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt a)
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65))) 64 = a >>> c.toNat := by
  have hc64 : c.toNat < 64 := c.isLt
  have ht : BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65) = -(c.toNat : Int) := by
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
    have : a.toNat / 2 ^ c.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]

theorem shr64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_64, shr_res, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.ushiftRight_zero]
  rfl

theorem shr64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 8 a 1#6 f).run σ = .ok (a >>> 1,
      _update_rflagsbits_of (shiftFlags f (a.getLsbD 0) (a >>> 1)) (bool_to_bits a.msb),
      afMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_64, shr_res, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00, extractLsb_6363, pf_spec64_run,
    zf_spec_toNat, sf_spec64_eq]
  rfl

theorem shr64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpec 5 8 a c f).run σ = .ok (a >>> c.toNat,
      shiftFlags f (a.getLsbD (c.toNat - 1)) (a >>> c.toNat), afOfMask) σ := by
  have hc64 : c.toNat < 64 := c.isLt
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_64, shr_res]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h64 : ¬ ((64 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice_run a ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec64_run, Int.toNat_natCast, zf_spec_toNat', sf_spec64_eq, run_pure]
  rfl

end KrakenRefinement.Model.AluImm
