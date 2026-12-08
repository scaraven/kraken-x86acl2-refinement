import KrakenRefinement.Model.Forms.Shift2.Spec32
import KrakenRefinement.Model.Forms.AluImm.Shrd

/-!
# Stage E3 (`S_shift2`): the `shld` specs (64 and 32 bits) and the `shrd` spec at 32 bits

For a count `c : BitVec 6` of 0, 1 and at least 2 (and below 32 at 32 bits): the result, the
result-undefined flag (always `false`: the count is below the width), the output flags and the
undefined mask.
* `shldRes a b c`: the high 64 bits of `(a ++ b) <<< c` (`shld_res`: the model's Int arithmetic,
  shift then `logtail 64`); `shldRes32`, `shrdRes32` at 32 bits. The 64-bit `shrd` is
  `AluImm.shrdRes` (`Model/Forms/AluImm/Shrd.lean`).
* CF is `a`'s bit `w - c` for `shld` and `c - 1` for `shrd`; OF is defined only at count 1; AF
  is undefined from count 1, OF from count 2.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Shift2

variable [SailChoice]

/-- The high 64 bits of `(a ++ b) <<< c`: `shld`'s result. -/
def shldRes (a b : BitVec 64) (c : Nat) : BitVec 64 :=
  (((a ++ b) <<< c).extractLsb' 64 64)

omit [SailChoice] in
theorem shld_res (a b : BitVec 64) (c : BitVec 6) :
    bits_of_int (logtail_int 64 (ash_left_int (BitVec.toNatInt (a ++ b))
      (BitVec.toNatInt (Sail.BitVec.zeroExtend c 64)).toNat)) 64 = shldRes a b c.toNat := by
  have hc : (Sail.BitVec.zeroExtend c 64).toNat = c.toNat := by
    have := c.isLt
    simp [Sail.BitVec.zeroExtend]; omega
  simp only [logtail_int, _shr_int_general, ash_left_int, BitVec.toNatInt, hc,
    show ((64 : Int) ≥b 0) = true from rfl, ↓reduceIte, Sail.Int.shiftr]
  rw [iterate_div2]
  apply BitVec.eq_of_toNat_eq
  simp only [bits_of_int_eq, BitVec.toNat_ofInt, shldRes, BitVec.extractLsb'_toNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  generalize (a ++ b).toNat = x
  have e : ((2 : Int) ^ ((c.toNat : Int))) = ((2 ^ c.toNat : Nat) : Int) := by
    change (2 : Int) ^ (((c.toNat : Nat) : Int).toNat) = _
    simp
  rw [show (Int.ofNat c.toNat).toNat = c.toNat from rfl, e, Int.ofNat_eq_natCast,
    ← Int.natCast_mul]
  generalize x * 2 ^ c.toNat = y
  omega

theorem shld64_spec_zero (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shld_spec 8 a b 0#6 f).run σ = .ok (shldRes a b 0, false, f, 0#32) σ := by
  simp only [shld_spec, shld_spec_64, shrd_srcdst, shld_res, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shld64_spec_one (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shld_spec 8 a b 1#6 f).run σ = .ok (shldRes a b 1, false,
      shrdFlags1 f a.msb (a.msb != (shldRes a b 1).msb) (shldRes a b 1), afMask) σ := by
  simp only [shld_spec, shld_spec_64, shrd_srcdst, shld_res, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_6363, logbit_63, pf_spec64_run, zf_spec_toNat,
    sf_spec64_eq, bits_xor_ite]
  rfl

theorem shld64_spec_ge2 (a b : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shld_spec 8 a b c f).run σ = .ok (shldRes a b c.toNat, false,
      shiftFlags f (a.getLsbD (64 - c.toNat)) (shldRes a b c.toNat), afOfMask) σ := by
  have hc64 : c.toNat < 64 := c.isLt
  have hgt : (BitVec.toNatInt c >b 64) = false := by simp [BitVec.toNatInt]; omega
  simp only [shld_spec, shld_spec_64, shrd_srcdst, shld_res, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h64 : ((c.toNat : Int) ≤ 64) := by omega
  simp only [h64, decide_true, ↓reduceIte, run_bind,
    bitslice_run a (64 - (c.toNat : Int)) (by omega) (by omega),
    show (64 - (c.toNat : Int)).toNat = 64 - c.toNat by omega,
    pf_spec64_run, Int.toNat_natCast, zf_spec_toNat', sf_spec64_eq, run_pure]
  rfl

/-! ## 32 bits -/

/-- The high 32 bits of `(a ++ b) <<< c`. -/
def shldRes32 (a b : BitVec 32) (c : Nat) : BitVec 32 :=
  (((a ++ b) <<< c).extractLsb' 32 32)

/-- The low 32 bits of `(b ++ a) >>> c`. -/
def shrdRes32 (a b : BitVec 32) (c : Nat) : BitVec 32 := ((b ++ a) >>> c).setWidth 32

/-- `shrdFlags1` at 32 bits. -/
def shxdFlags32 (f : BitVec 32) (cf o : Bool) (r : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits o))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

omit [SailChoice] in
theorem srcdst32 (x y : BitVec 32) :
    (bits_of_int (ash_left_int (BitVec.toNatInt x) 32) 64 ||| Sail.BitVec.zeroExtend y 64) =
      x ++ y := by
  have hx : bits_of_int (ash_left_int (BitVec.toNatInt x) 32) 64 = (x.setWidth 64) <<< 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [ash_left_int, bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
    have hb := x.isLt
    generalize x.toNat = v at hb ⊢
    have e : (2 : Int) ^ ((32 : Nat) : Int).toNat = ((2 ^ 32 : Nat) : Int) := by simp
    change (Int.ofNat v * (2 : Int) ^ ((32 : Nat) : Int).toNat % ((2 ^ 64 : Nat) : Int)).toNat = _
    rw [e, Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  rw [hx]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, Sail.BitVec.zeroExtend]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge y i (by omega), show i - 32 < 64 by omega]

omit [SailChoice] in
theorem shld_res32 (a b : BitVec 32) (c : BitVec 6) :
    bits_of_int (logtail_int 32 (ash_left_int (BitVec.toNatInt (a ++ b))
      (BitVec.toNatInt (Sail.BitVec.zeroExtend c 32)).toNat)) 32 = shldRes32 a b c.toNat := by
  have hc : (Sail.BitVec.zeroExtend c 32).toNat = c.toNat := by
    have := c.isLt
    simp [Sail.BitVec.zeroExtend]; omega
  simp only [logtail_int, _shr_int_general, ash_left_int, BitVec.toNatInt, hc,
    show ((32 : Int) ≥b 0) = true from rfl, ↓reduceIte, Sail.Int.shiftr]
  rw [iterate_div2]
  apply BitVec.eq_of_toNat_eq
  simp only [bits_of_int_eq, BitVec.toNat_ofInt, shldRes32, BitVec.extractLsb'_toNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  generalize (a ++ b).toNat = x
  have e : ((2 : Int) ^ ((c.toNat : Int))) = ((2 ^ c.toNat : Nat) : Int) := by
    change (2 : Int) ^ (((c.toNat : Nat) : Int).toNat) = _
    simp
  rw [show (Int.ofNat c.toNat).toNat = c.toNat from rfl, e, Int.ofNat_eq_natCast,
    ← Int.natCast_mul]
  generalize x * 2 ^ c.toNat = y
  omega

omit [SailChoice] in
theorem shrd_res32 (a b : BitVec 32) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt (b ++ a))
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33))) 32 = shrdRes32 a b c.toNat := by
  rw [negc_toInt33, ash_neg, shrdRes32]
  apply BitVec.eq_of_toNat_eq
  simp only [bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_ofInt, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp, Int.ofNat_eq_natCast,
    ← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast]

theorem shld32_spec_zero (x y : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shld_spec 4 (x.setWidth 64) (y.setWidth 64) 0#6 f).run σ =
      .ok ((shldRes32 x y 0).setWidth 64, false, f, 0#32) σ := by
  simp only [shld_spec, shld_spec_32, trunc_setWidth32, srcdst32, shld_res32,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shld32_spec_one (x y : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shld_spec 4 (x.setWidth 64) (y.setWidth 64) 1#6 f).run σ =
      .ok ((shldRes32 x y 1).setWidth 64, false,
        shxdFlags32 f x.msb (x.msb != (shldRes32 x y 1).msb) (shldRes32 x y 1), afMask) σ := by
  simp only [shld_spec, shld_spec_32, trunc_setWidth32, srcdst32, shld_res32,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_3131, logbit_31, pf_spec32_run, zf_spec32_eq,
    sf_spec32_eq, bits_xor_ite]
  rfl

theorem shld32_spec_ge2 (x y : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shld_spec 4 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shldRes32 x y c.toNat).setWidth 64, false,
        shiftFlags32 f (x.getLsbD (32 - c.toNat)) (shldRes32 x y c.toNat), afOfMask) σ := by
  have hgt : (BitVec.toNatInt c >b 32) = false := by simp [BitVec.toNatInt]; omega
  simp only [shld_spec, shld_spec_32, trunc_setWidth32, srcdst32, shld_res32, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h32 : ((c.toNat : Int) ≤ 32) := by omega
  simp only [h32, decide_true, ↓reduceIte, run_bind,
    bitslice32_run x (32 - (c.toNat : Int)) (by omega) (by omega),
    show (32 - (c.toNat : Int)).toNat = 32 - c.toNat by omega,
    pf_spec32_run, Int.toNat_natCast, zf_spec32_toNat, sf_spec32_eq, run_pure]
  rfl

theorem shrd32_spec_zero (x y : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shrd_spec 4 (x.setWidth 64) (y.setWidth 64) 0#6 f).run σ =
      .ok ((shrdRes32 x y 0).setWidth 64, false, f, 0#32) σ := by
  simp only [shrd_spec, shrd_spec_32, trunc_setWidth32, srcdst32, shrd_res32,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shrd32_spec_one (x y : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shrd_spec 4 (x.setWidth 64) (y.setWidth 64) 1#6 f).run σ =
      .ok ((shrdRes32 x y 1).setWidth 64, false,
        shxdFlags32 f (x.getLsbD 0) (x.msb != (shrdRes32 x y 1).msb) (shrdRes32 x y 1),
        afMask) σ := by
  simp only [shrd_spec, shrd_spec_32, trunc_setWidth32, srcdst32, shrd_res32,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00_32, logbit_31, pf_spec32_run, zf_spec32_eq,
    sf_spec32_eq, bits_xor_ite]
  rfl

theorem shrd32_spec_ge2 (x y : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shrd_spec 4 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shrdRes32 x y c.toNat).setWidth 64, false,
        shiftFlags32 f (x.getLsbD (c.toNat - 1)) (shrdRes32 x y c.toNat), afOfMask) σ := by
  have hgt : (BitVec.toNatInt c >b 32) = false := by simp [BitVec.toNatInt]; omega
  simp only [shrd_spec, shrd_spec_32, trunc_setWidth32, srcdst32, shrd_res32, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h32 : ((c.toNat : Int) ≤ 32) := by omega
  simp only [h32, decide_true, ↓reduceIte, run_bind,
    bitslice32_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec32_run, Int.toNat_natCast, zf_spec32_toNat, sf_spec32_eq, run_pure]
  rfl

end KrakenRefinement.Model.Shift2
