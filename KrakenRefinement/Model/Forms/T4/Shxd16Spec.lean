import KrakenRefinement.Model.Forms.Shift2.ShxdSpec
import KrakenRefinement.Model.Forms.NarrowShift.Spec
import KrakenRefinement.Model.Forms.Rmw.ShiftSpecN

/-!
# Stage T4 (round 3): the model's `shld`/`shrd` specs at 16 bits

`shld_spec 2` / `shrd_spec 2` on zero-extended 16-bit operands `x` (destination) and `y` (source),
for a count `c : BitVec 6` of 0, 1, 2..16 and above 16 (the handler masks the count to 5 bits, so
17..31 occur):
* `shldRes16 x y c`: the high 16 bits of `(x ++ y) <<< c`; `shrdRes16 x y c`: the low 16 bits of
  `(y ++ x) >>> c` (the model's Int arithmetic, `shld_res16`, `shrd_res16`, for every count);
* at counts 0..16 the result-undefined flag is `false`; CF is `x`'s bit `16 - c` (`shld`) or
  `c - 1` (`shrd`), OF is defined only at count 1, AF is undefined from count 1, OF from count 2;
* above 16 the result-undefined flag is `true` (the handler then writes an `undef_read` draw), the
  output flags are the input flags and the undefined mask `bigMask16 f` has CF PF AF ZF SF OF set
  (it is built on `f`, not on 0, but `write_user_rflags` reads only those six bits of it).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowShift

namespace KrakenRefinement.Model.T4

variable [SailChoice]

/-- The high 16 bits of `(a ++ b) <<< c`: `shld`'s result at 16 bits. -/
def shldRes16 (a b : BitVec 16) (c : Nat) : BitVec 16 :=
  (((a ++ b) <<< c).extractLsb' 16 16)

/-- The low 16 bits of `(b ++ a) >>> c`: `shrd`'s result at 16 bits. -/
def shrdRes16 (a b : BitVec 16) (c : Nat) : BitVec 16 := ((b ++ a) >>> c).setWidth 16

/-- The flags `shld`/`shrd` write at count 1 (16 bits): CF, OF and the result's PF ZF SF. -/
def shxdFlags16 (f : BitVec 32) (cf o : Bool) (r : BitVec 16) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits o))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

/-- The model's undefined mask above count 16: `f` with CF PF AF ZF SF OF set. -/
def bigMask16 (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (_update_rflagsbits_of (_update_rflagsbits_pf (_update_rflagsbits_zf
    (_update_rflagsbits_sf (_update_rflagsbits_af f 1#1) 1#1) 1#1) 1#1) 1#1) 1#1

omit [SailChoice] in
theorem srcdst16 (x y : BitVec 16) :
    (bits_of_int (ash_left_int (BitVec.toNatInt x) 16) 32 ||| Sail.BitVec.zeroExtend y 32) =
      x ++ y := by
  have hx : bits_of_int (ash_left_int (BitVec.toNatInt x) 16) 32 = (x.setWidth 32) <<< 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [ash_left_int, bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
    have hb := x.isLt
    generalize x.toNat = v at hb ⊢
    have e : (2 : Int) ^ ((16 : Nat) : Int).toNat = ((2 ^ 16 : Nat) : Int) := by simp
    change (Int.ofNat v * (2 : Int) ^ ((16 : Nat) : Int).toNat % ((2 ^ 32 : Nat) : Int)).toNat = _
    rw [e, Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)]
  rw [hx]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, Sail.BitVec.zeroExtend]
  by_cases h : i < 16
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge y i (by omega), show i - 16 < 32 by omega]

omit [SailChoice] in
theorem shld_res16 (a b : BitVec 16) (c : BitVec 6) :
    bits_of_int (logtail_int 16 (ash_left_int (BitVec.toNatInt (a ++ b))
      (BitVec.toNatInt (Sail.BitVec.zeroExtend c 16)).toNat)) 16 = shldRes16 a b c.toNat := by
  have hc : (Sail.BitVec.zeroExtend c 16).toNat = c.toNat := by
    have := c.isLt
    simp [Sail.BitVec.zeroExtend]; omega
  simp only [logtail_int, _shr_int_general, ash_left_int, BitVec.toNatInt, hc,
    show ((16 : Int) ≥b 0) = true from rfl, ↓reduceIte, Sail.Int.shiftr]
  rw [iterate_div2]
  apply BitVec.eq_of_toNat_eq
  simp only [bits_of_int_eq, BitVec.toNat_ofInt, shldRes16, BitVec.extractLsb'_toNat,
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
theorem shrd_res16 (a b : BitVec 16) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt (b ++ a))
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 17))) 16 = shrdRes16 a b c.toNat := by
  rw [negc_toInt17, ash_neg, shrdRes16]
  apply BitVec.eq_of_toNat_eq
  simp only [bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_ofInt, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp, Int.ofNat_eq_natCast,
    ← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast]

/-! ## `shld` -/

theorem shld16_spec_zero (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shld_spec 2 (x.setWidth 64) (y.setWidth 64) 0#6 f).run σ =
      .ok ((shldRes16 x y 0).setWidth 64, false, f, 0#32) σ := by
  simp only [shld_spec, shld_spec_16, trunc_setWidth16, srcdst16, shld_res16,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shld16_spec_one (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shld_spec 2 (x.setWidth 64) (y.setWidth 64) 1#6 f).run σ =
      .ok ((shldRes16 x y 1).setWidth 64, false,
        shxdFlags16 f x.msb (x.msb != (shldRes16 x y 1).msb) (shldRes16 x y 1), afMask) σ := by
  simp only [shld_spec, shld_spec_16, trunc_setWidth16, srcdst16, shld_res16,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_15_16, logbit_15_16, pf_spec16_run, zf_spec16_eq,
    sf_spec16_eq, bits_xor_ite]
  rfl

theorem shld16_spec_mid (x y : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc16 : c.toNat ≤ 16)
    (f : BitVec 32) (σ : XState) :
    (shld_spec 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shldRes16 x y c.toNat).setWidth 64, false,
        shiftFlags16 f (x.getLsbD (16 - c.toNat)) (shldRes16 x y c.toNat), afOfMask) σ := by
  have hgt : (BitVec.toNatInt c >b 16) = false := by simp [BitVec.toNatInt]; omega
  simp only [shld_spec, shld_spec_16, trunc_setWidth16, srcdst16, shld_res16, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ((c.toNat : Int) ≤ 16) := by omega
  simp only [h16, decide_true, ↓reduceIte, run_bind,
    bitslice16_run x (16 - (c.toNat : Int)) (by omega) (by omega),
    show (16 - (c.toNat : Int)).toNat = 16 - c.toNat by omega,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

theorem shld16_spec_big (x y : BitVec 16) (c : BitVec 6) (hc : 16 < c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shld_spec 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shldRes16 x y c.toNat).setWidth 64, true, f, bigMask16 f) σ := by
  have hgt : (BitVec.toNatInt c >b 16) = true := by simp [BitVec.toNatInt]; omega
  simp only [shld_spec, shld_spec_16, trunc_setWidth16, srcdst16, shld_res16, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ¬ ((c.toNat : Int) ≤ 16) := by omega
  simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  rfl

/-! ## `shrd` -/

theorem shrd16_spec_zero (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shrd_spec 2 (x.setWidth 64) (y.setWidth 64) 0#6 f).run σ =
      .ok ((shrdRes16 x y 0).setWidth 64, false, f, 0#32) σ := by
  simp only [shrd_spec, shrd_spec_16, trunc_setWidth16, srcdst16, shrd_res16,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shrd16_spec_one (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shrd_spec 2 (x.setWidth 64) (y.setWidth 64) 1#6 f).run σ =
      .ok ((shrdRes16 x y 1).setWidth 64, false,
        shxdFlags16 f (x.getLsbD 0) (x.msb != (shrdRes16 x y 1).msb) (shrdRes16 x y 1),
        afMask) σ := by
  simp only [shrd_spec, shrd_spec_16, trunc_setWidth16, srcdst16, shrd_res16,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, Rmw.extractLsb_00_16, logbit_15_16, pf_spec16_run,
    zf_spec16_eq, sf_spec16_eq, bits_xor_ite]
  rfl

theorem shrd16_spec_mid (x y : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc16 : c.toNat ≤ 16)
    (f : BitVec 32) (σ : XState) :
    (shrd_spec 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shrdRes16 x y c.toNat).setWidth 64, false,
        shiftFlags16 f (x.getLsbD (c.toNat - 1)) (shrdRes16 x y c.toNat), afOfMask) σ := by
  have hgt : (BitVec.toNatInt c >b 16) = false := by simp [BitVec.toNatInt]; omega
  simp only [shrd_spec, shrd_spec_16, trunc_setWidth16, srcdst16, shrd_res16, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ((c.toNat : Int) ≤ 16) := by omega
  simp only [h16, decide_true, ↓reduceIte, run_bind,
    bitslice16_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

theorem shrd16_spec_big (x y : BitVec 16) (c : BitVec 6) (hc : 16 < c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shrd_spec 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shrdRes16 x y c.toNat).setWidth 64, true, f, bigMask16 f) σ := by
  have hgt : (BitVec.toNatInt c >b 16) = true := by simp [BitVec.toNatInt]; omega
  simp only [shrd_spec, shrd_spec_16, trunc_setWidth16, srcdst16, shrd_res16, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ¬ ((c.toNat : Int) ≤ 16) := by omega
  simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  rfl

end KrakenRefinement.Model.T4
