import KrakenRefinement.Model.Forms.AluImm.Shift8
import KrakenRefinement.Model.Forms.Narrow.Spec
import KrakenRefinement.Model.Forms.Rot816.Spec

/-!
# Stage S4: the 8-bit `sar` and the 16-bit `shl`, `shr`, `sar` specs, by count

For `sar_spec_8`, `sal_shl_spec_16`, `shr_spec_16`, `sar_spec_16` (through `shiftSpecX k 1` and
`shiftSpecX k 2` on a zero-extended value `x`) and a count `c : BitVec 6`: the result, output
flags and undefined mask for `c = 0`, `c = 1`, `2 ≤ c < w` and `w ≤ c` (`w` = 8 or 16; the
handler masks the count to 5 bits, so counts from `w` to 31 occur). These complete, with
stage C2's `shl8_spec_*`/`shr8_spec_*` (`AluImm/Shift8.lean`), the narrow shift specs. For counts
of at least the width the model leaves CF, AF and OF undefined for `shl`/`shr` (`cfAfOfMask`)
and sets CF to the sign bit for `sar` (AF and OF undefined).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.Rmw

variable [SailChoice]

/-! ## Helpers -/

omit [SailChoice] in
theorem negc_toInt9 (c : BitVec 6) :
    BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 9) = -(c.toNat : Int) := by
  have hc64 : c.toNat < 64 := c.isLt
  simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> omega

omit [SailChoice] in
theorem negc_toInt17 (c : BitVec 6) :
    BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 17) = -(c.toNat : Int) := by
  have hc64 : c.toNat < 64 := c.isLt
  simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> omega

theorem logext8w (a : BitVec 8) (σ : XState) :
    (binary_logext 8 (BitVec.toNatInt a)).run σ = .ok a.toInt σ := by
  have hx := a.isLt
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (8 : Int)) = true from rfl,
    show ((8 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt]
  generalize hb : BitVec.extractLsb' 7 1 (BitVec.setWidth 9 a) = b
  have hbn : b.toNat = a.toNat / 2 ^ 7 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

theorem logext16w (a : BitVec 16) (σ : XState) :
    (binary_logext 16 (BitVec.toNatInt a)).run σ = .ok a.toInt σ := by
  have hx := a.isLt
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (16 : Int)) = true from rfl,
    show ((16 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt]
  generalize hb : BitVec.extractLsb' 15 1 (BitVec.setWidth 17 a) = b
  have hbn : b.toNat = a.toNat / 2 ^ 15 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

omit [SailChoice] in
theorem extract_ofInt8 (z : Int) :
    BitVec.extractLsb' 0 8 (BitVec.ofInt 9 z) = BitVec.ofInt 8 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

omit [SailChoice] in
theorem extract_ofInt16 (z : Int) :
    BitVec.extractLsb' 0 16 (BitVec.ofInt 17 z) = BitVec.ofInt 16 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- The model's `sar` result at 8 bits. -/
theorem sar_res8 (a : BitVec 8) (c : BitVec 6) (σ : XState) :
    (if (logbit_bits 7 a == 1#1) = true then
        (do let v ← binary_logext 8 (BitVec.toNatInt a)
            pure (loghead_int 8
              (ash_int v (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 9)))))
      else pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt a)
        (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 9))) 8)) : SailM Int).run σ =
      .ok (BitVec.toNatInt (a.sshiftRight c.toNat)) σ := by
  rw [negc_toInt9, ash_neg, sshiftRight_ofInt]
  split
  · rw [run_bind, logext8w]
    simp only [ash_neg]
    generalize a.toInt / 2 ^ c.toNat = z
    change EStateM.Result.ok (Int.ofNat (BitVec.extractLsb' 0 8 (BitVec.ofInt 9 z)).toNat) σ = _
    rw [extract_ofInt8]
    rfl
  · rename_i h
    rw [logbit_7] at h
    have hm : a.msb = false := by
      cases hh : a.msb
      · rfl
      · rw [hh] at h; exact absurd rfl h
    rw [BitVec.toInt_eq_toNat_of_msb hm]
    simp only [run_pure, bits_of_int_eq, BitVec.toNatInt]
    rfl

/-- The model's `sar` result at 16 bits. -/
theorem sar_res16 (a : BitVec 16) (c : BitVec 6) (σ : XState) :
    (if (logbit_bits 15 a == 1#1) = true then
        (do let v ← binary_logext 16 (BitVec.toNatInt a)
            pure (loghead_int 16
              (ash_int v (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 17)))))
      else pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt a)
        (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 17))) 16)) : SailM Int).run σ =
      .ok (BitVec.toNatInt (a.sshiftRight c.toNat)) σ := by
  rw [negc_toInt17, ash_neg, sshiftRight_ofInt]
  split
  · rw [run_bind, logext16w]
    simp only [ash_neg]
    generalize a.toInt / 2 ^ c.toNat = z
    change EStateM.Result.ok (Int.ofNat (BitVec.extractLsb' 0 16 (BitVec.ofInt 17 z)).toNat) σ = _
    rw [extract_ofInt16]
    rfl
  · rename_i h
    rw [logbit_15_16] at h
    have hm : a.msb = false := by
      cases hh : a.msb
      · rfl
      · rw [hh] at h; exact absurd rfl h
    rw [BitVec.toInt_eq_toNat_of_msb hm]
    simp only [run_pure, bits_of_int_eq, BitVec.toNatInt]
    rfl

omit [SailChoice] in
theorem bits_toNatInt8 (r : BitVec 8) : bits_of_int (BitVec.toNatInt r) 8 = r := by
  simp [bits_of_int_eq, BitVec.toNatInt]

omit [SailChoice] in
theorem bits_toNatInt16 (r : BitVec 16) : bits_of_int (BitVec.toNatInt r) 16 = r := by
  simp [bits_of_int_eq, BitVec.toNatInt]

/-! ## `sar` at 8 bits -/

theorem sar8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_8, AluImm.trunc_setWidth8, run_bind, sar_res8]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_pure, bits_toNatInt8, show (0#6).toNat = 0 from rfl,
    BitVec.sshiftRight_zero]
  rfl

theorem sar8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 1 (x.setWidth 64) 1#6 f).run σ = .ok ((x.sshiftRight 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags8 f (x.getLsbD 0) (x.sshiftRight 1)) (bool_to_bits false),
      afMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_8, AluImm.trunc_setWidth8, run_bind, sar_res8]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, bits_toNatInt8, show (1#6).toNat = 1 from rfl,
    extractLsb_00_8, pf_spec8_run, zf_spec8_eq, sf_spec8_eq]
  rfl

theorem sar8_spec_mid (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc8 : c.toNat < 8)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 1 (x.setWidth 64) c f).run σ = .ok ((x.sshiftRight c.toNat).setWidth 64,
      shiftFlags8 f (x.getLsbD (c.toNat - 1)) (x.sshiftRight c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_8, AluImm.trunc_setWidth8, run_bind, sar_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt8]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ¬ ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte,
    bitslice8_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec8_run, Int.toNat_natCast, zf_spec8_toNat, sf_spec8_eq]
  rfl

theorem sar8_spec_big (x : BitVec 8) (c : BitVec 6) (hc : 8 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 7 1 (x.setWidth 64) c f).run σ = .ok ((x.sshiftRight c.toNat).setWidth 64,
      shiftFlags8 f x.msb (x.sshiftRight c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_8, AluImm.trunc_setWidth8, run_bind, sar_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt8]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_true, ↓reduceIte, extractLsb_77,
    pf_spec8_run, Int.toNat_natCast, zf_spec8_toNat, sf_spec8_eq, run_pure]
  rfl

/-! ## 16-bit helpers -/

/-- The flags `shl`/`shr`/`sar` write at 16 bits for a count of at least 1: CF and the result's
PF ZF SF. -/
def shiftFlags16 (f : BitVec 32) (cf : Bool) (r : BitVec 16) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

/-- The flags `shl`/`shr` write at 16 bits for a count of at least 16: the result's PF ZF SF. -/
def pzsFlags16 (f : BitVec 32) (r : BitVec 16) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf f
    (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0))) (bool_to_bits (r == 0)))
    (bool_to_bits r.msb)

omit [SailChoice] in
theorem shl_res16 (a : BitVec 16) (c : BitVec 6) :
    bits_of_int (ash_left_int (BitVec.toNatInt a) (BitVec.toNatInt c).toNat) 16 =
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
theorem shr_res16 (a : BitVec 16) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt a)
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 17))) 16 = a >>> c.toNat := by
  rw [negc_toInt17]
  simp only [ash_int, bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : c.toNat = 0
  · simp [h0]
  · have h1 : (-(c.toNat : Int) == 0) = false := by simp; omega
    have h2 : (-(c.toNat : Int) >b 0) = false := by simp
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, Sail.Int.shiftr]
    rw [AluImm.iterate_div2, show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp,
      ← Int.natCast_ediv, BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : a.toNat / 2 ^ c.toNat < 2 ^ 16 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]

theorem pf_spec16_run (r : BitVec 16) (σ : XState) :
    (pf_spec16 r).run σ = .ok (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) σ := by
  simp only [pf_spec16, logbitp_int, run_bind, run_pure]
  rw [← pf16_eq]
  rfl

omit [SailChoice] in
theorem zf_spec16_toNat (r : BitVec 16) : zf_spec r.toNat = bool_to_bits (r == 0) := by
  have := zf_spec16_eq r
  simpa [BitVec.toNatInt] using this

omit [SailChoice] in
theorem extractLsb_1515 (r : BitVec 16) :
    Sail.BitVec.extractLsb r 15 15 = bool_to_bits r.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact extractLsb_bitN r 15 (by decide)

omit [SailChoice] in
theorem extractLsb_00_16 (r : BitVec 16) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) :=
  extractLsb_bitN r 0 (by decide)

theorem bitslice16_run (a : BitVec 16) (low : Int) (h0 : 0 ≤ low) (h : low + 1 ≤ 16)
    (σ : XState) :
    (bitslice a low 1).run σ = .ok (bool_to_bits (a.getLsbD low.toNat)) σ := by
  have h2 : low + 1 ≤ ((16 : Nat) : Int) := by omega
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

/-! ## `shl` at 16 bits -/

theorem shl16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 4 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_eq 4 (by omega), shiftSpec_shl, sal_shl_spec, sal_shl_spec_16,
    trunc_setWidth16', shl_res16, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.shiftLeft_zero]
  rfl

theorem shl16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 4 2 (x.setWidth 64) 1#6 f).run σ = .ok ((x <<< 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags16 f x.msb (x <<< 1))
        (bool_to_bits (x.msb != (x <<< 1).msb)), afMask) σ := by
  simp only [shiftSpecX_eq 4 (by omega), shiftSpec_shl, sal_shl_spec, sal_shl_spec_16,
    trunc_setWidth16', shl_res16, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_1515, logbit_15_16, bits_xor,
    pf_spec16_run, zf_spec16_eq, sf_spec16_eq]
  rfl

theorem shl16_spec_mid (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc16 : c.toNat < 16)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 4 2 (x.setWidth 64) c f).run σ = .ok ((x <<< c.toNat).setWidth 64,
      shiftFlags16 f (x.getLsbD (16 - c.toNat)) (x <<< c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_eq 4 (by omega), shiftSpec_shl, sal_shl_spec, sal_shl_spec_16,
    trunc_setWidth16', shl_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ¬ ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice16_run x (16 - (c.toNat : Int)) (by omega) (by omega),
    show (16 - (c.toNat : Int)).toNat = 16 - c.toNat by omega,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

theorem shl16_spec_big (x : BitVec 16) (c : BitVec 6) (hc : 16 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 4 2 (x.setWidth 64) c f).run σ = .ok ((x <<< c.toNat).setWidth 64,
      pzsFlags16 f (x <<< c.toNat), cfAfOfMask) σ := by
  simp only [shiftSpecX_eq 4 (by omega), shiftSpec_shl, sal_shl_spec, sal_shl_spec_16,
    trunc_setWidth16', shl_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_true, ↓reduceIte, run_bind, pf_spec16_run, Int.toNat_natCast,
    zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

/-! ## `shr` at 16 bits -/

theorem shr16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 5 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_eq 5 (by omega), shiftSpec_shr, shr_spec, shr_spec_16,
    trunc_setWidth16', shr_res16, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.ushiftRight_zero]
  rfl

theorem shr16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 5 2 (x.setWidth 64) 1#6 f).run σ = .ok ((x >>> 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags16 f (x.getLsbD 0) (x >>> 1)) (bool_to_bits x.msb),
      afMask) σ := by
  simp only [shiftSpecX_eq 5 (by omega), shiftSpec_shr, shr_spec, shr_spec_16,
    trunc_setWidth16', shr_res16, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00_16, extractLsb_1515, pf_spec16_run,
    zf_spec16_eq, sf_spec16_eq]
  rfl

theorem shr16_spec_mid (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc16 : c.toNat < 16)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 5 2 (x.setWidth 64) c f).run σ = .ok ((x >>> c.toNat).setWidth 64,
      shiftFlags16 f (x.getLsbD (c.toNat - 1)) (x >>> c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_eq 5 (by omega), shiftSpec_shr, shr_spec, shr_spec_16,
    trunc_setWidth16', shr_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ¬ ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice16_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

theorem shr16_spec_big (x : BitVec 16) (c : BitVec 6) (hc : 16 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 5 2 (x.setWidth 64) c f).run σ = .ok ((x >>> c.toNat).setWidth 64,
      pzsFlags16 f (x >>> c.toNat), cfAfOfMask) σ := by
  simp only [shiftSpecX_eq 5 (by omega), shiftSpec_shr, shr_spec, shr_spec_16,
    trunc_setWidth16', shr_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_true, ↓reduceIte, run_bind, pf_spec16_run, Int.toNat_natCast,
    zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

/-! ## `sar` at 16 bits -/

theorem sar16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_16, trunc_setWidth16', run_bind, sar_res16]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_pure, bits_toNatInt16, show (0#6).toNat = 0 from rfl,
    BitVec.sshiftRight_zero]
  rfl

theorem sar16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 2 (x.setWidth 64) 1#6 f).run σ = .ok ((x.sshiftRight 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags16 f (x.getLsbD 0) (x.sshiftRight 1)) (bool_to_bits false),
      afMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_16, trunc_setWidth16', run_bind, sar_res16]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, bits_toNatInt16, show (1#6).toNat = 1 from rfl,
    extractLsb_00_16, pf_spec16_run, zf_spec16_eq, sf_spec16_eq]
  rfl

theorem sar16_spec_mid (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc16 : c.toNat < 16)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 2 (x.setWidth 64) c f).run σ = .ok ((x.sshiftRight c.toNat).setWidth 64,
      shiftFlags16 f (x.getLsbD (c.toNat - 1)) (x.sshiftRight c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_16, trunc_setWidth16', run_bind, sar_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt16]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ¬ ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte,
    bitslice16_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq]
  rfl

theorem sar16_spec_big (x : BitVec 16) (c : BitVec 6) (hc : 16 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 7 2 (x.setWidth 64) c f).run σ = .ok ((x.sshiftRight c.toNat).setWidth 64,
      shiftFlags16 f x.msb (x.sshiftRight c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_16, trunc_setWidth16', run_bind, sar_res16]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt16]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h16 : ((16 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h16, decide_true, ↓reduceIte, extractLsb_1515,
    pf_spec16_run, Int.toNat_natCast, zf_spec16_toNat, sf_spec16_eq, run_pure]
  rfl

end KrakenRefinement.Model.Rmw
