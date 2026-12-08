import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage E7 (`S_rot816`): the 8- and 16-bit `rol`, `ror`, `rcl`, `rcr` specs, by count

For `rol_spec_8/16`, `ror_spec_8/16`, `rcl_spec_8/16`, `rcr_spec_8/16` (through `shiftSpecX k 1`
and `shiftSpecX k 2` on a zero-extended value `x`) and a count `c : BitVec 6` of 0, 1, or from 2
up to the rotation width (8 or 16 for `rol`/`ror`, 9 or 17 for `rcl`/`rcr`, which rotate CF with
the operand): the result, output flags and undefined mask, as `Shift2/Spec32.lean` does at 32
bits.

The count bound is where issue I-6 is avoided: `rotate_left_bits`/`rotate_right_bits`
(`vendor/x86isa/Out/Prelude.lean:370-388`) are rotations only for `places ≤ width`
(`rotate_left_bits_eqLe`, `rotate_right_bits_eqLe`); above it they shift by a negative amount
and are not rotations (`Model/Forms/Rot816/Excluded.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2

namespace KrakenRefinement.Model.Rot816

variable [SailChoice]

theorem shiftSpecX_rol (sz a c f) : shiftSpecX 0 sz a c f = rol_spec sz a c f := rfl

omit [SailChoice] in
/-- The model's left rotation is `rotateLeft` for every count up to the width. -/
theorem rotate_left_bits_eqLe {w : Nat} (a : BitVec w) (c : Nat) (hc : c ≤ w) :
    rotate_left_bits a (w : Int) (c : Int) = a.rotateLeft c := by
  rcases Nat.lt_or_eq_of_le hc with h | rfl
  · exact rotate_left_bits_eqN a c h
  · simp only [rotate_left_bits, Int.sub_self]
    simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
    rw [BitVec.rotateLeft_def, Nat.mod_self]
    simp
    have : a >>> c = 0#c := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
    rw [this, BitVec.or_zero]

omit [SailChoice] in
/-- The model's right rotation is `rotateRight` for every count up to the width. -/
theorem rotate_right_bits_eqLe {w : Nat} (a : BitVec w) (c : Nat) (hc : c ≤ w) :
    rotate_right_bits a (w : Int) (c : Int) = a.rotateRight c := by
  rcases Nat.lt_or_eq_of_le hc with h | rfl
  · exact rotate_right_bits_eqN a c h
  · simp only [rotate_right_bits, Int.sub_self]
    simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
    rw [BitVec.rotateRight_def, Nat.mod_self]
    simp
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp
    · rw [show -((c : Int)) = Int.negSucc (c - 1) by rw [Int.negSucc_eq]; omega]
      simp only [show c - 1 + 1 = c by omega]
      have : a >>> c = 0#c := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
      rw [this, BitVec.or_zero]

omit [SailChoice] in
theorem extractLsb_bitN {w : Nat} (r : BitVec w) (i : Nat) (hi : i < w) :
    Sail.BitVec.extractLsb r i i = bool_to_bits (r.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  obtain rfl : j = 0 := by omega
  cases h : r.getLsbD i <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

/-! ## 8-bit helpers -/

omit [SailChoice] in
theorem trunc_setWidth8' (x : BitVec 8) : Sail.BitVec.truncate (x.setWidth 64) 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem logbit_7_8 (r : BitVec 8) : logbit_bits 7 r = bool_to_bits r.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN r 7 (by decide)

omit [SailChoice] in
theorem logbit_8_9 (t : BitVec 9) : logbit_bits 8 t = bool_to_bits t.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN t 8 (by decide)

omit [SailChoice] in
theorem extractLsb_0_8 (r : BitVec 8) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) := extractLsb_bitN r 0 (by decide)

omit [SailChoice] in
theorem extractLsb_6_8 (r : BitVec 8) :
    Sail.BitVec.extractLsb r 6 6 = bool_to_bits (r.getLsbD 6) := extractLsb_bitN r 6 (by decide)

omit [SailChoice] in
theorem rc_dst8 (a : BitVec 8) (f : BitVec 32) :
    changeSlice_bits (Sail.BitVec.zeroExtend a 9) 8 1 (_get_rflagsbits_cf f) =
      BitVec.ofBool (f.getLsbD 0) ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 8
  · have hm : (255#9).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, h, hm, hi]
  · obtain rfl : i = 8 := by omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, extractLsb_eq_ofBool]

omit [SailChoice] in
theorem trunc9 (t : BitVec 9) : Sail.BitVec.truncate t 8 = t.setWidth 8 := rfl

omit [SailChoice] in
theorem append_setWidth8 (b : Bool) (a : BitVec 8) :
    (BitVec.ofBool b ++ a).setWidth 8 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

omit [SailChoice] in
theorem rol_bits8 (a : BitVec 8) (c : BitVec 6) (hc : c.toNat ≤ 8) :
    rotate_left_bits a 8 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_eqLe a c.toNat hc

omit [SailChoice] in
theorem ror_bits8 (a : BitVec 8) (c : BitVec 6) (hc : c.toNat ≤ 8) :
    rotate_right_bits a 8 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_eqLe a c.toNat hc

omit [SailChoice] in
theorem rcl_bits8 (x : BitVec 9) (c : BitVec 6) (hc : c.toNat ≤ 9) :
    rotate_left_bits x 9 (BitVec.toNatInt c) = x.rotateLeft c.toNat :=
  rotate_left_bits_eqLe x c.toNat hc

omit [SailChoice] in
theorem rcr_bits8 (x : BitVec 9) (c : BitVec 6) (hc : c.toNat ≤ 9) :
    rotate_right_bits x 9 (BitVec.toNatInt c) = x.rotateRight c.toNat :=
  rotate_right_bits_eqLe x c.toNat hc

/-- `rcl`'s 9-bit rotation: CF above the 8-bit operand. -/
abbrev rclT8 (a : BitVec 8) (f : BitVec 32) (n : Nat) : BitVec 9 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateLeft n

/-- `rcr`'s 9-bit rotation. -/
abbrev rcrT8 (a : BitVec 8) (f : BitVec 32) (n : Nat) : BitVec 9 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateRight n

/-! ## `rol`, `ror` at 8 bits -/

theorem rol8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_8, trunc_setWidth8', rol_bits8 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN]
  rfl

theorem rol8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 1 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateLeft 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft 1).getLsbD 0)))
        (bool_to_bits ((x.rotateLeft 1).getLsbD 0 != (x.rotateLeft 1).msb)), 0#32) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_8, trunc_setWidth8', rol_bits8 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true, ↓reduceIte, run_bind,
    b_xor_run, run_pure, extractLsb_0_8, logbit_7_8, bits_xor]
  rfl

theorem rol8_spec_ge2 (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 8)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 1 (x.setWidth 64) c f).run σ = .ok ((x.rotateLeft c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_8, trunc_setWidth8', rol_bits8 x c hcw]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_0_8]
  rfl

theorem ror8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_8, trunc_setWidth8', ror_bits8 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN]
  rfl

theorem ror8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 1 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateRight 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (x.rotateRight 1).msb))
        (bool_to_bits ((x.rotateRight 1).msb != (x.rotateRight 1).getLsbD 6)), 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_8, trunc_setWidth8', ror_bits8 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_6_8, logbit_7_8, bits_xor]
  rfl

theorem ror8_spec_ge2 (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 8)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 1 (x.setWidth 64) c f).run σ = .ok ((x.rotateRight c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (x.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_8, trunc_setWidth8', ror_bits8 x c hcw]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_7_8]
  rfl

/-! ## `rcl`, `rcr` at 8 bits -/

theorem rcl8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_8, trunc_setWidth8', rc_dst8,
    rcl_bits8 _ 0#6 (by decide), trunc9]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN,
    append_setWidth8]
  rfl

theorem rcl8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 1 (x.setWidth 64) 1#6 f).run σ = .ok ((rclT8 x f 1).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rclT8 x f 1).msb))
        (bool_to_bits ((rclT8 x f 1).msb != ((rclT8 x f 1).setWidth 8).msb)), 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_8, trunc_setWidth8', rc_dst8,
    rcl_bits8 _ 1#6 (by decide), trunc9]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_8_9, logbit_7_8, bits_xor]
  rfl

theorem rcl8_spec_ge2 (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 9)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 1 (x.setWidth 64) c f).run σ =
      .ok ((rclT8 x f c.toNat).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT8 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_8, trunc_setWidth8', rc_dst8,
    rcl_bits8 _ c hcw, trunc9]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_8_9]
  rfl

theorem rcr8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_8, trunc_setWidth8', rc_dst8,
    rcr_bits8 _ 0#6 (by decide), trunc9]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN,
    append_setWidth8]
  rfl

theorem rcr8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 1 (x.setWidth 64) 1#6 f).run σ = .ok ((rcrT8 x f 1).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rcrT8 x f 1).msb))
        (bool_to_bits (((rcrT8 x f 1).setWidth 8).msb !=
          ((rcrT8 x f 1).setWidth 8).getLsbD 6)), 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_8, trunc_setWidth8', rc_dst8,
    rcr_bits8 _ 1#6 (by decide), trunc9]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_8_9, logbit_7_8, extractLsb_6_8, bits_xor]
  rfl

theorem rcr8_spec_ge2 (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 9)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 1 (x.setWidth 64) c f).run σ =
      .ok ((rcrT8 x f c.toNat).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT8 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_8, trunc_setWidth8', rc_dst8,
    rcr_bits8 _ c hcw, trunc9]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_8_9]
  rfl


/-! ## 16-bit helpers -/

omit [SailChoice] in
theorem trunc_setWidth16' (x : BitVec 16) : Sail.BitVec.truncate (x.setWidth 64) 16 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem logbit_15_16 (r : BitVec 16) : logbit_bits 15 r = bool_to_bits r.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN r 15 (by decide)

omit [SailChoice] in
theorem logbit_16_17 (t : BitVec 17) : logbit_bits 16 t = bool_to_bits t.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN t 16 (by decide)

omit [SailChoice] in
theorem extractLsb_0_16 (r : BitVec 16) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) := extractLsb_bitN r 0 (by decide)

omit [SailChoice] in
theorem extractLsb_14_16 (r : BitVec 16) :
    Sail.BitVec.extractLsb r 14 14 = bool_to_bits (r.getLsbD 14) := extractLsb_bitN r 14 (by decide)

omit [SailChoice] in
theorem rc_dst16 (a : BitVec 16) (f : BitVec 32) :
    changeSlice_bits (Sail.BitVec.zeroExtend a 17) 16 1 (_get_rflagsbits_cf f) =
      BitVec.ofBool (f.getLsbD 0) ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 16
  · have hm : (65535#17).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat, show (65535 : Nat) = 2 ^ 16 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, h, hm, hi]
  · obtain rfl : i = 16 := by omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, extractLsb_eq_ofBool]

omit [SailChoice] in
theorem trunc17 (t : BitVec 17) : Sail.BitVec.truncate t 16 = t.setWidth 16 := rfl

omit [SailChoice] in
theorem append_setWidth16 (b : Bool) (a : BitVec 16) :
    (BitVec.ofBool b ++ a).setWidth 16 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

omit [SailChoice] in
theorem rol_bits16 (a : BitVec 16) (c : BitVec 6) (hc : c.toNat ≤ 16) :
    rotate_left_bits a 16 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_eqLe a c.toNat hc

omit [SailChoice] in
theorem ror_bits16 (a : BitVec 16) (c : BitVec 6) (hc : c.toNat ≤ 16) :
    rotate_right_bits a 16 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_eqLe a c.toNat hc

omit [SailChoice] in
theorem rcl_bits16 (x : BitVec 17) (c : BitVec 6) (hc : c.toNat ≤ 17) :
    rotate_left_bits x 17 (BitVec.toNatInt c) = x.rotateLeft c.toNat :=
  rotate_left_bits_eqLe x c.toNat hc

omit [SailChoice] in
theorem rcr_bits16 (x : BitVec 17) (c : BitVec 6) (hc : c.toNat ≤ 17) :
    rotate_right_bits x 17 (BitVec.toNatInt c) = x.rotateRight c.toNat :=
  rotate_right_bits_eqLe x c.toNat hc

/-- `rcl`'s 17-bit rotation: CF above the 16-bit operand. -/
abbrev rclT16 (a : BitVec 16) (f : BitVec 32) (n : Nat) : BitVec 17 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateLeft n

/-- `rcr`'s 17-bit rotation. -/
abbrev rcrT16 (a : BitVec 16) (f : BitVec 32) (n : Nat) : BitVec 17 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateRight n

/-! ## `rol`, `ror` at 16 bits -/

theorem rol16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_16, trunc_setWidth16', rol_bits16 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN]
  rfl

theorem rol16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 2 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateLeft 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft 1).getLsbD 0)))
        (bool_to_bits ((x.rotateLeft 1).getLsbD 0 != (x.rotateLeft 1).msb)), 0#32) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_16, trunc_setWidth16', rol_bits16 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true, ↓reduceIte, run_bind,
    b_xor_run, run_pure, extractLsb_0_16, logbit_15_16, bits_xor]
  rfl

theorem rol16_spec_ge2 (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 16)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 2 (x.setWidth 64) c f).run σ = .ok ((x.rotateLeft c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_16, trunc_setWidth16', rol_bits16 x c hcw]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_0_16]
  rfl

theorem ror16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_16, trunc_setWidth16', ror_bits16 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN]
  rfl

theorem ror16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 2 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateRight 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (x.rotateRight 1).msb))
        (bool_to_bits ((x.rotateRight 1).msb != (x.rotateRight 1).getLsbD 14)), 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_16, trunc_setWidth16', ror_bits16 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_14_16, logbit_15_16, bits_xor]
  rfl

theorem ror16_spec_ge2 (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 16)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 2 (x.setWidth 64) c f).run σ = .ok ((x.rotateRight c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (x.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_16, trunc_setWidth16', ror_bits16 x c hcw]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_15_16]
  rfl

/-! ## `rcl`, `rcr` at 16 bits -/

theorem rcl16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_16, trunc_setWidth16', rc_dst16,
    rcl_bits16 _ 0#6 (by decide), trunc17]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN,
    append_setWidth16]
  rfl

theorem rcl16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 2 (x.setWidth 64) 1#6 f).run σ = .ok ((rclT16 x f 1).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rclT16 x f 1).msb))
        (bool_to_bits ((rclT16 x f 1).msb != ((rclT16 x f 1).setWidth 16).msb)), 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_16, trunc_setWidth16', rc_dst16,
    rcl_bits16 _ 1#6 (by decide), trunc17]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_16_17, logbit_15_16, bits_xor]
  rfl

theorem rcl16_spec_ge2 (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 17)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 2 (x.setWidth 64) c f).run σ =
      .ok ((rclT16 x f c.toNat).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT16 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_16, trunc_setWidth16', rc_dst16,
    rcl_bits16 _ c hcw, trunc17]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_16_17]
  rfl

theorem rcr16_spec_zero (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 2 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_16, trunc_setWidth16', rc_dst16,
    rcr_bits16 _ 0#6 (by decide), trunc17]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN,
    append_setWidth16]
  rfl

theorem rcr16_spec_one (x : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 2 (x.setWidth 64) 1#6 f).run σ = .ok ((rcrT16 x f 1).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rcrT16 x f 1).msb))
        (bool_to_bits (((rcrT16 x f 1).setWidth 16).msb !=
          ((rcrT16 x f 1).setWidth 16).getLsbD 14)), 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_16, trunc_setWidth16', rc_dst16,
    rcr_bits16 _ 1#6 (by decide), trunc17]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_16_17, logbit_15_16, extractLsb_14_16,
      bits_xor]
  rfl

theorem rcr16_spec_ge2 (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hcw : c.toNat ≤ 17)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 2 (x.setWidth 64) c f).run σ =
      .ok ((rcrT16 x f c.toNat).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT16 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_16, trunc_setWidth16', rc_dst16,
    rcr_bits16 _ c hcw, trunc17]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_16_17]
  rfl

end KrakenRefinement.Model.Rot816
