import KrakenRefinement.Model.Forms.Rot816.Spec

/-!
# Stage P4 (round 4): the 8- and 16-bit rotate specs at every count from 2

`Rot816/Spec.lean` (stage E7) states the result, output flags and undefined mask of
`rol_spec_8/16`, `ror_spec_8/16`, `rcl_spec_8/16`, `rcr_spec_8/16` for a count `c : BitVec 6`
from 2 up to the rotation width, the range in which the model rotated correctly before the I-6
translator fix (REGEN-2026-NOTES item 20). With the fix, `rotate_left_bits`/`rotate_right_bits`
reduce the count modulo the width (`Model/Lib/Rotate.lean`), so the same statements hold for
every count from 2: `*_spec_ge2_all` are `*_spec_ge2` without the upper bound. The rotation
`BitVec.rotateLeft`/`rotateRight` by `c.toNat` is already a rotation by `c.toNat % w`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2

namespace KrakenRefinement.Model.Rot816

variable [SailChoice]

omit [SailChoice] in
/-- `rol_bits8` at every count. -/
theorem rol_bits8_all (a : BitVec 8) (c : BitVec 6) :
    rotate_left_bits a 8 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `ror_bits8` at every count. -/
theorem ror_bits8_all (a : BitVec 8) (c : BitVec 6) :
    rotate_right_bits a 8 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `rcl_bits8` at every count. -/
theorem rcl_bits8_all (a : BitVec 9) (c : BitVec 6) :
    rotate_left_bits a 9 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `rcr_bits8` at every count. -/
theorem rcr_bits8_all (a : BitVec 9) (c : BitVec 6) :
    rotate_right_bits a 9 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `rol_bits16` at every count. -/
theorem rol_bits16_all (a : BitVec 16) (c : BitVec 6) :
    rotate_left_bits a 16 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `ror_bits16` at every count. -/
theorem ror_bits16_all (a : BitVec 16) (c : BitVec 6) :
    rotate_right_bits a 16 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `rcl_bits16` at every count. -/
theorem rcl_bits16_all (a : BitVec 17) (c : BitVec 6) :
    rotate_left_bits a 17 (BitVec.toNatInt c) = a.rotateLeft c.toNat :=
  rotate_left_bits_natCast a c.toNat (by decide)

omit [SailChoice] in
/-- `rcr_bits16` at every count. -/
theorem rcr_bits16_all (a : BitVec 17) (c : BitVec 6) :
    rotate_right_bits a 17 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_natCast a c.toNat (by decide)

/-- `rol8_spec_ge2` without the upper bound on the count. -/
theorem rol8_spec_ge2_all (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 1 (x.setWidth 64) c f).run σ = .ok ((x.rotateLeft c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_8, trunc_setWidth8', rol_bits8_all x c]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_0_8]
  rfl

/-- `ror8_spec_ge2` without the upper bound on the count. -/
theorem ror8_spec_ge2_all (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 1 (x.setWidth 64) c f).run σ = .ok ((x.rotateRight c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (x.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_8, trunc_setWidth8', ror_bits8_all x c]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_7_8]
  rfl

/-- `rcl8_spec_ge2` without the upper bound on the count. -/
theorem rcl8_spec_ge2_all (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 1 (x.setWidth 64) c f).run σ =
      .ok ((rclT8 x f c.toNat).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT8 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_8, trunc_setWidth8', rc_dst8,
    rcl_bits8_all _ c, trunc9]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_8_9]
  rfl

/-- `rcr8_spec_ge2` without the upper bound on the count. -/
theorem rcr8_spec_ge2_all (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 1 (x.setWidth 64) c f).run σ =
      .ok ((rcrT8 x f c.toNat).setWidth 8 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT8 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_8, trunc_setWidth8', rc_dst8,
    rcr_bits8_all _ c, trunc9]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_8_9]
  rfl

/-- `rol16_spec_ge2` without the upper bound on the count. -/
theorem rol16_spec_ge2_all (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 0 2 (x.setWidth 64) c f).run σ = .ok ((x.rotateLeft c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits ((x.rotateLeft c.toNat).getLsbD 0)), ofMask) σ := by
  simp only [shiftSpecX_rol, rol_spec, rol_spec_16, trunc_setWidth16', rol_bits16_all x c]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, extractLsb_0_16]
  rfl

/-- `ror16_spec_ge2` without the upper bound on the count. -/
theorem ror16_spec_ge2_all (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 2 (x.setWidth 64) c f).run σ = .ok ((x.rotateRight c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (x.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_16, trunc_setWidth16', ror_bits16_all x c]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_15_16]
  rfl

/-- `rcl16_spec_ge2` without the upper bound on the count. -/
theorem rcl16_spec_ge2_all (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 2 (x.setWidth 64) c f).run σ =
      .ok ((rclT16 x f c.toNat).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT16 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_16, trunc_setWidth16', rc_dst16,
    rcl_bits16_all _ c, trunc17]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_16_17]
  rfl

/-- `rcr16_spec_ge2` without the upper bound on the count. -/
theorem rcr16_spec_ge2_all (x : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 2 (x.setWidth 64) c f).run σ =
      .ok ((rcrT16 x f c.toNat).setWidth 16 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT16 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_16, trunc_setWidth16', rc_dst16,
    rcr_bits16_all _ c, trunc17]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_16_17]
  rfl

end KrakenRefinement.Model.Rot816
