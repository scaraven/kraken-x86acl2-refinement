import KrakenRefinement.Model.Forms.Shift2.Spec64

/-!
# Stage E3 (`S_shift2`): the 32-bit `sar`, `ror`, `rcl`, `rcr` specs, by count

The 32-bit twins of `Spec64.lean`, through `shiftSpecX k 4` on a zero-extended 32-bit value `x`
and a count `c` below 32 (the handler masks the count to 5 bits without REX.W). The results are
the zero-extended 32-bit values; `rcl`/`rcr` rotate the 33-bit value with CF at bit 32 (the
count is at most 31 < 33, so the rotation is exact).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Shift2

variable [SailChoice]

/-! ## `sar` -/

omit [SailChoice] in
theorem extract_ofInt32 (z : Int) :
    BitVec.extractLsb' 0 32 (BitVec.ofInt 33 z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- The model's `sar` result at 32 bits. -/
theorem sar_res32 (a : BitVec 32) (c : BitVec 6) (σ : XState) :
    (if (logbit_bits 31 a == 1#1) = true then
        (do let v ← binary_logext 32 (BitVec.toNatInt a)
            pure (loghead_int 32
              (ash_int v (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33)))))
      else pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt a)
        (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33))) 32)) : SailM Int).run σ =
      .ok (BitVec.toNatInt (a.sshiftRight c.toNat)) σ := by
  rw [negc_toInt33, ash_neg, sshiftRight_ofInt]
  split
  · rw [run_bind, logext32]
    simp only [ash_neg]
    generalize a.toInt / 2 ^ c.toNat = z
    change EStateM.Result.ok (Int.ofNat (BitVec.extractLsb' 0 32 (BitVec.ofInt 33 z)).toNat) σ = _
    rw [extract_ofInt32]
    rfl
  · rename_i h
    rw [logbit_31] at h
    have hm : a.msb = false := by
      cases hh : a.msb
      · rfl
      · rw [hh] at h; exact absurd rfl h
    rw [BitVec.toInt_eq_toNat_of_msb hm]
    simp only [run_pure, bits_of_int_eq, BitVec.toNatInt]
    rfl

omit [SailChoice] in
theorem bits_toNatInt32 (r : BitVec 32) : bits_of_int (BitVec.toNatInt r) 32 = r := by
  simp [bits_of_int_eq, BitVec.toNatInt]

theorem sar32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_32, trunc_setWidth32, run_bind, sar_res32]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_pure, bits_toNatInt32, show (0#6).toNat = 0 from rfl,
    BitVec.sshiftRight_zero]
  rfl

theorem sar32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 4 (x.setWidth 64) 1#6 f).run σ = .ok ((x.sshiftRight 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags32 f (x.getLsbD 0) (x.sshiftRight 1)) (bool_to_bits false),
      afMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_32, trunc_setWidth32, run_bind, sar_res32]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, bits_toNatInt32, show (1#6).toNat = 1 from rfl,
    extractLsb_00_32, pf_spec32_run, zf_spec32_eq, sf_spec32_eq]
  rfl

theorem sar32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 4 (x.setWidth 64) c f).run σ = .ok ((x.sshiftRight c.toNat).setWidth 64,
      shiftFlags32 f (x.getLsbD (c.toNat - 1)) (x.sshiftRight c.toNat), afOfMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_32, trunc_setWidth32, run_bind, sar_res32]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt32]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h32 : ¬ ((32 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte,
    bitslice32_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec32_run, Int.toNat_natCast, zf_spec32_toNat, sf_spec32_eq]
  rfl

/-! ## `ror` -/

omit [SailChoice] in
theorem extractLsb_30 (r : BitVec 32) :
    Sail.BitVec.extractLsb r 30 30 = bool_to_bits (r.getLsbD 30) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  obtain rfl : j = 0 := by omega
  cases h : r.getLsbD 30 <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

omit [SailChoice] in
theorem ror_bits32 (a : BitVec 32) (c : BitVec 6) (hc : c.toNat < 32) :
    rotate_right_bits a 32 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_eqN a c.toNat hc

theorem ror32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_32, trunc_setWidth32,
    ror_bits32 x 0#6 (by decide)]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN]
  rfl

theorem ror32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 4 (x.setWidth 64) 1#6 f).run σ = .ok ((x.rotateRight 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (x.rotateRight 1).msb))
        (bool_to_bits ((x.rotateRight 1).msb != (x.rotateRight 1).getLsbD 30)), 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_32, trunc_setWidth32,
    ror_bits32 x 1#6 (by decide)]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_30, logbit_31, bits_xor]
  rfl

theorem ror32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 4 (x.setWidth 64) c f).run σ = .ok ((x.rotateRight c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (x.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_32, trunc_setWidth32, ror_bits32 x c hc32]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_31]
  rfl

/-! ## `rcl`, `rcr` -/

omit [SailChoice] in
theorem rc_dst32 (a : BitVec 32) (f : BitVec 32) :
    changeSlice_bits (Sail.BitVec.zeroExtend a 33) 32 1 (_get_rflagsbits_cf f) =
      BitVec.ofBool (f.getLsbD 0) ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 32
  · have hm : (4294967295#33).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, h, hm, hi]
  · obtain rfl : i = 32 := by omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, extractLsb_eq_ofBool]

omit [SailChoice] in
theorem rcl_bits32 (x : BitVec 33) (c : BitVec 6) (hc : c.toNat < 32) :
    rotate_left_bits x 33 (BitVec.toNatInt c) = x.rotateLeft c.toNat :=
  rotate_left_bits_eqN x c.toNat (by omega)

omit [SailChoice] in
theorem rcr_bits32 (x : BitVec 33) (c : BitVec 6) (hc : c.toNat < 32) :
    rotate_right_bits x 33 (BitVec.toNatInt c) = x.rotateRight c.toNat :=
  rotate_right_bits_eqN x c.toNat (by omega)

omit [SailChoice] in
theorem logbit_32 (t : BitVec 33) : logbit_bits 32 t = bool_to_bits t.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN t 32 (by decide)

omit [SailChoice] in
theorem trunc33 (t : BitVec 33) : Sail.BitVec.truncate t 32 = t.setWidth 32 := rfl

omit [SailChoice] in
theorem append_setWidth32 (b : Bool) (a : BitVec 32) :
    (BitVec.ofBool b ++ a).setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

/-- `rcl`'s 33-bit rotation: CF above the 32-bit operand. -/
abbrev rclT32 (a : BitVec 32) (f : BitVec 32) (n : Nat) : BitVec 33 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateLeft n

/-- `rcr`'s 33-bit rotation. -/
abbrev rcrT32 (a : BitVec 32) (f : BitVec 32) (n : Nat) : BitVec 33 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateRight n

theorem rcl32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_32, trunc_setWidth32, rc_dst32,
    rcl_bits32 _ 0#6 (by decide), trunc33]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN,
    append_setWidth32]
  rfl

theorem rcl32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 4 (x.setWidth 64) 1#6 f).run σ = .ok ((rclT32 x f 1).setWidth 32 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rclT32 x f 1).msb))
        (bool_to_bits ((rclT32 x f 1).msb != ((rclT32 x f 1).setWidth 32).msb)), 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_32, trunc_setWidth32, rc_dst32,
    rcl_bits32 _ 1#6 (by decide), trunc33]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_32, logbit_31, bits_xor]
  rfl

theorem rcl32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 4 (x.setWidth 64) c f).run σ =
      .ok ((rclT32 x f c.toNat).setWidth 32 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT32 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_32, trunc_setWidth32, rc_dst32,
    rcl_bits32 _ c hc32, trunc33]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_32]
  rfl

theorem rcr32_spec_zero (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 4 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_32, trunc_setWidth32, rc_dst32,
    rcr_bits32 _ 0#6 (by decide), trunc33]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN,
    append_setWidth32]
  rfl

theorem rcr32_spec_one (x : BitVec 32) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 4 (x.setWidth 64) 1#6 f).run σ = .ok ((rcrT32 x f 1).setWidth 32 |>.setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rcrT32 x f 1).msb))
        (bool_to_bits (((rcrT32 x f 1).setWidth 32).msb !=
          ((rcrT32 x f 1).setWidth 32).getLsbD 30)), 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_32, trunc_setWidth32, rc_dst32,
    rcr_bits32 _ 1#6 (by decide), trunc33]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_32, logbit_31, extractLsb_30, bits_xor]
  rfl

theorem rcr32_spec_ge2 (x : BitVec 32) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc32 : c.toNat < 32)
    (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 4 (x.setWidth 64) c f).run σ =
      .ok ((rcrT32 x f c.toNat).setWidth 32 |>.setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT32 x f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_32, trunc_setWidth32, rc_dst32,
    rcr_bits32 _ c hc32, trunc33]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_32]
  rfl

end KrakenRefinement.Model.Shift2
