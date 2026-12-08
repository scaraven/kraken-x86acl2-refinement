import KrakenRefinement.Model.Forms.Shift2.Grp2

/-!
# Stage E3 (`S_shift2`): the 64-bit `sar`, `ror`, `rcl`, `rcr` specs, by count

For `sar_spec_64`, `ror_spec_64`, `rcl_spec_64` and `rcr_spec_64` (through `shiftSpecX k 8`) and a
count `c : BitVec 6`: the result, output flags and undefined mask for `c = 0` (nothing changes),
`c = 1` and `2 ≤ c`, each flag as `bool_to_bits` of a Boolean, as `ShiftSpec.lean` does for
rol/shl/shr.
* `sar`: the result is `a.sshiftRight c` (`sar_res64`: the model's two branches on the sign bit,
  through `binary_logext`, are both `BitVec.ofInt 64 (a.toInt / 2 ^ c)`).
* `ror`: `rotate_right_bits` is `rotateRight` for counts below the width (`rotate_right_bits_eqN`).
* `rcl`/`rcr`: the model rotates the 65-bit value with CF at bit 64 (`rc_dst64`: it is
  `BitVec.ofBool cf ++ a`, Kraken's operand); the count is below 65, so the rotation is exact
  (I-6 does not arise at this width). CF is bit 64 of the rotated value.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Shift2

variable [SailChoice]

/-! ## Helpers -/

theorem logext64 (a : BitVec 64) (σ : XState) :
    (binary_logext 64 (BitVec.toNatInt a)).run σ = .ok a.toInt σ := by
  have hx := a.isLt
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (64 : Int)) = true from rfl,
    show ((64 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt]
  generalize hb : BitVec.extractLsb' 63 1 (BitVec.setWidth 65 a) = b
  have hbn : b.toNat = a.toNat / 2 ^ 63 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

theorem logext32 (a : BitVec 32) (σ : XState) :
    (binary_logext 32 (BitVec.toNatInt a)).run σ = .ok a.toInt σ := by
  have hx := a.isLt
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (32 : Int)) = true from rfl,
    show ((32 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt]
  generalize hb : BitVec.extractLsb' 31 1 (BitVec.setWidth 33 a) = b
  have hbn : b.toNat = a.toNat / 2 ^ 31 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

omit [SailChoice] in
theorem negc_toInt65 (c : BitVec 6) :
    BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65) = -(c.toNat : Int) := by
  have hc64 : c.toNat < 64 := c.isLt
  simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> omega

omit [SailChoice] in
theorem negc_toInt33 (c : BitVec 6) :
    BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 33) = -(c.toNat : Int) := by
  have hc64 : c.toNat < 64 := c.isLt
  simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> omega

omit [SailChoice] in
theorem ash_neg (x : Int) (c : Nat) : ash_int x (-(c : Int)) = x / 2 ^ c := by
  by_cases h0 : c = 0
  · simp [ash_int, h0]
  · have h1 : (-(c : Int) == 0) = false := by simp; omega
    have h2 : (-(c : Int) >b 0) = false := by simp
    simp only [ash_int, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, Sail.Int.shiftr]
    rw [iterate_div2]

omit [SailChoice] in
theorem sshiftRight_ofInt {w : Nat} (a : BitVec w) (c : Nat) :
    a.sshiftRight c = BitVec.ofInt w (a.toInt / 2 ^ c) := by
  rw [← BitVec.ofInt_toInt (x := a.sshiftRight c), BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow]
  simp

omit [SailChoice] in
theorem extract_ofInt64 (z : Int) :
    BitVec.extractLsb' 0 64 (BitVec.ofInt 65 z) = BitVec.ofInt 64 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- The model's `sar` result at 64 bits. -/
theorem sar_res64 (a : BitVec 64) (c : BitVec 6) (σ : XState) :
    (if (logbit_bits 63 a == 1#1) = true then
        (do let v ← binary_logext 64 (BitVec.toNatInt a)
            pure (loghead_int 64
              (ash_int v (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65)))))
      else pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt a)
        (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65))) 64)) : SailM Int).run σ =
      .ok (BitVec.toNatInt (a.sshiftRight c.toNat)) σ := by
  rw [negc_toInt65, ash_neg, sshiftRight_ofInt]
  split
  · rw [run_bind, logext64]
    simp only [run_pure, loghead_int, Sail.get_slice_int, BitVec.toNatInt]
    simp only [ash_neg, show ((64 : Int) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    generalize a.toInt / 2 ^ c.toNat = z
    change EStateM.Result.ok (Int.ofNat (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 z)).toNat) σ = _
    rw [extract_ofInt64]
  · rename_i h
    rw [logbit_63] at h
    have hm : a.msb = false := by
      cases hh : a.msb
      · rfl
      · rw [hh] at h; exact absurd rfl h
    rw [BitVec.toInt_eq_toNat_of_msb hm]
    simp only [run_pure, bits_of_int_eq, BitVec.toNatInt]
    rfl

theorem shiftSpecX_sar (sz a c f) : shiftSpecX 7 sz a c f = sar_spec sz a c f := rfl
theorem shiftSpecX_ror (sz a c f) : shiftSpecX 1 sz a c f = ror_spec sz a c f := rfl
theorem shiftSpecX_rcl (sz a c f) : shiftSpecX 2 sz a c f = rcl_spec sz a c f := rfl
theorem shiftSpecX_rcr (sz a c f) : shiftSpecX 3 sz a c f = rcr_spec sz a c f := rfl

omit [SailChoice] in
theorem bits_toNatInt (r : BitVec 64) : bits_of_int (BitVec.toNatInt r) 64 = r := by
  simp [bits_of_int_eq, BitVec.toNatInt]

theorem sar64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_64, run_bind, sar_res64]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_pure, bits_toNatInt, show (0#6).toNat = 0 from rfl,
    BitVec.sshiftRight_zero]
  rfl

theorem sar64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 7 8 a 1#6 f).run σ = .ok (a.sshiftRight 1,
      _update_rflagsbits_of (shiftFlags f (a.getLsbD 0) (a.sshiftRight 1)) (bool_to_bits false),
      afMask) σ := by
  simp only [shiftSpecX_sar, sar_spec, sar_spec_64, run_bind, sar_res64]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, bits_toNatInt, show (1#6).toNat = 1 from rfl, extractLsb_00,
    pf_spec64_run, zf_spec_toNat, sf_spec64_eq]
  rfl

theorem sar64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 7 8 a c f).run σ = .ok (a.sshiftRight c.toNat,
      shiftFlags f (a.getLsbD (c.toNat - 1)) (a.sshiftRight c.toNat), afOfMask) σ := by
  have hc64 : c.toNat < 64 := c.isLt
  simp only [shiftSpecX_sar, sar_spec, sar_spec_64, run_bind, sar_res64]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, bits_toNatInt]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h64 : ¬ ((64 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte,
    bitslice_run a ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec64_run, Int.toNat_natCast, zf_spec_toNat', sf_spec64_eq]
  rfl

omit [SailChoice] in
theorem rotate_left_bits_eqN {w : Nat} (a : BitVec w) (c : Nat) (hc : c < w) :
    rotate_left_bits a (w : Int) (c : Int) = a.rotateLeft c := by
  simp only [rotate_left_bits]
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hc]
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show -((w : Int) - (c : Int)) = Int.negSucc (w - c - 1) by
    rw [Int.negSucc_eq]; omega]
  simp only [show w - c - 1 + 1 = w - c by omega]

omit [SailChoice] in
theorem rotate_right_bits_eqN {w : Nat} (a : BitVec w) (c : Nat) (hc : c < w) :
    rotate_right_bits a (w : Int) (c : Int) = a.rotateRight c := by
  simp only [rotate_right_bits]
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hc]
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show ((w : Int) - (c : Int)) = Int.ofNat (w - c) by rw [Int.ofNat_eq_natCast]; omega]
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp [BitVec.or_comm]
  · rw [show -((c : Int)) = Int.negSucc (c - 1) by rw [Int.negSucc_eq]; omega]
    simp only [show c - 1 + 1 = c by omega]
    rw [BitVec.or_comm]

omit [SailChoice] in
theorem extractLsb_62 (r : BitVec 64) :
    Sail.BitVec.extractLsb r 62 62 = bool_to_bits (r.getLsbD 62) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  obtain rfl : j = 0 := by omega
  cases h : r.getLsbD 62 <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

omit [SailChoice] in
theorem logbit_bitN {w : Nat} (r : BitVec w) (i : Nat) (hi : i < w) :
    logbit_bits i r = bool_to_bits (r.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  obtain rfl : j = 0 := by omega
  simp [logbit_bits, Sail.BitVec.length, BitVec.access, BitVec.join1, hi]
  have e : r[i]! = r[i] := by simp [hi]
  rw [e]; cases r[i] <;> rfl

omit [SailChoice] in
theorem ror_bits64 (a : BitVec 64) (c : BitVec 6) :
    rotate_right_bits a 64 (BitVec.toNatInt c) = a.rotateRight c.toNat :=
  rotate_right_bits_eqN a c.toNat c.isLt

omit [SailChoice] in
theorem rotateRight_zeroN {w : Nat} (a : BitVec w) : a.rotateRight 0 = a := by
  have : a <<< w = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp [BitVec.rotateRight_def, this]

theorem ror64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_64, ror_bits64]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN]
  rfl

theorem ror64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 1 8 a 1#6 f).run σ = .ok (a.rotateRight 1,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (a.rotateRight 1).msb))
        (bool_to_bits ((a.rotateRight 1).msb != (a.rotateRight 1).getLsbD 62)), 0#32) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_64, ror_bits64]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_62, logbit_63, bits_xor]
  rfl

theorem ror64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 1 8 a c f).run σ = .ok (a.rotateRight c.toNat,
      _update_rflagsbits_cf f (bool_to_bits (a.rotateRight c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_ror, ror_spec, ror_spec_64, ror_bits64]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_63]
  rfl

omit [SailChoice] in
theorem rc_dst64 (a : BitVec 64) (f : BitVec 32) :
    changeSlice_bits (Sail.BitVec.zeroExtend a 65) 64 1 (_get_rflagsbits_cf f) =
      BitVec.ofBool (f.getLsbD 0) ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · have hm : (18446744073709551615#65).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, h, hm, hi]
  · obtain rfl : i = 64 := by omega
    simp [changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.zeroExtend, _get_rflagsbits_cf, extractLsb_eq_ofBool]

omit [SailChoice] in
theorem rotateLeft_zeroN {w : Nat} (a : BitVec w) : a.rotateLeft 0 = a := by
  have : a >>> w = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp [BitVec.rotateLeft_def, this]

omit [SailChoice] in
theorem rcl_bits64 (x : BitVec 65) (c : BitVec 6) :
    rotate_left_bits x 65 (BitVec.toNatInt c) = x.rotateLeft c.toNat :=
  rotate_left_bits_eqN x c.toNat (by have := c.isLt; omega)

omit [SailChoice] in
theorem rcr_bits64 (x : BitVec 65) (c : BitVec 6) :
    rotate_right_bits x 65 (BitVec.toNatInt c) = x.rotateRight c.toNat :=
  rotate_right_bits_eqN x c.toNat (by have := c.isLt; omega)

omit [SailChoice] in
theorem logbit_64 (t : BitVec 65) : logbit_bits 64 t = bool_to_bits t.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; exact logbit_bitN t 64 (by decide)

omit [SailChoice] in
theorem trunc65 (t : BitVec 65) : Sail.BitVec.truncate t 64 = t.setWidth 64 := rfl

omit [SailChoice] in
theorem append_setWidth64 (b : Bool) (a : BitVec 64) : (BitVec.ofBool b ++ a).setWidth 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

/-- `rcl`'s 65-bit rotation: CF above the 64-bit operand. -/
abbrev rclT64 (a : BitVec 64) (f : BitVec 32) (n : Nat) : BitVec 65 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateLeft n

/-- `rcr`'s 65-bit rotation. -/
abbrev rcrT64 (a : BitVec 64) (f : BitVec 32) (n : Nat) : BitVec 65 :=
  (BitVec.ofBool (f.getLsbD 0) ++ a).rotateRight n

theorem rcl64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_64, rc_dst64, rcl_bits64, trunc65]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateLeft_zeroN,
    append_setWidth64]
  rfl

theorem rcl64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 2 8 a 1#6 f).run σ = .ok ((rclT64 a f 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rclT64 a f 1).msb))
        (bool_to_bits ((rclT64 a f 1).msb != ((rclT64 a f 1).setWidth 64).msb)), 0#32) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_64, rc_dst64, rcl_bits64, trunc65]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_64, logbit_63, bits_xor]
  rfl

theorem rcl64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 2 8 a c f).run σ = .ok ((rclT64 a f c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rclT64 a f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcl, rcl_spec, rcl_spec_64, rc_dst64, rcl_bits64, trunc65]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_64]
  rfl

theorem rcr64_spec_zero (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 8 a 0#6 f).run σ = .ok (a, f, 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_64, rc_dst64, rcr_bits64, trunc65]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, show (0#6).toNat = 0 from rfl, rotateRight_zeroN,
    append_setWidth64]
  rfl

theorem rcr64_spec_one (a : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shiftSpecX 3 8 a 1#6 f).run σ = .ok ((rcrT64 a f 1).setWidth 64,
      _update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits (rcrT64 a f 1).msb))
        (bool_to_bits (((rcrT64 a f 1).setWidth 64).msb !=
          ((rcrT64 a f 1).setWidth 64).getLsbD 62)), 0#32) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_64, rc_dst64, rcr_bits64, trunc65]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show (1#6).toNat = 1 from rfl,
    show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, logbit_64, logbit_63, extractLsb_62, bits_xor]
  rfl

theorem rcr64_spec_ge2 (a : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpecX 3 8 a c f).run σ = .ok ((rcrT64 a f c.toNat).setWidth 64,
      _update_rflagsbits_cf f (bool_to_bits (rcrT64 a f c.toNat).msb), ofMask) σ := by
  simp only [shiftSpecX_rcr, rcr_spec, rcr_spec_64, rc_dst64, rcr_bits64, trunc65]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, logbit_64]
  rfl

end KrakenRefinement.Model.Shift2
