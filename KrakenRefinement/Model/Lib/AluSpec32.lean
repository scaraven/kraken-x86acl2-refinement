import KrakenRefinement.Model.Lib.AluSpec

/-!
# Model library: results and flags of the 32-bit logical operations

`gpr_arith_logic_spec 4 n` truncates both operands to 32 bits, computes in `BitVec 32` and
zero-extends the result. For xor/and/or (`n` = 5, 3, 1) the flags are `logicFlags32 r f`
(CF = OF = 0; PF, ZF, SF of the 32-bit result; AF undefined, `afMask`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- The rflags word after a 32-bit logical operation with result `r` from flags `f`. -/
def logicFlags32 (r : BitVec 32) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_pf (_update_rflagsbits_cf f 0#1)
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb)) 0#1

theorem sf_spec32_eq (r : BitVec 32) : sf_spec32 r = bool_to_bits r.msb := by
  simp only [sf_spec32, Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb_toNat, BitVec.msb_eq_decide]
  cases h : decide (2 ^ 31 ≤ r.toNat) <;> simp at h <;> simp [bool_to_bits] <;> omega

theorem zf_spec32_eq (r : BitVec 32) : zf_spec r.toNatInt = bool_to_bits (r == 0) := by
  simp only [zf_spec, Sail.BitVec.toNatInt]
  cases hb : (r == 0#32)
  · have h : r ≠ 0 := fun h' => by simp [h'] at hb
    have : r.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    simp [this, bool_to_bits]
  · have h : r = 0 := LawfulBEq.eq_of_beq hb
    simp [h, bool_to_bits]

theorem pf32_eq (r : BitVec 32) :
    bool_to_bits (!bits_to_bool (get_slice_int 1 (logcount_int (loghead_bits 8 r).toNatInt) 0)) =
    bool_to_bits (bitCount (r.toNat % 256) % 2 == 0) := by
  have e : (if (8 ≤b Sail.BitVec.length r) = true then Sail.BitVec.truncate r 8
      else Sail.BitVec.zeroExtend r 8).toNat = r.toNat % 256 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.length]
  simp only [loghead_bits, sail_mask, Sail.BitVec.toNatInt, e, Int.ofNat_eq_natCast,
    logcount_int_ofNat, get_slice_int_one_zero]
  congr 1
  by_cases h : bitCount (r.toNat % 256) % 2 = 0
  · simp [h, bits_to_bool]
  · simp [show bitCount (r.toNat % 256) % 2 = 1 by omega, bits_to_bool]

variable [SailChoice]

theorem logic32_run (r : BitVec 32) (f : BitVec 32) (σ : XState) :
    (do
      let pf ← (( do (pf_spec32 r) ) : SailM (BitVec 1) )
      pure (r, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
        (_update_rflagsbits_pf (_update_rflagsbits_cf f (bits_of_int 0 1)) pf)
          (zf_spec (BitVec.toNatInt r))) (sf_spec32 r)) (bits_of_int 0 1), afMask) : SailM _).run σ =
      .ok (r, logicFlags32 r f, afMask) σ := by
  simp only [pf_spec32, logbitp_int, run_bind, run_pure]
  simp only [logicFlags32, sf_spec32_eq, zf_spec32_eq]
  rw [← pf32_eq]
  rfl

omit [SailChoice] in
theorem logic32_res (r : BitVec 32) : Sail.BitVec.extractLsb r 31 0 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero]
  have := r.isLt
  omega

/-- `xor` at operand size 4, on 64-bit register values. -/
theorem gpr_xor_spec_size4_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 5 a b f).run σ =
      .ok ((a.setWidth 32 ^^^ b.setWidth 32).setWidth 64,
        logicFlags32 (a.setWidth 32 ^^^ b.setWidth 32) f, afMask) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, gpr_xor_spec_4, run_bind]
  rw [show Sail.BitVec.extractLsb (logxor (Sail.BitVec.truncate a 32) (Sail.BitVec.truncate b 32))
      31 0 = a.setWidth 32 ^^^ b.setWidth 32 by
    rw [logic32_res]; rfl]
  have := logic32_run (a.setWidth 32 ^^^ b.setWidth 32) f σ
  simp only [run_bind] at this
  simp only [afMask] at this ⊢
  rw [this]
  rfl

omit [SailChoice] in
/-- What `write_user_rflags (logicFlags32 r f) afMask` stores, with AF := `c`. -/
theorem rflagsMergeAF_logicFlags32 (r : BitVec 32) (f : BitVec 32) (c : BitVec 1) :
    rflagsMergeAF f (logicFlags32 r f) c = updFlags f 0#1
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) c (bool_to_bits (r == 0))
      (bool_to_bits r.msb) 0#1 := by
  simp only [rflagsMergeAF, logicFlags32, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf,
    _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf,
    _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]

end KrakenRefinement.Model
