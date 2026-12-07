import KrakenRefinement.Model.Lib.AluSpec32

/-!
# Stage C2 (B2 `AluImm`): the 8-bit logical spec runs (also used by B4)

`gpr_and_spec_1` and `gpr_xor_spec_1` compute in `BitVec 8`; their flags are `logicFlags8 r f`
(CF = OF = 0; PF, ZF, SF of the 8-bit result; AF undefined, `afMask`), the 8-bit twin of
`logicFlags`/`logicFlags32`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluImm

/-- The rflags word after an 8-bit logical operation with result `r` from flags `f`. -/
def logicFlags8 (r : BitVec 8) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_pf (_update_rflagsbits_cf f 0#1)
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb)) 0#1

theorem sf_spec8_eq (r : BitVec 8) : sf_spec8 r = bool_to_bits r.msb := by
  simp only [sf_spec8, Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb_toNat, BitVec.msb_eq_decide]
  cases h : decide (2 ^ 7 ≤ r.toNat) <;> simp at h <;> simp [bool_to_bits] <;> omega

theorem zf_spec8_eq (r : BitVec 8) : zf_spec r.toNatInt = bool_to_bits (r == 0) := by
  simp only [zf_spec, Sail.BitVec.toNatInt]
  cases hb : (r == 0#8)
  · have h : r ≠ 0 := fun h' => by simp [h'] at hb
    have : r.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    simp [this, bool_to_bits]
  · have h : r = 0 := LawfulBEq.eq_of_beq hb
    simp [h, bool_to_bits]

theorem pf8_eq (r : BitVec 8) :
    bool_to_bits (!bits_to_bool (get_slice_int 1 (logcount_int r.toNatInt) 0)) =
    bool_to_bits (bitCount (r.toNat % 256) % 2 == 0) := by
  have e : r.toNat % 256 = r.toNat := Nat.mod_eq_of_lt r.isLt
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, logcount_int_ofNat,
    get_slice_int_one_zero, e]
  congr 1
  by_cases h : bitCount r.toNat % 2 = 0
  · simp [h, bits_to_bool]
  · simp [show bitCount r.toNat % 2 = 1 by omega, bits_to_bool]

variable [SailChoice]

theorem logic8_run (r : BitVec 8) (f : BitVec 32) (σ : XState) :
    (do
      let pf ← (( do (pf_spec8 r) ) : SailM (BitVec 1) )
      pure (r, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
        (_update_rflagsbits_pf (_update_rflagsbits_cf f (bits_of_int 0 1)) pf)
          (zf_spec (BitVec.toNatInt r))) (sf_spec8 r)) (bits_of_int 0 1), afMask) : SailM _).run σ =
      .ok (r, logicFlags8 r f, afMask) σ := by
  simp only [pf_spec8, logbitp_int, run_bind, run_pure]
  simp only [logicFlags8, sf_spec8_eq, zf_spec8_eq]
  rw [← pf8_eq]
  rfl

omit [SailChoice] in
theorem logic8_res (r : BitVec 8) : Sail.BitVec.extractLsb r 7 0 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero]
  have := r.isLt
  omega

theorem gpr_and_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_and_spec_1 a b f).run σ = .ok (a &&& b, logicFlags8 (a &&& b) f, afMask) σ := by
  rw [← logic8_run]
  simp only [gpr_and_spec_1, logic8_res, afMask]

theorem gpr_xor_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_xor_spec_1 a b f).run σ = .ok (a ^^^ b, logicFlags8 (a ^^^ b) f, afMask) σ := by
  rw [← logic8_run]
  simp only [gpr_xor_spec_1, logic8_res, logxor, afMask]

end KrakenRefinement.Model.AluImm
