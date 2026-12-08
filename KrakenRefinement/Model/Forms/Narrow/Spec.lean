import KrakenRefinement.Model.Forms.Narrow.Regs
import KrakenRefinement.Model.Forms.NarrowMem.Alu8
import KrakenRefinement.Model.Forms.AluImm.Inc8
import KrakenRefinement.Model.Forms.AluReg.Spec32

/-!
# Stage E8 (`Narrow`), model side: the ALU spec functions at operand sizes 1 and 2

`gpr_arith_logic_spec 1 n` and `gpr_arith_logic_spec 2 n` truncate both 64-bit operands to 8 or
16 bits, compute in `BitVec 8`/`BitVec 16` and zero-extend the result. The flags are stated in
the `updFlags` shape (`Model/Lib/AluSpec.lean`), each condition in the shape of Kraken's
`Operation.interp`:
* 8 bits: `add` (`addFlags8`, `Model/Forms/AluImm/Inc8.lean`), `sub`/`cmp` (`subFlags8`,
  `Model/Forms/NarrowMem/Alu8.lean`), `and`/`xor` (`logicFlags8`), and here `or`
  (`gpr_or_spec_1_run`);
* 16 bits, here: `addFlags16`, `subFlags16`, `logicFlags16` and the five spec runs
  `gpr_{add,sub,and,or,xor}_spec_2_run`.
`spec1_run`/`spec2_run` give `gpr_arith_logic_spec` for each operation number of the batch
(`add or and sub xor test cmp` = 0 1 3 4 5 7 8) on zero-extended operands.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Narrow

/-! ## 16-bit flags -/

/-- The rflags word after the 16-bit `a + b` from flags `f`. -/
def addFlags16 (a b : BitVec 16) (f : BitVec 32) : BitVec 32 :=
  updFlags f (bool_to_bits ((a + b).toNat != a.toNat + b.toNat))
    (bool_to_bits (bitCount ((a + b).toNat % 256) % 2 == 0))
    (bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16))
    (bool_to_bits (a + b == 0)) (bool_to_bits (a + b).msb)
    (bool_to_bits ((a + b).toInt != a.toInt + b.toInt))

/-- The rflags word after the 16-bit `a - b` from flags `f`. -/
def subFlags16 (a b : BitVec 16) (f : BitVec 32) : BitVec 32 :=
  updFlags f (bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat))
    (bool_to_bits (bitCount ((a - b).toNat % 256) % 2 == 0))
    (bool_to_bits ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
      ((b.toNat % 16 : Nat) : Int)))
    (bool_to_bits (a - b == 0)) (bool_to_bits (a - b).msb)
    (bool_to_bits ((a - b).toInt != a.toInt - b.toInt))

/-- The rflags word after a 16-bit logical operation with result `r` from flags `f`. -/
def logicFlags16 (r : BitVec 16) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_pf (_update_rflagsbits_cf f 0#1)
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb)) 0#1

private theorem pow_16 : ((2 : Int) ^i (16 : Int)) = 65536 := rfl
private theorem pow_15 : ((2 : Int) ^i ((16 : Int) -i 1)) = 32768 := rfl

section
variable (a b : BitVec 16)

theorem sf_spec16_eq (r : BitVec 16) : sf_spec16 r = bool_to_bits r.msb := by
  simp only [sf_spec16, Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb_toNat, BitVec.msb_eq_decide]
  cases h : decide (2 ^ 15 ≤ r.toNat) <;> simp at h <;> simp [bool_to_bits] <;> omega

theorem zf_spec16_eq (r : BitVec 16) : zf_spec r.toNatInt = bool_to_bits (r == 0) := by
  simp only [zf_spec, Sail.BitVec.toNatInt]
  cases hb : (r == 0#16)
  · have h : r ≠ 0 := fun h' => by simp [h'] at hb
    have : r.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    simp [this, bool_to_bits]
  · have h : r = 0 := LawfulBEq.eq_of_beq hb
    simp [h, bool_to_bits]

theorem pf16_eq (r : BitVec 16) :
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

theorem add16_res : Sail.BitVec.truncate (bits_of_int (a.toNatInt + b.toNatInt) 17) 16 = a + b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNatInt, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem add16_cf_eq : (!((0 ≤b (bits_of_int (a.toNatInt + b.toNatInt) 17).toNatInt) &&
    ((bits_of_int (a.toNatInt + b.toNatInt) 17).toNatInt <b 2 ^i 16))) =
    ((a + b).toNat != a.toNat + b.toNat) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_16]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 17 (Int.ofNat a.toNat + Int.ofNat b.toNat)).toNat = a.toNat + b.toNat := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, BitVec.toNat_add, Bool.eq_iff_iff]; simp; omega

theorem add16_of_eq :
    (!((-(2 ^i (16 -i 1)) ≤b (bits_of_int (a.toInt + b.toInt) 17).toInt) &&
      ((bits_of_int (a.toInt + b.toInt) 17).toInt <b 2 ^i (16 -i 1)))) =
    ((a + b).toInt != a.toInt + b.toInt) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_add, pow_15]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem add_af_spec16_eq :
    add_af_spec16 a b = bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16) := by
  simp only [add_af_spec16, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_add]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub16_res : Sail.BitVec.truncate (bits_of_int (a.toInt - b.toInt) 17) 16 = a - b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), BitVec.toInt_sub]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  split <;> split <;> omega

theorem sub16_cf_eq : bool_to_bits (a.toNatInt <b b.toNatInt) =
    bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat) := by
  congr 1
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub16_of_eq :
    bool_to_bits (!(((-(2 ^i (16 -i 1))) ≤b (bits_of_int (a.toInt - b.toInt) 17).toInt) &&
      ((bits_of_int (a.toInt - b.toInt) 17).toInt <b 2 ^i (16 -i 1)))) =
    bool_to_bits ((a - b).toInt != a.toInt - b.toInt) := by
  congr 1
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_sub, pow_15]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem sub_af_spec16_eq : sub_af_spec16 a b = bool_to_bits
    ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
      ((b.toNat % 16 : Nat) : Int)) := by
  simp only [sub_af_spec16, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toInt_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  simp only [Int.bmod]
  rw [Bool.eq_iff_iff]; simp; split <;> omega

theorem logic16_res (r : BitVec 16) : Sail.BitVec.extractLsb r 15 0 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero]
  have := r.isLt
  omega

end

variable [SailChoice]

theorem gpr_add_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_add_spec_2 a b f).run σ = .ok (a + b, addFlags16 a b f, 0#32) σ := by
  simp only [gpr_add_spec_2, cf_spec16, pf_spec16, of_spec16, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure]
  simp only [addFlags16, updFlags, add16_res, add_af_spec16_eq, sf_spec16_eq, zf_spec16_eq]
  rw [← pf16_eq, ← add16_of_eq, ← add16_cf_eq]
  rfl

theorem gpr_sub_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_sub_spec_2 a b f).run σ = .ok (a - b, subFlags16 a b f, 0#32) σ := by
  simp only [gpr_sub_spec_2, pf_spec16, of_spec16, signed_byte_p_int, logbitp_int, run_bind,
    run_pure]
  simp only [subFlags16, updFlags, sub16_res, sub16_cf_eq, sub_af_spec16_eq, sf_spec16_eq,
    zf_spec16_eq]
  rw [← pf16_eq, ← sub16_of_eq]
  rfl

theorem logic16_run (r : BitVec 16) (f : BitVec 32) (σ : XState) :
    (do
      let pf ← (( do (pf_spec16 r) ) : SailM (BitVec 1) )
      pure (r, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
        (_update_rflagsbits_pf (_update_rflagsbits_cf f (bits_of_int 0 1)) pf)
          (zf_spec (BitVec.toNatInt r))) (sf_spec16 r)) (bits_of_int 0 1), afMask) :
        SailM _).run σ =
      .ok (r, logicFlags16 r f, afMask) σ := by
  simp only [pf_spec16, logbitp_int, run_bind, run_pure]
  simp only [logicFlags16, sf_spec16_eq, zf_spec16_eq]
  rw [← pf16_eq]
  rfl

theorem gpr_and_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_and_spec_2 a b f).run σ = .ok (a &&& b, logicFlags16 (a &&& b) f, afMask) σ := by
  rw [← logic16_run]
  simp only [gpr_and_spec_2, logic16_res, afMask]

theorem gpr_or_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_or_spec_2 a b f).run σ = .ok (a ||| b, logicFlags16 (a ||| b) f, afMask) σ := by
  rw [← logic16_run]
  simp only [gpr_or_spec_2, logic16_res, afMask]

theorem gpr_xor_spec_2_run (a b : BitVec 16) (f : BitVec 32) (σ : XState) :
    (gpr_xor_spec_2 a b f).run σ = .ok (a ^^^ b, logicFlags16 (a ^^^ b) f, afMask) σ := by
  rw [← logic16_run]
  simp only [gpr_xor_spec_2, logic16_res, logxor, afMask]

theorem gpr_or_spec_1_run (a b : BitVec 8) (f : BitVec 32) (σ : XState) :
    (gpr_or_spec_1 a b f).run σ = .ok (a ||| b, logicFlags8 (a ||| b) f, afMask) σ := by
  rw [← logic8_run]
  simp only [gpr_or_spec_1, logic8_res, afMask]

omit [SailChoice] in
/-- What `write_user_rflags (logicFlags16 r f) afMask` stores, with AF := `c`. -/
theorem rflagsMergeAF_logicFlags16 (r : BitVec 16) (f : BitVec 32) (c : BitVec 1) :
    rflagsMergeAF f (logicFlags16 r f) c = updFlags f 0#1
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) c (bool_to_bits (r == 0))
      (bool_to_bits r.msb) 0#1 := by
  simp only [rflagsMergeAF, logicFlags16, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf,
    _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf,
    _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]

/-! ## `gpr_arith_logic_spec` at sizes 1 and 2 on zero-extended operands -/

omit [SailChoice] in
theorem trunc_setWidth8 (x : BitVec 8) : Sail.BitVec.truncate (x.setWidth 64) 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem trunc_setWidth16 (x : BitVec 16) : Sail.BitVec.truncate (x.setWidth 64) 16 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

/-- The size-1 spec for operation number `n` reduces to the 8-bit spec function. -/
theorem spec1_eq (n : Nat) (x y : BitVec 8) (f : BitVec 32) :
    gpr_arith_logic_spec 1 n (x.setWidth 64) (y.setWidth 64) f =
      (do let (r, o, u) ← gpr_arith_logic_spec_1 n x y f
          pure (Sail.BitVec.zeroExtend r 64, o, u)) := by
  simp only [gpr_arith_logic_spec, trunc_setWidth8]

/-- The size-2 spec for operation number `n` reduces to the 16-bit spec function. -/
theorem spec2_eq (n : Nat) (x y : BitVec 16) (f : BitVec 32) :
    gpr_arith_logic_spec 2 n (x.setWidth 64) (y.setWidth 64) f =
      (do let (r, o, u) ← gpr_arith_logic_spec_2 n x y f
          pure (Sail.BitVec.zeroExtend r 64, o, u)) := by
  simp only [gpr_arith_logic_spec, trunc_setWidth16]

end KrakenRefinement.Model.Narrow
