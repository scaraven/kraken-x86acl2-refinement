import KrakenRefinement.Model.Lib.AluSpec32
import KrakenRefinement.Model.Forms.AddFlags

/-!
# Batch B1 (`AluReg`), model side: size-4 spec runs of `or`, `and`/`test` and `add`

`gpr_arith_logic_spec 4 n` truncates both 64-bit operands to 32 bits and zero-extends the result.
* `gpr_or_spec_4_run` (n = 1) and `gpr_and_spec_4_run` (n = 3 and n = 7, `and` and `test`): the
  logic flags `logicFlags32` (CF = OF = 0; PF, ZF, SF of the 32-bit result; AF undefined).
* `gpr_add_spec_4_run` (n = 0): `addFlags32`, the 32-bit twin of the pilot's `addFlags`, stated
  directly as `updFlags` of six Boolean conditions in the shape of Kraken's `add`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluReg

/-! ## `add` at operand size 4 -/

/-- The model's 32-bit `add` result and output flags, as a pure term in the model's own
expressions (the 32-bit twin of the pilot's `addOut`). -/
def addOut32 (a b : BitVec 32) (f : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let raw : BitVec 33 := bits_of_int (a.toNatInt + b.toNatInt) 33
  let sraw : BitVec 33 := bits_of_int (a.toInt + b.toInt) 33
  let res : BitVec 32 := Sail.BitVec.truncate raw 32
  let cf := bool_to_bits (!((0 ≤b raw.toNatInt) && (raw.toNatInt <b 2 ^i 32)))
  let pf := bool_to_bits
      (!bits_to_bool (get_slice_int 1 (logcount_int (loghead_bits 8 res).toNatInt) 0))
  let of := bool_to_bits (!((-(2 ^i (32 -i 1)) ≤b sraw.toInt) && (sraw.toInt <b 2 ^i (32 -i 1))))
  (res, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f cf) pf)
      (add_af_spec32 a b)) (zf_spec res.toNatInt)) (sf_spec32 res)) of, Mk_rflagsbits 0#32)

/-- The rflags word after a 32-bit `add` of `a` and `b` from flags `f`: CF PF AF ZF SF OF
replaced, each by a condition in the shape of Kraken's `add`. -/
def addFlags32 (a b : BitVec 32) (f : BitVec 32) : BitVec 32 :=
  updFlags f (bool_to_bits ((a + b).toNat != a.toNat + b.toNat))
    (bool_to_bits (bitCount ((a + b).toNat % 256) % 2 == 0))
    (bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16))
    (bool_to_bits (a + b == 0)) (bool_to_bits (a + b).msb)
    (bool_to_bits ((a + b).toInt != a.toInt + b.toInt))

private theorem pow_32 : ((2 : Int) ^i (32 : Int)) = 4294967296 := rfl
private theorem pow_31 : ((2 : Int) ^i ((32 : Int) -i 1)) = 2147483648 := rfl

theorem add32_res (a b : BitVec 32) :
    Sail.BitVec.truncate (bits_of_int (a.toNatInt + b.toNatInt) 33) 32 = a + b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNatInt, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem add32_cf_eq (a b : BitVec 32) :
    (!((0 ≤b (bits_of_int (a.toNatInt + b.toNatInt) 33).toNatInt) &&
      ((bits_of_int (a.toNatInt + b.toNatInt) 33).toNatInt <b 2 ^i 32))) =
    ((a + b).toNat != a.toNat + b.toNat) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_32]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 33 (Int.ofNat a.toNat + Int.ofNat b.toNat)).toNat = a.toNat + b.toNat := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, BitVec.toNat_add, Bool.eq_iff_iff]; simp; omega

theorem add32_of_eq (a b : BitVec 32) :
    (!((-(2 ^i (32 -i 1)) ≤b (bits_of_int (a.toInt + b.toInt) 33).toInt) &&
      ((bits_of_int (a.toInt + b.toInt) 33).toInt <b 2 ^i (32 -i 1)))) =
    ((a + b).toInt != a.toInt + b.toInt) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_add, pow_31]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem add_af_spec32_eq (a b : BitVec 32) :
    add_af_spec32 a b = bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16) := by
  simp only [add_af_spec32, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_add]
  rw [Bool.eq_iff_iff]; simp; omega

theorem addOut32_eq (a b : BitVec 32) (f : BitVec 32) :
    addOut32 a b f = (a + b, addFlags32 a b f, 0#32) := by
  simp only [addOut32, addFlags32, updFlags, add32_res, add32_cf_eq, add32_of_eq,
    add_af_spec32_eq, sf_spec32_eq, zf_spec32_eq, pf32_eq]
  rfl

variable [SailChoice]

/-- `or` at operand size 4, on 64-bit register values. -/
theorem gpr_or_spec_4_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 1 a b f).run σ =
      .ok ((a.setWidth 32 ||| b.setWidth 32).setWidth 64,
        logicFlags32 (a.setWidth 32 ||| b.setWidth 32) f, afMask) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, gpr_or_spec_4, run_bind]
  rw [show Sail.BitVec.extractLsb (Sail.BitVec.truncate a 32 ||| Sail.BitVec.truncate b 32)
      31 0 = a.setWidth 32 ||| b.setWidth 32 by
    rw [logic32_res]; rfl]
  have := logic32_run (a.setWidth 32 ||| b.setWidth 32) f σ
  simp only [run_bind] at this
  simp only [afMask] at this ⊢
  rw [this]
  rfl

/-- `and` (n = 3) and `test` (n = 7) at operand size 4, on 64-bit register values. -/
theorem gpr_and_spec_4_run {n : Nat} (hn : n = 3 ∨ n = 7) (a b : BitVec 64) (f : BitVec 32)
    (σ : XState) :
    (gpr_arith_logic_spec 4 n a b f).run σ =
      .ok ((a.setWidth 32 &&& b.setWidth 32).setWidth 64,
        logicFlags32 (a.setWidth 32 &&& b.setWidth 32) f, afMask) σ := by
  have e : (gpr_arith_logic_spec_4 n (Sail.BitVec.truncate a 32) (Sail.BitVec.truncate b 32) f :
      SailM _) = gpr_and_spec_4 (Sail.BitVec.truncate a 32) (Sail.BitVec.truncate b 32) f := by
    rcases hn with rfl | rfl <;> rfl
  simp only [gpr_arith_logic_spec, e, gpr_and_spec_4, run_bind]
  rw [show Sail.BitVec.extractLsb (Sail.BitVec.truncate a 32 &&& Sail.BitVec.truncate b 32)
      31 0 = a.setWidth 32 &&& b.setWidth 32 by
    rw [logic32_res]; rfl]
  have := logic32_run (a.setWidth 32 &&& b.setWidth 32) f σ
  simp only [run_bind] at this
  simp only [afMask] at this ⊢
  rw [this]
  rfl

theorem gpr_add_spec_4_raw (a b : BitVec 32) (f : BitVec 32) (σ : XState) :
    (gpr_add_spec_4 a b f).run σ = .ok (addOut32 a b f) σ := by
  simp only [gpr_add_spec_4, cf_spec32, pf_spec32, of_spec32, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure]
  rfl

/-- `add` at operand size 4, on 64-bit register values. -/
theorem gpr_add_spec_4_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 0 a b f).run σ =
      .ok ((a.setWidth 32 + b.setWidth 32).setWidth 64,
        addFlags32 (a.setWidth 32) (b.setWidth 32) f, 0#32) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, run_bind, gpr_add_spec_4_raw,
    addOut32_eq]
  rfl

end KrakenRefinement.Model.AluReg
