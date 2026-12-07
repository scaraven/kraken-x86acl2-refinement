import KrakenRefinement.Model.Lib.AluSpec32

/-!
# Stage C2 (B2 `AluImm`): the size-4 `cmp` and `or` spec runs

`gpr_arith_logic_spec 4 n` truncates both operands to 32 bits and zero-extends the result.
* `subFlags32 a b f`: the rflags word of a 32-bit `sub`/`cmp` (all six flags defined), the 32-bit
  twin of C1's `subFlags`; `gpr_sub_spec_size4_run` covers operation 4 (`sub`) and 8 (`cmp`).
* `gpr_or_spec_size4_run`: operation 1 (`or`) with `logicFlags32` and the undefined AF
  (`afMask`), the twin of C1's `gpr_xor_spec_size4_run`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

/-- The rflags word after the 32-bit `a - b` from flags `f`. -/
def subFlags32 (a b : BitVec 32) (f : BitVec 32) : BitVec 32 :=
  let r := a - b
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_af
    (_update_rflagsbits_pf (_update_rflagsbits_cf f
      (bool_to_bits ((r.toNat : Int) != (a.toNat : Int) - b.toNat)))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (((r.toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int))))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb))
      (bool_to_bits (r.toInt != a.toInt - b.toInt))

private theorem pow_31 : ((2 : Int) ^i ((32 : Int) -i 1)) = 2147483648 := rfl

variable (a b : BitVec 32)

theorem sub32_res : Sail.BitVec.truncate (bits_of_int (a.toInt - b.toInt) 33) 32 = a - b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), BitVec.toInt_sub]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  split <;> split <;> omega

theorem sub32_cf_eq : bool_to_bits (a.toNatInt <b b.toNatInt) =
    bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat) := by
  congr 1
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub32_of_eq :
    bool_to_bits (!(((-(2 ^i (32 -i 1))) ≤b (bits_of_int (a.toInt - b.toInt) 33).toInt) &&
      ((bits_of_int (a.toInt - b.toInt) 33).toInt <b 2 ^i (32 -i 1)))) =
    bool_to_bits ((a - b).toInt != a.toInt - b.toInt) := by
  congr 1
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_sub, pow_31]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem sub_af_spec32_eq : sub_af_spec32 a b = bool_to_bits
    ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
      ((b.toNat % 16 : Nat) : Int)) := by
  simp only [sub_af_spec32, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toInt_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  simp only [Int.bmod]
  rw [Bool.eq_iff_iff]; simp; split <;> omega

variable [SailChoice]

theorem gpr_sub_spec_4_run (f : BitVec 32) (σ : XState) :
    (gpr_sub_spec_4 a b f).run σ = .ok (a - b, subFlags32 a b f, 0#32) σ := by
  simp only [gpr_sub_spec_4, pf_spec32, of_spec32, signed_byte_p_int, logbitp_int, run_bind,
    run_pure]
  simp only [subFlags32, sub32_res, sub32_cf_eq, sub_af_spec32_eq, sf_spec32_eq, zf_spec32_eq]
  rw [← pf32_eq, ← sub32_of_eq]
  rfl

/-- `sub` (4) and `cmp` (8) at operand size 4, on 64-bit register values. -/
theorem gpr_sub_spec_size4_run (n : Nat) (hn : n = 4 ∨ n = 8) (x y : BitVec 64) (f : BitVec 32)
    (σ : XState) :
    (gpr_arith_logic_spec 4 n x y f).run σ =
      .ok ((x.setWidth 32 - y.setWidth 32).setWidth 64,
        subFlags32 (x.setWidth 32) (y.setWidth 32) f, 0#32) σ := by
  rcases hn with rfl | rfl <;>
  · simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, run_bind]
    rw [show Sail.BitVec.truncate x 32 = x.setWidth 32 from rfl,
      show Sail.BitVec.truncate y 32 = y.setWidth 32 from rfl, gpr_sub_spec_4_run]
    rfl

/-- `or` at operand size 4, on 64-bit register values. -/
theorem gpr_or_spec_size4_run (x y : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec 4 1 x y f).run σ =
      .ok ((x.setWidth 32 ||| y.setWidth 32).setWidth 64,
        logicFlags32 (x.setWidth 32 ||| y.setWidth 32) f, afMask) σ := by
  simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_4, gpr_or_spec_4, run_bind]
  rw [show Sail.BitVec.extractLsb (Sail.BitVec.truncate x 32 ||| Sail.BitVec.truncate y 32)
      31 0 = x.setWidth 32 ||| y.setWidth 32 by
    rw [logic32_res]; rfl]
  have := logic32_run (x.setWidth 32 ||| y.setWidth 32) f σ
  simp only [run_bind] at this
  simp only [afMask] at this ⊢
  rw [this]
  rfl

omit [SailChoice] in
/-- `subFlags32` in the `updFlags` shape. -/
theorem subFlags32_eq (a b : BitVec 32) (f : BitVec 32) : subFlags32 a b f = updFlags f
    (bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat))
    (bool_to_bits (bitCount ((a - b).toNat % 256) % 2 == 0))
    (bool_to_bits ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int)))
    (bool_to_bits (a - b == 0)) (bool_to_bits (a - b).msb)
    (bool_to_bits ((a - b).toInt != a.toInt - b.toInt)) := rfl

end KrakenRefinement.Model.AluImm
