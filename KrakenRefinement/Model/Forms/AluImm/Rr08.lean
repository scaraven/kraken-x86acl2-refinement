import KrakenRefinement.Model.Lib.Setcc

/-!
# Stage C2 (B2 `AluImm`): the 8-bit register read `rr08` (also used by B4)

`rr08 i rex` reads the low byte of GPR `i` when a REX byte is present or `i < 4` (al..bl, and
spl..dil, r8b..r15b with REX), and bits 8..15 of GPR `i - 4` otherwise (ah..bh).
* `rr08_low_run`, `rgfi_size1_low_run`: the low-byte case;
* `rr08_high_run`, `rgfi_size1_high_run`: the ah..bh case (no REX, `4 ≤ i`).
`rgfi_size1_*` are the operand-size-1 reads (`rgfi_size 1`), zero-extended to 64 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

theorem rr08_low_run (i : BitVec 4) (rex : BitVec 8) (σ : XState)
    (hi : rex ≠ 0#8 ∨ i.toNat < 4) :
    (rr08 i rex).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok (v.setWidth 8) σ
      | none => .error .Unreachable σ := by
  have e : ((BitVec.toNatInt i).toNat : Int) = BitVec.toNatInt i := by simp [BitVec.toNatInt]
  have hc : ((!(rex == 0#8)) || ((BitVec.toNatInt i).toNat <b 4)) = true := by
    rcases hi with hi | hi
    · simp [hi]
    · simp [BitVec.toNatInt, hi]
  simp only [rr08, hc, ↓reduceIte, e, run_bind, rgfi_run]
  cases gprGet? σ.regs (regOfIdx i) <;> simp [Sail.BitVec.truncate]

theorem rgfi_size1_low_run (i : BitVec 4) (rex : BitVec 8) (σ : XState)
    (hi : rex ≠ 0#8 ∨ i.toNat < 4) :
    (rgfi_size (bits_of_int 1 4) i rex).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok ((v.setWidth 8).setWidth 64) σ
      | none => .error .Unreachable σ := by
  simp +decide only [rgfi_size, ↓reduceIte, run_bind, rr08_low_run i rex σ hi]
  cases gprGet? σ.regs (regOfIdx i) <;> simp [Sail.BitVec.zeroExtend]

theorem rr08_high_run (i : BitVec 4) (σ : XState) (h4 : 4 ≤ i.toNat) :
    (rr08 i 0#8).run σ =
      match gprGet? σ.regs (regOfIdx (i - 4#4)) with
      | some v => .ok (v.extractLsb 15 8) σ
      | none => .error .Unreachable σ := by
  have hc : ((!((0#8 : BitVec 8) == 0#8)) || ((BitVec.toNatInt i).toNat <b 4)) = false := by
    have : ¬ ((BitVec.toNatInt i).toNat < 4) := by simp [BitVec.toNatInt]; omega
    simp [this]
  have e : BitVec.toNatInt (bits_of_int (((BitVec.toNatInt i).toNat : Int) -i 4) 4) =
      BitVec.toNatInt (i - 4#4) := by
    simp only [BitVec.toNatInt, bits_of_int_eq]
    congr 1
    simp [BitVec.toNat_ofInt, BitVec.toNat_sub]
    omega
  simp only [rr08, hc, Bool.false_eq_true, ↓reduceIte, e, run_bind, rgfi_run]
  cases gprGet? σ.regs (regOfIdx (i - 4#4)) <;> simp [Sail.BitVec.extractLsb]

theorem rgfi_size1_high_run (i : BitVec 4) (σ : XState) (h4 : 4 ≤ i.toNat) :
    (rgfi_size (bits_of_int 1 4) i 0#8).run σ =
      match gprGet? σ.regs (regOfIdx (i - 4#4)) with
      | some v => .ok ((v.extractLsb 15 8).setWidth 64) σ
      | none => .error .Unreachable σ := by
  simp +decide only [rgfi_size, ↓reduceIte, run_bind, rr08_high_run i σ h4]
  cases gprGet? σ.regs (regOfIdx (i - 4#4)) <;> simp [Sail.BitVec.zeroExtend]

end KrakenRefinement.Model.AluImm
