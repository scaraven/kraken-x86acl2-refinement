import KrakenRefinement.Sim.Forms.Rmw.CarryOp
import KrakenRefinement.Sim.Forms.Rmw.Spec
import KrakenRefinement.Model.Forms.AluCarry.Spec816
import KrakenRefinement.Sim.Forms.AluCarry.Status

/-!
# Stage S4: the `adc`/`sbb` spec and flags write at every width

`cop_spec_all o w x y f c`: with the model's carry-in `cfIn f` equal to Kraken's carry `c`, the
model's `gpr_arith_logic_spec (wsz w) o.n` on the zero-extended destination `x` and source `y`
returns Kraken's result `o.res x y c` and the flags word `stUpd f (o.kst x y c)` (Kraken's
status over `f`), with no undefined flag; `write_user_rflags` then stores exactly that word.
At `W32`/`W64` this is stage E1's `gpr_adc_spec_4_run` & co. (the register forms' lemmas), at
`W8`/`W16` the new size-1/2 runs of `Model/Forms/AluCarry/Spec816.lean`. The same lemma serves
`op [m], r`, `op r, [m]` and `op [m], imm`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

/-- The model-side result of `adc`/`sbb` (`adcRes`, `sbbRes`). -/
def COp.mres {k : Nat} : COp → BitVec k → BitVec k → Nat → BitVec k
  | .adc, x, y, c => adcRes x y c
  | .sbb, x, y, c => sbbRes x y c

/-- The model-side flags word of `adc`/`sbb` (`adcFlags`, `sbbFlags`). -/
def COp.mflags {k : Nat} : COp → BitVec k → BitVec k → Nat → BitVec 32 → BitVec 32
  | .adc, x, y, c, f => adcFlags x y c f
  | .sbb, x, y, c, f => sbbFlags x y c f

theorem cop_res_eq (o : COp) {k : Nat} (x y : BitVec k) (c : Bool) :
    o.res x y c = o.mres x y c.toNat := by
  cases o
  · exact Sim.AluCarry.adc_res_comm x y c.toNat
  · rfl

theorem cop_kst_eq (o : COp) {w : Width} (x y : BitVec w.bits) (c : Bool) (f : BitVec 32) :
    stUpd f (o.kst x y c) = o.mflags x y c.toNat f := by
  have := Bool.toNat_le c
  cases o
  · simp only [COp.kst, COp.mflags, adcFlags, stUpd, status_from_result_all]
    rw [Sim.AluCarry.adc_res_comm]
    simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]
    congr 2
    · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
    · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
    · rw [Int.add_comm y.toInt]
  · simp only [COp.kst, COp.mflags, sbbFlags, stUpd, status_from_result_all]
    simp only [sbbRes, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]

variable [SailChoice]

/-- `adc`/`sbb`: the model's spec on zero-extended operands, at every width. -/
theorem cop_spec_all (o : COp) (w : Width) (x y : BitVec w.bits) (f : BitVec 32) (c : Bool)
    (hc : cfIn f = c.toNat) (σ : XState) :
    (gpr_arith_logic_spec (wsz w) o.n (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((o.res x y c).setWidth 64, stUpd f (o.kst x y c), 0#32) σ := by
  rw [cop_res_eq, cop_kst_eq, ← hc]
  cases w
  · change BitVec 8 at x y
    cases o
    · exact (adc_spec_816 x y 0 0 f σ).1
    · exact (sbb_spec_816 x y 0 0 f σ).1
  · change BitVec 16 at x y
    cases o
    · exact (adc_spec_816 0 0 x y f σ).2
    · exact (sbb_spec_816 0 0 x y f σ).2
  · change BitVec 32 at x y
    cases o
    · show (gpr_arith_logic_spec 4 2 _ _ _).run σ = _
      rw [gpr_adc_spec_4_run, setWidth64_32, setWidth64_32]; rfl
    · show (gpr_arith_logic_spec 4 6 _ _ _).run σ = _
      rw [gpr_sbb_spec_4_run, setWidth64_32, setWidth64_32]; rfl
  · change BitVec 64 at x y
    cases o
    · show (gpr_arith_logic_spec 8 2 _ _ _).run σ = _
      rw [gpr_adc_spec_8_run', BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl
    · show (gpr_arith_logic_spec 8 6 _ _ _).run σ = _
      rw [gpr_sbb_spec_8_run', BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl

/-- The flags write of `adc`/`sbb` stores Kraken's status over `f`. -/
theorem cop_flags (st : StatusFlags) {f : BitVec 32} (σ : XState)
    (hf : σ.regs.get? .rflags = some f) :
    (write_user_rflags (stUpd f st) 0#32).run σ =
      .ok () { σ with regs := σ.regs.insert .rflags (stUpd f st) } := by
  rw [write_user_rflags_run _ hf, stUpd, rflagsMerge_updFlags]

end KrakenRefinement.Sim.Rmw
