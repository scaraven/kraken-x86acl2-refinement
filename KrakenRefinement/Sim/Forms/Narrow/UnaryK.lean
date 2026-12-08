import KrakenRefinement.Sim.Forms.Narrow.RR
import KrakenRefinement.Model.Forms.Narrow.Unary
import KrakenRefinement.Sim.Forms.AluImm.Unary64

/-!
# Stage E8 (`Narrow`): Kraken's side and the flag words of `inc dec not neg` at widths 8 and 16

* `UOp`: the four operations, with Kraken's syntax (`UOp.mk`), result (`UOp.res`), status
  (`UOp.kst`, from the status before: `inc`/`dec` keep CF, `not` keeps all), the encoder's
  `/digit` and opcode (`uOpc`: `FE`/`FF`, `F6`/`F7`). `uop_instrEffect`: Kraken's step.
* `incdec_spec`, `neg_spec`: the model's spec result and the flag word it writes (after its CF
  override) are Kraken's result and `stUpd f (u.kst x st)`, given that `f` holds Kraken's CF.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Narrow

inductive UOp | inc | dec | not | neg
  deriving DecidableEq, Repr

def UOp.mk {w : Width} : UOp → RegOrMem w → Operation w
  | .inc, d => .inc d
  | .dec, d => .dec d
  | .not, d => .not d
  | .neg, d => .neg d

def UOp.digit : UOp → Nat
  | .inc => 0 | .dec => 1 | .not => 2 | .neg => 3

/-- The opcode byte. -/
def uOpc (u : UOp) (w : Width) : UInt8 :=
  match u with
  | .inc | .dec => if w = .W8 then 0xFE else 0xFF
  | .not | .neg => if w = .W8 then 0xF6 else 0xF7

def UOp.res {k : Nat} : UOp → BitVec k → BitVec k
  | .inc, a => a + 1
  | .dec, a => a - 1
  | .not, a => ~~~a
  | .neg, a => -a

def UOp.kst {k : Nat} : UOp → BitVec k → StatusFlags → StatusFlags
  | .inc, a, st => .from_result (a + 1) {
      cf := st.cf
      af := ((a + 1).take 4).unsigned != (a.take 4).unsigned + 1,
      of := (a + 1).signed != a.signed + 1 }
  | .dec, a, st => .from_result (a - 1) {
      cf := st.cf
      af := ((a - 1).take 4).unsigned != (a.take 4).unsigned - 1,
      of := (a - 1).signed != a.signed - 1 }
  | .neg, b, _ => .from_result (-b) {
      cf := b != 0
      af := (b.take 4) != 0,
      of := (-b).signed != - b.signed }
  | .not, _, st => st

section Kraken
variable [Host]

def uopNext {w : Width} (k : Nat) (u : UOp) (d : Reg w) (dat : MachineData) : MachineState :=
  ⟨{ dat with
      status := u.kst (dat.regs.get d) dat.status
      regs := dat.regs.set d (u.res (dat.regs.get d)) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

theorem uop_instrEffect (k : Nat) (aw : Width) {w : Width} (u : UOp) (d : Reg w)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (u.mk (.reg d))) dat).All P ↔ P (uopNext k u d dat) := by
  cases u <;> exact Iff.rfl

end Kraken

theorem one_setWidth {w : Width} (hw : Narrow w) :
    (1#64 : BitVec 64) = (1 : BitVec w.bits).setWidth 64 := by
  rcases hw with rfl | rfl <;> rfl

theorem zero_setWidth {w : Width} (hw : Narrow w) :
    (0#64 : BitVec 64) = (0 : BitVec w.bits).setWidth 64 := by
  rcases hw with rfl | rfl <;> rfl

theorem stUpd_cf (f : BitVec 32) (st : StatusFlags) (c : Bool) :
    _update_rflagsbits_cf (stUpd f st) (bool_to_bits c) = stUpd f { st with cf := c } := by
  simp only [stUpd, update_cf_updFlags]

theorem from_result_cf {k : Nat} (v : BitVec k) (r : StatusFlags.from_result.Remaining) (c : Bool) :
    { StatusFlags.from_result v r with cf := c } =
      StatusFlags.from_result v { r with cf := c } := rfl

theorem inc_kst {w : Width} (hw : Narrow w) (x : BitVec w.bits) (st : StatusFlags) :
    UOp.inc.kst x st = { BOp.add.kst x 1 false with cf := st.cf } := by
  simp only [UOp.kst, BOp.kst, from_result_cf, BitVec.add_comm 1 x]
  congr 2
  · rcases hw with rfl | rfl <;>
    · rw [take4_unsigned, take4_unsigned, take4_unsigned, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
      rw [show (1 : BitVec _).toNat = 1 from rfl]
      omega
  · rcases hw with rfl | rfl <;>
    · simp only [BitVec.signed]
      rw [show (1 : BitVec _).toInt = 1 from rfl, Int.add_comm 1]

theorem dec_kst {w : Width} (hw : Narrow w) (x : BitVec w.bits) (st : StatusFlags) :
    UOp.dec.kst x st = { BOp.sub.kst x 1 false with cf := st.cf } := by
  simp only [UOp.kst, BOp.kst, from_result_cf]
  congr 2
  · rcases hw with rfl | rfl <;>
    · rw [take4_unsigned, take4_unsigned, take4_unsigned]
      rfl
  · rcases hw with rfl | rfl <;>
    · simp only [BitVec.signed]
      rw [show (1 : BitVec _).toInt = 1 from rfl]

theorem neg_kst {w : Width} (hw : Narrow w) (x : BitVec w.bits) (st : StatusFlags) :
    UOp.neg.kst x st = { BOp.sub.kst 0 x false with cf := x != 0 } := by
  have hz : (0 : BitVec w.bits) - x = -x := by simp
  simp only [UOp.kst, BOp.kst, from_result_cf, hz]
  congr 2
  · rcases hw with rfl | rfl <;>
    · rw [take4_unsigned, take4_unsigned, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
      have := x.isLt
      simp only [BitVec.unsigned, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_neg,
        Width.bits] at this ⊢
      rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, show (0 : BitVec 4).toNat = 0 from rfl,
        show BitVec.toNat (0 : BitVec _) = 0 from rfl, Nat.shiftRight_zero]
      omega
  · rcases hw with rfl | rfl <;>
    · simp only [BitVec.signed]
      rw [show (0 : BitVec _).toInt = 0 from rfl, Int.zero_sub]

variable [SailChoice]

/-- The arithmetic operations' spec, with the flag word in `stUpd` form. -/
theorem arith_spec (o : BOp) (ho : o = .add ∨ o = .sub) {w : Width} (hw : Narrow w)
    (x y : BitVec w.bits) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec (wsz w) o.n (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((o.res x y).setWidth 64, stUpd f (o.kst x y false), 0#32) σ := by
  rcases hw with rfl | rfl <;> rcases ho with rfl | rfl
  · show (gpr_arith_logic_spec 1 0 _ _ _).run σ = _
    rw [spec1_eq]
    simp only [gpr_arith_logic_spec_1, run_bind, gpr_add_spec_1_run, run_pure, BOp.res,
      BitVec.add_comm y x, kst_add (.inl rfl), addFlags8_eq]
    rfl
  · show (gpr_arith_logic_spec 1 4 _ _ _).run σ = _
    rw [spec1_eq]
    simp only [gpr_arith_logic_spec_1, run_bind, gpr_sub_spec_1_run, run_pure, BOp.res,
      kst_sub (.inl rfl) .sub (.inl rfl)]
    rfl
  · show (gpr_arith_logic_spec 2 0 _ _ _).run σ = _
    rw [spec2_eq]
    simp only [gpr_arith_logic_spec_2, run_bind, gpr_add_spec_2_run, run_pure, BOp.res,
      BitVec.add_comm y x, kst_add (.inr rfl)]
    rfl
  · show (gpr_arith_logic_spec 2 4 _ _ _).run σ = _
    rw [spec2_eq]
    simp only [gpr_arith_logic_spec_2, run_bind, gpr_sub_spec_2_run, run_pure, BOp.res,
      kst_sub (.inr rfl) .sub (.inl rfl)]
    rfl

end KrakenRefinement.Sim.Narrow
