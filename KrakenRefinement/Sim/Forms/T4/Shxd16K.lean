import KrakenRefinement.Sim.Forms.Rot816.Kraken
import KrakenRefinement.Sim.Forms.Rmw.ShxdK

/-!
# Stage T4 (round 3): Kraken's 16-bit `shld`/`shrd` on a register

Kraken's effect of `shld`/`shrd r16, r16', c` (`shxdOperation l`, `l` = `shld`) on the low word of
register `d` (`succK16`), for a masked count (5 bits) of 0, 1, 2..16 and above 16, unfolded from
`Operation.interp` (each proof ends in `Iff.rfl`):
* 0: the register is rewritten with its own value, the status kept;
* 1: the value `shxdV l a b 1`, CF `shxdCF l a 1`, OF `v.msb != a.msb`, AF any value;
* 2..16: the value and CF likewise, AF and OF any value;
* above 16 (`count > w.bits`): every status and every 16-bit value (Kraken's `undefined` status
  and `undefined` result, both universally quantified under `Effects.All`).
-/

open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Rot816 KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.T4

/-- The common unfolding of the 16-bit effects. -/
local macro "eff16" : tactic => `(tactic| (
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

section Kraken
variable [Host] (k : Nat) (aw : Width) (l : Bool) (d r : Reg64) (c : ShiftCountExpr)
  (dat : MachineData) (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W16 = n)

include hn in
theorem shxd16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) c))
      dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  cases l <;> simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte] <;> eff16 <;>
  simp only [hn, beq_self_eq_true, ↓reduceIte] <;> exact Iff.rfl

include hn in
theorem shxd16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) c))
      dat).All P ↔
    ∀ af : Bool, P (succK16 k d dat (.from_result
      (shxdV l (dat.regs.get (.low d .W16)) (dat.regs.get (.low r .W16)) 1)
      { cf := shxdCF l (dat.regs.get (.low d .W16)) 1, af,
        of := (shxdV l (dat.regs.get (.low d .W16)) (dat.regs.get (.low r .W16)) 1).msb !=
          (dat.regs.get (.low d .W16)).msb })
      (shxdV l (dat.regs.get (.low d .W16)) (dat.regs.get (.low r .W16)) 1)) := by
  subst h1
  cases l <;> simp only [shxdOperation, shxdV, shxdCF, Bool.false_eq_true, ↓reduceIte] <;> eff16 <;>
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W16.bits) by decide] <;> exact Iff.rfl

include hn in
theorem shxd16_eff_mid (h2 : 2 ≤ n) (h16 : n ≤ 16) :
    (instrEffect k (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) c))
      dat).All P ↔
    ∀ af o : Bool, P (succK16 k d dat (.from_result
      (shxdV l (dat.regs.get (.low d .W16)) (dat.regs.get (.low r .W16)) n)
      { cf := shxdCF l (dat.regs.get (.low d .W16)) n, af, of := o })
      (shxdV l (dat.regs.get (.low d .W16)) (dat.regs.get (.low r .W16)) n)) := by
  cases l <;> simp only [shxdOperation, shxdV, shxdCF, Bool.false_eq_true, ↓reduceIte] <;> eff16 <;>
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte, show ¬ (n > Width.W16.bits) from Nat.not_lt.mpr h16] <;>
  exact Iff.rfl

include hn in
theorem shxd16_eff_big (h16 : 16 < n) :
    (instrEffect k (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) c))
      dat).All P ↔
    ∀ (st : StatusFlags) (v : BitVec 16), P (succK16 k d dat st v) := by
  cases l <;> simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte] <;> eff16 <;>
  simp only [hn, show (n == 0) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte, show n > Width.W16.bits from h16] <;>
  exact Iff.rfl

end Kraken

end KrakenRefinement.Sim.T4
