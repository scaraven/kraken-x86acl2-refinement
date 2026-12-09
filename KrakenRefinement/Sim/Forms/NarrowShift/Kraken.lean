import KrakenRefinement.Sim.Forms.Rot816.Kraken

/-!
# Stage S6 (`S_narrowShift`): Kraken's 8-bit `sar` and 16-bit `sar`, `shl`, `shr`

Kraken's effect on the low byte or word of register `d` (`succK8`, `succK16`), for a masked count
(5 bits) of 0, 1, and above. AF is `undefined` (quantified); OF is `undefined` for counts other
than 1; for `shl`/`shr` CF is `undefined` for counts of at least the width. `sar`'s CF is defined
for every count (`(a.sshiftRight (n - 1)).getLsbD 0`). `shl`/`shr` at 8 bits are
`Sim/Forms/AluImm/Shift8.lean`'s (`shl8_eff_*`, `shr8_eff_*`).
-/

open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Sim.NarrowShift

/-- The common unfolding of the 8- and 16-bit effects. -/
local macro "effN" : tactic => `(tactic| (
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

section Kraken8
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W8 = n)

include hn in
theorem sar8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.sar (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  effN
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem sar8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.sar (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af : Bool, P (succK8 k d dat (.from_result ((dat.regs.get (.low d .W8)).sshiftRight 1)
      { cf := (dat.regs.get (.low d .W8)).getLsbD 0, af, of := false }) ((dat.regs.get (.low d .W8)).sshiftRight 1)) := by
  subst h1
  effN
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Nat.sub_self, BitVec.sshiftRight_zero]
  exact Iff.rfl

include hn in
theorem sar8_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.sar (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK8 k d dat (.from_result ((dat.regs.get (.low d .W8)).sshiftRight n)
      { cf := ((dat.regs.get (.low d .W8)).sshiftRight (n - 1)).getLsbD 0, af, of := o }) ((dat.regs.get (.low d .W8)).sshiftRight n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken8

section Kraken16
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W16 = n)

include hn in
theorem sar16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.sar (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  effN
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem sar16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.sar (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)).sshiftRight 1)
      { cf := (dat.regs.get (.low d .W16)).getLsbD 0, af, of := false }) ((dat.regs.get (.low d .W16)).sshiftRight 1)) := by
  subst h1
  effN
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Nat.sub_self, BitVec.sshiftRight_zero]
  exact Iff.rfl

include hn in
theorem sar16_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W16 (.sar (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)).sshiftRight n)
      { cf := ((dat.regs.get (.low d .W16)).sshiftRight (n - 1)).getLsbD 0, af, of := o }) ((dat.regs.get (.low d .W16)).sshiftRight n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.shl (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  effN
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.shl (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) <<< 1)
      { cf := (dat.regs.get (.low d .W16)).msb, af, of := ((dat.regs.get (.low d .W16)) <<< 1).msb != (dat.regs.get (.low d .W16)).msb }) ((dat.regs.get (.low d .W16)) <<< 1)) := by
  subst h1
  effN
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W16.bits by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shl16_eff_mid (h2 : 2 ≤ n) (hw : n < 16) :
    (instrEffect k (.regular aw .W16 (.shl (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) <<< n)
      { cf := ((dat.regs.get (.low d .W16)) <<< (n - 1)).msb, af, of := o }) ((dat.regs.get (.low d .W16)) <<< n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W16.bits from hw, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl16_eff_big (hw : 16 ≤ n) :
    (instrEffect k (.regular aw .W16 (.shl (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af cf o : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) <<< n)
      { cf, af, of := o }) ((dat.regs.get (.low d .W16)) <<< n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ n < Width.W16.bits from Nat.not_lt.2 hw, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.shr (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  effN
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.shr (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) >>> 1)
      { cf := (dat.regs.get (.low d .W16)).getLsbD 0, af, of := (dat.regs.get (.low d .W16)).msb }) ((dat.regs.get (.low d .W16)) >>> 1)) := by
  subst h1
  effN
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W16.bits by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shr16_eff_mid (h2 : 2 ≤ n) (hw : n < 16) :
    (instrEffect k (.regular aw .W16 (.shr (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) >>> n)
      { cf := (dat.regs.get (.low d .W16)).getLsbD (n - 1), af, of := o }) ((dat.regs.get (.low d .W16)) >>> n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W16.bits from hw, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr16_eff_big (hw : 16 ≤ n) :
    (instrEffect k (.regular aw .W16 (.shr (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ af cf o : Bool, P (succK16 k d dat (.from_result ((dat.regs.get (.low d .W16)) >>> n)
      { cf, af, of := o }) ((dat.regs.get (.low d .W16)) >>> n)) := by
  effN
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ n < Width.W16.bits from Nat.not_lt.2 hw, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken16

end KrakenRefinement.Sim.NarrowShift
