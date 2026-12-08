import KrakenRefinement.Sim.Forms.Shift2.Start

/-!
# Stage E3 (`S_shift2`): Kraken's `sar`, `ror`, `rcl`, `rcr` on a 64-bit register

Kraken's effect on register `d` with count expression `c`, for a masked count of 0, 1 and at least
2 (`succK`: the successor writing `v` to `d` with status `st`). Flags Kraken leaves undefined are
universally quantified. `rcl`/`rcr` rotate the 65-bit `CF ++ a` (`rclT`, `rcrT` below).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W64 = n)

/-- The common unfolding of the shift effects. -/
local macro "shift_eff" : tactic => `(tactic| (
  rw [← get_low64]
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set,
    apply_ite (Effects.All _), Effects.All]))

include hn in
theorem sar_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.sar (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem sar_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.sar (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result ((dat.regs.get64 d).sshiftRight 1)
      { cf := (dat.regs.get64 d).getLsbD 0, af, of := false })
      ((dat.regs.get64 d).sshiftRight 1)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Nat.sub_self, BitVec.sshiftRight_zero]
  exact Iff.rfl

include hn in
theorem sar_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W64 (.sar (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat (.from_result ((dat.regs.get64 d).sshiftRight n)
      { cf := ((dat.regs.get64 d).sshiftRight (n - 1)).getLsbD 0, af, of := o })
      ((dat.regs.get64 d).sshiftRight n)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.ror (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.ror (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat ⟨((dat.regs.get64 d).rotateRight 1).msb, dat.status.pf, dat.status.af,
      dat.status.zf, dat.status.sf,
      ((dat.regs.get64 d).rotateRight 1).msb != (dat.regs.get64 d).msb⟩
      ((dat.regs.get64 d).rotateRight 1)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W64 (.ror (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ o : Bool, P (succK k d dat ⟨((dat.regs.get64 d).rotateRight n).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩ ((dat.regs.get64 d).rotateRight n)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

/-- Kraken's `rcl` rotation of the 65-bit `CF ++ a`. -/
abbrev rclK (cf : Bool) (a : BitVec 64) (n : Nat) : BitVec 65 := (BitVec.ofBool cf ++ a).rotateLeft
    n

/-- Kraken's `rcr` rotation of the 65-bit `CF ++ a`. -/
abbrev rcrK (cf : Bool) (a : BitVec 64) (n : Nat) : BitVec 65 :=
  (BitVec.ofBool cf ++ a).rotateRight n

include hn in
theorem rcl_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.rcl (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.rcl (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat ⟨(rclK dat.status.cf (dat.regs.get64 d) 1).msb, dat.status.pf, dat.status.af,
      dat.status.zf, dat.status.sf,
      ((rclK dat.status.cf (dat.regs.get64 d) 1).take 64).msb != (dat.regs.get64 d).msb⟩
      ((rclK dat.status.cf (dat.regs.get64 d) 1).take 64)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W64 (.rcl (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ o : Bool, P (succK k d dat ⟨(rclK dat.status.cf (dat.regs.get64 d) n).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩
      ((rclK dat.status.cf (dat.regs.get64 d) n).take 64)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.rcr (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.rcr (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat ⟨(rcrK dat.status.cf (dat.regs.get64 d) 1).msb, dat.status.pf, dat.status.af,
      dat.status.zf, dat.status.sf,
      ((rcrK dat.status.cf (dat.regs.get64 d) 1).take 64).msb != (dat.regs.get64 d).msb⟩
      ((rcrK dat.status.cf (dat.regs.get64 d) 1).take 64)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W64 (.rcr (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ o : Bool, P (succK k d dat ⟨(rcrK dat.status.cf (dat.regs.get64 d) n).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩
      ((rcrK dat.status.cf (dat.regs.get64 d) n).take 64)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

end KrakenRefinement.Sim.Shift2
