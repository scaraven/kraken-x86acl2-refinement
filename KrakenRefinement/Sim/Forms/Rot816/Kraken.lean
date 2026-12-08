import KrakenRefinement.Sim.Forms.Shift2.Kraken32
import KrakenRefinement.Sim.Forms.AluImm.Shift8

/-!
# Stage E7 (`S_rot816`): Kraken's 8- and 16-bit `rol`, `ror`, `rcl`, `rcr`

Kraken's effect on the low byte or word of register `d` (`succK8`, `succK16`: the successor
replacing the low 8 or 16 bits of the register, `replaceLow`, and keeping the rest), for a masked
count (5 bits) of 0, 1 and at least 2. OF, which Kraken leaves undefined for counts other than 1,
is universally quantified. `rcl`/`rcr` rotate the 9- or 17-bit `CF ++ a` (`rclK8` … `rcrK16`);
Kraken's `rotateLeft`/`rotateRight` reduce the count modulo the width, as the architecture does.
-/

open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Rot816

/-- Kraken's `rcl` rotation at 8 bits. -/
abbrev rclK8 (cf : Bool) (a : BitVec 8) (n : Nat) : BitVec 9 := (BitVec.ofBool cf ++ a).rotateLeft n
/-- Kraken's `rcr` rotation at 8 bits. -/
abbrev rcrK8 (cf : Bool) (a : BitVec 8) (n : Nat) : BitVec 9 := (BitVec.ofBool cf ++
    a).rotateRight n
/-- Kraken's `rcl` rotation at 16 bits. -/
abbrev rclK16 (cf : Bool) (a : BitVec 16) (n : Nat) : BitVec 17 :=
  (BitVec.ofBool cf ++ a).rotateLeft n
/-- Kraken's `rcr` rotation at 16 bits. -/
abbrev rcrK16 (cf : Bool) (a : BitVec 16) (n : Nat) : BitVec 17 :=
  (BitVec.ofBool cf ++ a).rotateRight n

/-- Kraken's successor of instruction `k` replacing the low word of `d` by `v`, status `st`. -/
abbrev succK16 [Host] (k : Nat) (d : Reg64) (dat : MachineData) (st : StatusFlags)
    (v : BitVec 16) : MachineState :=
  ⟨{ dat with status := st, regs := dat.regs.set64 d ((dat.regs.get64 d).replaceLow v) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

/-- The common unfolding of the 8- and 16-bit effects. -/
local macro "eff816" : tactic => `(tactic| (
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

section Kraken8
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W8 = n)

include hn in
theorem rol8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.rol (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.rol (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat ⟨((dat.regs.get (.low d .W8)).rotateLeft 1).getLsbD 0, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((dat.regs.get (.low d .W8)).rotateLeft 1).msb != (dat.regs.get (.low d .W8)).msb⟩
        ((dat.regs.get (.low d .W8)).rotateLeft 1)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol8_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.rol (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ o : Bool, P (succK8 k d dat ⟨((dat.regs.get (.low d .W8)).rotateLeft n).getLsbD 0,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((dat.regs.get (.low d .W8)).rotateLeft n)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.ror (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.ror (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat ⟨((dat.regs.get (.low d .W8)).rotateRight 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((dat.regs.get (.low d .W8)).rotateRight 1).msb != (dat.regs.get (.low d .W8)).msb⟩
        ((dat.regs.get (.low d .W8)).rotateRight 1)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror8_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.ror (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ o : Bool, P (succK8 k d dat ⟨((dat.regs.get (.low d .W8)).rotateRight n).msb, dat.status.pf,
      dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((dat.regs.get (.low d .W8)).rotateRight n)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.rcl (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.rcl (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat ⟨(rclK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((rclK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).take 8).msb != (dat.regs.get (.low d
        .W8)).msb⟩ ((rclK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).take 8)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl8_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.rcl (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ o : Bool, P (succK8 k d dat ⟨(rclK8 dat.status.cf (dat.regs.get (.low d .W8)) n).msb,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((rclK8 dat.status.cf (dat.regs.get (.low d .W8)) n).take 8)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.rcr (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.rcr (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat ⟨(rcrK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((rcrK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).take 8).msb != (dat.regs.get (.low d
        .W8)).msb⟩ ((rcrK8 dat.status.cf (dat.regs.get (.low d .W8)) 1).take 8)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr8_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.rcr (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ o : Bool, P (succK8 k d dat ⟨(rcrK8 dat.status.cf (dat.regs.get (.low d .W8)) n).msb,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((rcrK8 dat.status.cf (dat.regs.get (.low d .W8)) n).take 8)) := by
  eff816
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
theorem rol16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.rol (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.rol (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat ⟨((dat.regs.get (.low d .W16)).rotateLeft 1).getLsbD 0, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((dat.regs.get (.low d .W16)).rotateLeft 1).msb != (dat.regs.get (.low d .W16)).msb⟩
        ((dat.regs.get (.low d .W16)).rotateLeft 1)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol16_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W16 (.rol (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ o : Bool, P (succK16 k d dat ⟨((dat.regs.get (.low d .W16)).rotateLeft n).getLsbD 0,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((dat.regs.get (.low d .W16)).rotateLeft n)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.ror (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.ror (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat ⟨((dat.regs.get (.low d .W16)).rotateRight 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((dat.regs.get (.low d .W16)).rotateRight 1).msb != (dat.regs.get (.low d .W16)).msb⟩
        ((dat.regs.get (.low d .W16)).rotateRight 1)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror16_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W16 (.ror (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ o : Bool, P (succK16 k d dat ⟨((dat.regs.get (.low d .W16)).rotateRight n).msb,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((dat.regs.get (.low d .W16)).rotateRight n)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.rcl (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.rcl (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat ⟨(rclK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((rclK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).take 16).msb != (dat.regs.get (.low d
        .W16)).msb⟩ ((rclK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).take 16)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl16_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W16 (.rcl (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ o : Bool, P (succK16 k d dat ⟨(rclK16 dat.status.cf (dat.regs.get (.low d .W16)) n).msb,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((rclK16 dat.status.cf (dat.regs.get (.low d .W16)) n).take 16)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr16_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W16 (.rcr (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat dat.status (dat.regs.get (.low d .W16))) := by
  subst h0
  eff816
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr16_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W16 (.rcr (.reg (.low d .W16)) c)) dat).All P ↔
    P (succK16 k d dat ⟨(rcrK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((rcrK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).take 16).msb != (dat.regs.get (.low d
        .W16)).msb⟩ ((rcrK16 dat.status.cf (dat.regs.get (.low d .W16)) 1).take 16)) := by
  subst h1
  eff816
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr16_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W16 (.rcr (.reg (.low d .W16)) c)) dat).All P ↔
    ∀ o : Bool, P (succK16 k d dat ⟨(rcrK16 dat.status.cf (dat.regs.get (.low d .W16)) n).msb,
      dat.status.pf, dat.status.af, dat.status.zf,
      dat.status.sf, o⟩ ((rcrK16 dat.status.cf (dat.regs.get (.low d .W16)) n).take 16)) := by
  eff816
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken16

end KrakenRefinement.Sim.Rot816
