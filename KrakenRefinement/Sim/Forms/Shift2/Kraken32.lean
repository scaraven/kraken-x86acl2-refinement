import KrakenRefinement.Sim.Forms.Shift2.Shxd64

/-!
# Stage E3 (`S_shift2`): Kraken's 32-bit `sar`, `ror`, `rcl`, `rcr`, `shld`, `shrd`

Kraken's effect on the low half of register `d` (`succK32`: the successor writing the
zero-extended 32-bit `v`), for a masked count (5 bits) of 0, 1 and at least 2. Flags Kraken leaves
undefined are universally quantified. `rcl`/`rcr` rotate the 33-bit `CF ++ a` (`rclK32`,
`rcrK32`); `shld`/`shrd` take the high/low half of the 64-bit concatenation (`shldK32`, `shrdK32`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-- Kraken's `rcl` rotation at 32 bits. -/
abbrev rclK32 (cf : Bool) (a : BitVec 32) (n : Nat) : BitVec 33 :=
  (BitVec.ofBool cf ++ a).rotateLeft n

/-- Kraken's `rcr` rotation at 32 bits. -/
abbrev rcrK32 (cf : Bool) (a : BitVec 32) (n : Nat) : BitVec 33 :=
  (BitVec.ofBool cf ++ a).rotateRight n

/-- Kraken's `shld` value at 32 bits. -/
abbrev shldK32 (a b : BitVec 32) (n : Nat) : BitVec 32 := ((((a ++ b) <<< n).drop 32).setWidth 32)

/-- Kraken's `shrd` value at 32 bits. -/
abbrev shrdK32 (a b : BitVec 32) (n : Nat) : BitVec 32 := ((((b ++ a) >>> n).take 32).setWidth 32)

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W32 = n)

/-- The common unfolding of the 32-bit effects. -/
local macro "eff32" : tactic => `(tactic| (
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

include hn in
theorem sar32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.sar (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem sar32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.sar (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af : Bool, P (succK32 k d dat (.from_result ((dat.regs.get (.low d .W32)).sshiftRight 1)
      { cf := (dat.regs.get (.low d .W32)).getLsbD 0, af, of := false }) ((dat.regs.get (.low d
        .W32)).sshiftRight 1)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Nat.sub_self, BitVec.sshiftRight_zero]
  exact Iff.rfl

include hn in
theorem sar32_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W32 (.sar (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK32 k d dat (.from_result ((dat.regs.get (.low d .W32)).sshiftRight n)
      { cf := ((dat.regs.get (.low d .W32)).sshiftRight (n - 1)).getLsbD 0, af, of := o })
        ((dat.regs.get (.low d .W32)).sshiftRight n)) := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.ror (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.ror (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat ⟨((dat.regs.get (.low d .W32)).rotateRight 1).msb, dat.status.pf,
      dat.status.af,
      dat.status.zf, dat.status.sf, ((dat.regs.get (.low d .W32)).rotateRight 1).msb !=
        (dat.regs.get (.low d .W32)).msb⟩ ((dat.regs.get (.low d .W32)).rotateRight 1)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem ror32_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W32 (.ror (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ o : Bool, P (succK32 k d dat ⟨((dat.regs.get (.low d .W32)).rotateRight n).msb, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩ ((dat.regs.get (.low d .W32)).rotateRight n))
        := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.rcl (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.rcl (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat ⟨(rclK32 dat.status.cf (dat.regs.get (.low d .W32)) 1).msb, dat.status.pf,
      dat.status.af,
      dat.status.zf, dat.status.sf, ((rclK32 dat.status.cf (dat.regs.get (.low d .W32)) 1).take
        32).msb != (dat.regs.get (.low d .W32)).msb⟩ ((rclK32 dat.status.cf (dat.regs.get (.low d
        .W32)) 1).take 32)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcl32_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W32 (.rcl (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ o : Bool, P (succK32 k d dat ⟨(rclK32 dat.status.cf (dat.regs.get (.low d .W32)) n).msb,
      dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩ ((rclK32 dat.status.cf (dat.regs.get (.low d
        .W32)) n).take 32)) := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.rcr (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.rcr (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat ⟨(rcrK32 dat.status.cf (dat.regs.get (.low d .W32)) 1).msb, dat.status.pf,
      dat.status.af,
      dat.status.zf, dat.status.sf, ((rcrK32 dat.status.cf (dat.regs.get (.low d .W32)) 1).take
        32).msb != (dat.regs.get (.low d .W32)).msb⟩ ((rcrK32 dat.status.cf (dat.regs.get (.low d
        .W32)) 1).take 32)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rcr32_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W32 (.rcr (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ o : Bool, P (succK32 k d dat ⟨(rcrK32 dat.status.cf (dat.regs.get (.low d .W32)) n).msb,
      dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩ ((rcrK32 dat.status.cf (dat.regs.get (.low d
        .W32)) n).take 32)) := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shld32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shld32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    ∀ af : Bool, P (succK32 k d dat (.from_result (shldK32 (dat.regs.get (.low d .W32))
      (dat.regs.get (.low r .W32)) 1)
      { cf := (dat.regs.get (.low d .W32)).msb, af, of := (shldK32 (dat.regs.get (.low d .W32))
        (dat.regs.get (.low r .W32)) 1).msb != (dat.regs.get (.low d .W32)).msb }) (shldK32
        (dat.regs.get (.low d .W32)) (dat.regs.get (.low r .W32)) 1)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W32.bits) by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shld32_eff_ge2 (h2 : 2 ≤ n) (h32 : n < 32) :
    (instrEffect k (.regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    ∀ af o : Bool, P (succK32 k d dat (.from_result (shldK32 (dat.regs.get (.low d .W32))
      (dat.regs.get (.low r .W32)) n)
      { cf := ((dat.regs.get (.low d .W32)) <<< (n - 1)).msb, af, of := o }) (shldK32 (dat.regs.get
        (.low d .W32)) (dat.regs.get (.low r .W32)) n)) := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte, show ¬ (n > Width.W32.bits) from Nat.not_lt.mpr (Nat.le_of_lt
      h32)]
  exact Iff.rfl

include hn in
theorem shrd32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shrd32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    ∀ af : Bool, P (succK32 k d dat (.from_result (shrdK32 (dat.regs.get (.low d .W32))
      (dat.regs.get (.low r .W32)) 1)
      { cf := (dat.regs.get (.low d .W32)).getLsbD 0, af, of := (shrdK32 (dat.regs.get (.low d
        .W32)) (dat.regs.get (.low r .W32)) 1).msb != (dat.regs.get (.low d .W32)).msb }) (shrdK32
        (dat.regs.get (.low d .W32)) (dat.regs.get (.low r .W32)) 1)) := by
  subst h1
  eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W32.bits) by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shrd32_eff_ge2 (h2 : 2 ≤ n) (h32 : n < 32) :
    (instrEffect k (.regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) c)) dat).All P ↔
    ∀ af o : Bool, P (succK32 k d dat (.from_result (shrdK32 (dat.regs.get (.low d .W32))
      (dat.regs.get (.low r .W32)) n)
      { cf := (dat.regs.get (.low d .W32)).getLsbD (n - 1), af, of := o }) (shrdK32 (dat.regs.get
        (.low d .W32)) (dat.regs.get (.low r .W32)) n)) := by
  eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte, show ¬ (n > Width.W32.bits) from Nat.not_lt.mpr (Nat.le_of_lt
      h32)]
  exact Iff.rfl

end Kraken

end KrakenRefinement.Sim.Shift2
