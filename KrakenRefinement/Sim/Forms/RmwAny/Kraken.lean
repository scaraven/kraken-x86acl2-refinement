import KrakenRefinement.Sim.Forms.Rmw.ShxdK
import KrakenRefinement.Sim.Forms.Rmw.CarryOp
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage T5: Kraken's side of the read-modify-write forms at any address-size-64 operand

The lemmas of `Sim/Forms/Rmw/{Kraken,CarryOp,UnaryK,ShiftK,ShxdK}.lean` (`bop_mr_all` …
`shxd_mem_all`) with the memory operand `⟨some (.reg b), ix, e⟩` replaced by any `mA : AddrExpr`
and Kraken's address `kA k regs b ix e` by `kAny k regs mA` (S7's `krAddrAny` over directive
`k`). The proofs are the same: Kraken computes the address of the load and of the store from the
same registers, which the operation does not change before the store, so both are `kAny`.
-/

open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

section Kraken
variable [Host]

/-- Kraken's address of any operand `mA` at directive `k` (address size 64). -/
def kAny (k : Nat) (regs : Reg64s) (mA : AddrExpr) : BitVec 64 :=
  krAddrAny regs mA ⟨Host.addrOf k, nxt k⟩

theorem kAny_reg (k : Nat) (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    kAny k regs ⟨some (.reg b), ix, e⟩ = kA k regs b ix e := rfl

theorem bop_mr_any (k : Nat) {w : Width} (o : BOp) (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem mA)
      (.regOrMem (.reg r)))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      ∀ af, (memNext k o (kAny k dat.regs mA) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) af dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

theorem bop_mi_any (k : Nat) {w : Width} (o : BOp) (mA : AddrExpr) (c : ConstExpr) (dat :
    MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem mA) (.imm c))) dat).All
      P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      ∀ af, (memNext k o (kAny k dat.regs mA) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (immW k w c) af dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

theorem bop_rm_any (k : Nat) {w : Width} (o : BOp) (d : Reg w) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.reg d) (.regOrMem (.mem mA))))
      dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      ∀ af, P (bopNext k o d (BitVec.ofInt w.bits (Int.ofBytes bs)) af dat) := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

theorem cop_mr_any (k : Nat) {w : Width} (o : COp) (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem mA)
      (.regOrMem (.reg r)))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      (memNextC k o (kAny k dat.regs mA) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) dat.status.cf dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem cop_mi_any (k : Nat) {w : Width} (o : COp) (mA : AddrExpr) (c : ConstExpr) (dat :
    MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem mA) (.imm c))) dat).All
      P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      (memNextC k o (kAny k dat.regs mA) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (immW k w c) dat.status.cf dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem cop_rm_any (k : Nat) {w : Width} (o : COp) (d : Reg w) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.reg d) (.regOrMem (.mem mA))))
      dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      P (copNextR k o d (BitVec.ofInt w.bits (Int.ofBytes bs)) dat) := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem uop_mem_any (k : Nat) {w : Width} (u : UOp) (mA : AddrExpr) (dat : MachineData) (P :
    MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (u.mk (.mem mA))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      (memNextU k u (kAny k dat.regs mA) (BitVec.ofInt w.bits (Int.ofBytes bs)) dat).All P := by
  cases u
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, UOp.mk, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem sop_mem_any (k : Nat) {w : Width} (o : SOp) (mA : AddrExpr) (c : ShiftCountExpr) (dat :
    MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem mA) c)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      ∀ t v, o.KOut (BitVec.ofInt w.bits (Int.ofBytes bs))
        (c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w) dat.status t v →
        ({ dat with status := t }.store (kAny k dat.regs mA) (w := w) v
          fun d' => .done ⟨d', nxt k⟩).All P := by
  replace h := instrEffect_op h
  cases o
  all_goals
    simp only [Operation.interp, SOp.mk, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun t v hK => ?_⟩
    simp only [SOp.KOut] at hK
    generalize BitVec.ofInt w.bits (Int.ofBytes bs) = x at h hK
    generalize c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w = n at h hK
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨rfl, rfl⟩ := hK
      simp only [beq_self_eq_true, ↓reduceIte, MachineData.set] at h
      exact h
    simp only [h0, ↓reduceIte] at hK
    simp only [show (n == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte,
      MachineData.set] at h
  · obtain ⟨rfl, of, hof, rfl⟩ := hK
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of
  · obtain ⟨rfl, of, hof, rfl⟩ := hK
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of
  · obtain ⟨rfl, of, hof, rfl⟩ := hK
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of
  · obtain ⟨rfl, of, hof, rfl⟩ := hK
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of
  · obtain ⟨rfl, af, cf, of, hcf, hof, rfl⟩ := hK
    simp only [Effects.All] at h
    replace h := h af
    by_cases hb : n < w.bits
    · simp only [hb, ↓reduceIte] at h
      rw [hcf hb]
      by_cases h1 : n = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rw [hof rfl]; exact h
      · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
          Effects.All] at h
        exact h of
    · simp only [hb, ↓reduceIte, Effects.All] at h
      replace h := h cf
      by_cases h1 : n = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rw [hof rfl]; exact h
      · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
          Effects.All] at h
        exact h of
  · obtain ⟨rfl, af, cf, of, hcf, hof, rfl⟩ := hK
    simp only [Effects.All] at h
    replace h := h af
    by_cases hb : n < w.bits
    · simp only [hb, ↓reduceIte] at h
      rw [hcf hb]
      by_cases h1 : n = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rw [hof rfl]; exact h
      · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
          Effects.All] at h
        exact h of
    · simp only [hb, ↓reduceIte, Effects.All] at h
      replace h := h cf
      by_cases h1 : n = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rw [hof rfl]; exact h
      · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
          Effects.All] at h
        exact h of
  · obtain ⟨rfl, af, of, hof, rfl⟩ := hK
    simp only [Effects.All] at h
    replace h := h af
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of

theorem shxd_mem_any (k : Nat) {w : Width} (hw : w = .W32 ∨ w = .W64) (l : Bool) (mA : AddrExpr) (r
    : Reg64) (c : ShiftCountExpr) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w
      (shxdOperation l (.mem mA) (.low r w) c)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kAny k dat.regs mA) w.bytes = some bs ∧
      ∀ t v, ShxdKOut l (BitVec.ofInt w.bits (Int.ofBytes bs)) (dat.regs.get (.low r w))
        (c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w) dat.status t v →
        ({ dat with status := t }.store (kAny k dat.regs mA) (w := w) v
          fun d' => .done ⟨d', nxt k⟩).All P := by
  have hlt : c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w < w.bits := by
    rcases hw with rfl | rfl <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  replace h := instrEffect_op h
  cases l
  all_goals
    simp only [Operation.interp, shxdOperation, Bool.false_eq_true, ↓reduceIte, RegOrMem.interp,
      Reg.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun t v hK => ?_⟩
    simp only [ShxdKOut, shxdV, shxdCF, Bool.false_eq_true, ↓reduceIte] at hK
    generalize BitVec.ofInt w.bits (Int.ofBytes bs) = x at h hK
    generalize c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w = n at h hK hlt
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨rfl, rfl⟩ := hK
      simp only [beq_self_eq_true, ↓reduceIte, MachineData.set] at h
      exact h
    simp only [h0, ↓reduceIte] at hK
    obtain ⟨rfl, af, of, hof, rfl⟩ := hK
    simp only [show (n == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte,
      show ¬ (n > w.bits) by omega, MachineData.set, Effects.All] at h
    replace h := h af
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of

end Kraken

end KrakenRefinement.Sim.Rmw
