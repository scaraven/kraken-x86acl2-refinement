import KrakenRefinement.Sim.Forms.Rmw.ShiftK
import KrakenRefinement.Sim.Forms.Shift2.Enc

/-!
# Stage S4b: `shld`/`shrd` with a memory destination, Kraken side

* `shxdV l x y n`, `shxdCF l x n`: Kraken's value and CF of `shld` (`l`) or `shrd` on the
  destination `x`, the source `y` and the masked count `n` (transcribed from `Operation.interp`);
* `ShxdKOut l x y n st t v`: Kraken's outcomes (status `t`, stored value `v`) for a masked count
  `n ≤ w.bits`: `n = 0` keeps status and value; otherwise the value, CF and OF at count 1 as
  Kraken defines them, AF (and OF from count 2) any value. Kraken's `n > w.bits` branch (result
  and status undefined, only reachable at 16 bits) is not in this relation; `shxd_mem_all` is
  stated at widths 32 and 64, where the masked count is below the width;
* `shxd_mem_all`: Kraken's step of `shld`/`shrd [A], r, c` loads `w.bytes` bytes at
  `A = kA k regs b ix e` and, for every outcome `(t, v)`, sets the status `t` and stores `v` at the
  same `A`.
-/

open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Sim.Rmw

/-- Kraken's `shld` (`l`) / `shrd` value on destination `x`, source `y`, masked count `n`. -/
def shxdV {w : Width} (l : Bool) (x y : BitVec w.bits) (n : Nat) : BitVec w.bits :=
  if l then (((x.append y) <<< n).drop w.bits).setWidth _
  else (((y.append x) >>> n).take w.bits).setWidth _

/-- Kraken's CF of `shld` (`l`) / `shrd` at a masked count `n ≥ 1`. -/
def shxdCF {w : Width} (l : Bool) (x : BitVec w.bits) (n : Nat) : Bool :=
  if l then (x <<< (n - 1)).msb else x.getLsbD (n - 1)

/-- Kraken's outcomes `(t, v)` of `shld` (`l`) / `shrd` at a masked count `n ≤ w.bits`. -/
def ShxdKOut {w : Width} (l : Bool) (x y : BitVec w.bits) (n : Nat) (st t : StatusFlags)
    (v : BitVec w.bits) : Prop :=
  if n = 0 then t = st ∧ v = x else
  v = shxdV l x y n ∧ ∃ af of : Bool, (n = 1 → of = ((shxdV l x y n).msb != x.msb)) ∧
    t = .from_result (shxdV l x y n) ⟨shxdCF l x n, af, of⟩

section Kraken
variable [Host]

theorem shxd_mem_all (k : Nat) {w : Width} (hw : w = .W32 ∨ w = .W64) (l : Bool) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (r : Reg64) (c : ShiftCountExpr) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w
      (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r w) c)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ t v, ShxdKOut l (BitVec.ofInt w.bits (Int.ofBytes bs)) (dat.regs.get (.low r w))
        (c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w) dat.status t v →
        ({ dat with status := t }.store (kA k dat.regs b ix e) (w := w) v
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
