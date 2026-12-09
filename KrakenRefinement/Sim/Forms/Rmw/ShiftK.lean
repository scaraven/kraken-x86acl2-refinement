import KrakenRefinement.Sim.Forms.Rmw.UnaryK

/-!
# Stage S4: group 2 (`rol ror rcl rcr shl shr sar`) with a memory operand, Kraken side

* `SOp`: the seven group-2 operations, with Kraken's constructor `SOp.mk` and the ModRM digit;
* `SOp.KOut o x n st t v`: Kraken's outcomes of `o` on the loaded value `x` with masked count `n`
  and status `st`: the new status `t` and the stored value `v`, transcribed from
  `Operation.interp` (`count = 0`: status and value unchanged; otherwise the value, the flags
  Kraken defines and any value for the flags it leaves undefined);
* `sop_mem_all`: Kraken's step of `o [A], c` loads `w.bytes` bytes at `A = kA k regs b ix e` and,
  for every outcome `(t, v)`, sets the status `t` and stores `v` at the same `A`.
-/

open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The group-2 shift and rotate operations. -/
inductive SOp | rol | ror | rcl | rcr | shl | shr | sar
  deriving DecidableEq, Repr

/-- Kraken's operation. -/
def SOp.mk {w : Width} : SOp → RegOrMem w → ShiftCountExpr → Operation w
  | .rol, d, c => .rol d c
  | .ror, d, c => .ror d c
  | .rcl, d, c => .rcl d c
  | .rcr, d, c => .rcr d c
  | .shl, d, c => .shl d c
  | .shr, d, c => .shr d c
  | .sar, d, c => .sar d c

/-- The ModRM `reg` digit (and the encoder's `shiftOp` digit). -/
def SOp.digit : SOp → Nat
  | .rol => 0 | .ror => 1 | .rcl => 2 | .rcr => 3 | .shl => 4 | .shr => 5 | .sar => 7

/-- Kraken's outcomes `(t, v)` (status, stored value) of `o` on `x` with masked count `n` and
status `st`, as `Operation.interp` defines them. -/
def SOp.KOut {w : Width} (o : SOp) (x : BitVec w.bits) (n : Nat) (st t : StatusFlags)
    (v : BitVec w.bits) : Prop :=
  if n = 0 then t = st ∧ v = x else
  match o with
  | .shl => v = x <<< n ∧ ∃ af cf of : Bool, (n < w.bits → cf = (x <<< (n - 1)).msb) ∧
      (n = 1 → of = ((x <<< n).msb != x.msb)) ∧ t = .from_result (x <<< n) ⟨cf, af, of⟩
  | .shr => v = x.ushiftRight n ∧ ∃ af cf of : Bool, (n < w.bits → cf = x.getLsbD (n - 1)) ∧
      (n = 1 → of = x.msb) ∧ t = .from_result (x.ushiftRight n) ⟨cf, af, of⟩
  | .sar => v = x.sshiftRight n ∧ ∃ af of : Bool, (n = 1 → of = false) ∧
      t = .from_result (x.sshiftRight n) ⟨(x.sshiftRight (n - 1)).getLsbD 0, af, of⟩
  | .rol => v = x.rotateLeft n ∧ ∃ of : Bool, (n = 1 → of = ((x.rotateLeft n).msb != x.msb)) ∧
      t = { st with cf := (x.rotateLeft n).getLsbD 0, of }
  | .ror => v = x.rotateRight n ∧ ∃ of : Bool, (n = 1 → of = ((x.rotateRight n).msb != x.msb)) ∧
      t = { st with cf := (x.rotateRight n).msb, of }
  | .rcl => v = ((BitVec.ofBool st.cf ++ x).rotateLeft n).take w.bits ∧ ∃ of : Bool,
      (n = 1 → of = ((((BitVec.ofBool st.cf ++ x).rotateLeft n).take w.bits).msb != x.msb)) ∧
      t = { st with cf := ((BitVec.ofBool st.cf ++ x).rotateLeft n).msb, of }
  | .rcr => v = ((BitVec.ofBool st.cf ++ x).rotateRight n).take w.bits ∧ ∃ of : Bool,
      (n = 1 → of = ((((BitVec.ofBool st.cf ++ x).rotateRight n).take w.bits).msb != x.msb)) ∧
      t = { st with cf := ((BitVec.ofBool st.cf ++ x).rotateRight n).msb, of }

section Kraken
variable [Host]

theorem sop_mem_all (k : Nat) {w : Width} (o : SOp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (c : ShiftCountExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ t v, o.KOut (BitVec.ofInt w.bits (Int.ofBytes bs))
        (c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w) dat.status t v →
        ({ dat with status := t }.store (kA k dat.regs b ix e) (w := w) v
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

end Kraken

end KrakenRefinement.Sim.Rmw
