import KrakenRefinement.Statement.Defs

/-!
# Running model actions on a symbolic state (DESIGN §6.3, strategy point 3)

`SailM` is `EStateM (Sail.Error exception) XState`. The lemmas here turn `(m >>= f).run σ` into a
`match` on `m.run σ`, and give the result of every primitive the model steps use: `pure`, `get`,
`readReg` (from a lookup hypothesis), `writeReg` (an `insert`), `assert true`. Proofs of model
steps rewrite with these and never unfold `EStateM` themselves.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Model

/-- Register lookups after an `insert`, for concrete register constructors. -/
theorem get?_insert_ne {m : Std.ExtDHashMap Register RegisterType} {k a : Register}
    {v : RegisterType k} (h : k ≠ a) : (m.insert k v).get? a = m.get? a := by
  rw [Std.ExtDHashMap.get?_insert]; simp [h]

theorem get?_insert_self' {m : Std.ExtDHashMap Register RegisterType} {k : Register}
    {v : RegisterType k} : (m.insert k v).get? k = some v :=
  Std.ExtDHashMap.get?_insert_self

theorem mem_getElem?_insert_ne {m : Std.ExtHashMap Nat (BitVec 8)} {k a : Nat} {v : BitVec 8}
    (h : k ≠ a) : (m.insert k v)[a]? = m[a]? := by
  rw [Std.ExtHashMap.getElem?_insert]; simp [h]

theorem insert_insert_same {m : Std.ExtDHashMap Register RegisterType} {k : Register}
    {v v' : RegisterType k} : (m.insert k v).insert k v' = m.insert k v' := by
  apply Std.ExtDHashMap.ext_get?
  intro a
  by_cases h : k = a
  · subst h; simp
  · simp [get?_insert_ne h]

variable [SailChoice]

/-- The result type of one model action. -/
abbrev XResult (α : Type) := EStateM.Result (Sail.Error exception) XState α

theorem run_bind {α β} (x : SailM α) (f : α → SailM β) (σ : XState) :
    (x >>= f).run σ = match x.run σ with
      | .ok a s => (f a).run s
      | .error e s => .error e s := by
  unfold EStateM.run; show EStateM.bind x f σ = _; unfold EStateM.bind; cases x σ <;> rfl

/-- `run_bind` when the first action is known to succeed. -/
theorem run_bind_ok {α β} {x : SailM α} {f : α → SailM β} {σ σ' : XState} {a : α}
    (h : x.run σ = .ok a σ') : (x >>= f).run σ = (f a).run σ' := by
  rw [run_bind, h]

theorem run_pure {α} (a : α) (σ : XState) : (pure a : SailM α).run σ = .ok a σ := rfl

theorem run_get (σ : XState) : (get : SailM XState).run σ = .ok σ σ := rfl

theorem run_modify (f : XState → XState) (σ : XState) :
    (modify f : SailM PUnit).run σ = .ok ⟨⟩ (f σ) := rfl

theorem run_ite {α} (c : Prop) [Decidable c] (a b : SailM α) (σ : XState) :
    (if c then a else b).run σ = if c then a.run σ else b.run σ := by
  split <;> rfl

theorem readReg_run {r : Register} {v : RegisterType r} {σ : XState}
    (h : σ.regs.get? r = some v) : (PreSail.readReg r : SailM _).run σ = .ok v σ := by
  simp only [PreSail.readReg, run_bind, run_get, h]; rfl

theorem readReg_run' (r : Register) (σ : XState) :
    (PreSail.readReg r : SailM _).run σ =
      match σ.regs.get? r with | some v => .ok v σ | none => .error .Unreachable σ := by
  simp only [PreSail.readReg, run_bind, run_get]
  cases σ.regs.get? r <;> rfl

theorem writeReg_run (r : Register) (v : RegisterType r) (σ : XState) :
    (PreSail.writeReg r v : SailM _).run σ = .ok ⟨⟩ { σ with regs := σ.regs.insert r v } := rfl

theorem assert_true_run (s : String) (σ : XState) :
    (PreSail.assert true s : SailM Unit).run σ = .ok () σ := rfl

theorem run_map {α β : Type} (g : α → β) (x : SailM α) (σ : XState) :
    (g <$> x).run σ = match x.run σ with
      | .ok v s => .ok (g v) s
      | .error e s => .error e s := by
  show EStateM.map g x σ = _
  unfold EStateM.map EStateM.run; cases x σ <;> rfl

end KrakenRefinement.Model
