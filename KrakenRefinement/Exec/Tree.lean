import Kraken.X64.OmniSemantics

/-!
# Leaves and failures of an `Effects` tree

`Effects.All post` (Kraken) is demonic: `undefined` is a `∀`, `require_*` passes through, and the
failure constructors `unimplemented`, `gp_unaligned`, `nonmem_load`, `nonmem_store` are `False`.
This file names the two kinds of outcome a resolution of the `undefined` choices can reach:

* `Leaf es x`: `.done x` is reachable in `es` by choosing values at `undefined` nodes;
* `Fails es`: a failure constructor is reachable in the same way.

`all_iff` shows `es.All post ↔ ¬ Fails es ∧ ∀ x, Leaf es x → post x`.

`TreeRel L t t'` says `t'` is `t` with each leaf `.done x` replaced by a tree related to `x` by
`L`, all other nodes kept (`TreeRel.leaf` and `TreeRel.fails` read off its leaves and failures).
It is the relation used to compare one instruction's semantics under two different
continuations (`Exec/Param.lean`).
-/

namespace KrakenRefinement.Exec

/-- `.done x` is reachable in `es` under some resolution of its `undefined` choices. -/
inductive Leaf : Effects → MachineState → Prop
  | done (x : MachineState) : Leaf (.done x) x
  | undefined {α : Type} [t : NondetSupportingType α] {cont : α → Effects} (v : α)
      {x : MachineState} : Leaf (cont v) x → Leaf (@Effects.undefined α t cont) x
  | read {sp} {ok : Unit → Effects} {x : MachineState} :
      Leaf (ok ()) x → Leaf (.require_read_access sp ok) x
  | write {sp} {ok : Unit → Effects} {x : MachineState} :
      Leaf (ok ()) x → Leaf (.require_write_access sp ok) x
  | exec {sp} {ok : Unit → Effects} {x : MachineState} :
      Leaf (ok ()) x → Leaf (.require_exec_access sp ok) x

/-- A failure constructor (`unimplemented`, `gp_unaligned`, `nonmem_load`, `nonmem_store`) is
reachable in `es` under some resolution of its `undefined` choices. -/
inductive Fails : Effects → Prop
  | unimplemented (msg : String) : Fails (.unimplemented msg)
  | gp_unaligned (addr : BitVec 64) (w : Nat) : Fails (.gp_unaligned addr w)
  | nonmem_load (dmem) (addr) (w) (ret) : Fails (.nonmem_load dmem addr w ret)
  | nonmem_store (dmem) (addr) {w : Width} (v : w.type) (ret) : Fails (.nonmem_store dmem addr v ret)
  | undefined {α : Type} [t : NondetSupportingType α] {cont : α → Effects} (v : α) :
      Fails (cont v) → Fails (@Effects.undefined α t cont)
  | read {sp} {ok : Unit → Effects} : Fails (ok ()) → Fails (.require_read_access sp ok)
  | write {sp} {ok : Unit → Effects} : Fails (ok ()) → Fails (.require_write_access sp ok)
  | exec {sp} {ok : Unit → Effects} : Fails (ok ()) → Fails (.require_exec_access sp ok)

/-- Every leaf of a tree satisfying `All post` satisfies `post`. -/
theorem Leaf.post {es : Effects} {x : MachineState} (h : Leaf es x) {post : MachineState → Prop}
    (ha : es.All post) : post x := by
  induction h with
  | done => exact ha
  | undefined v _ ih => exact ih (ha v)
  | read _ ih | write _ ih | exec _ ih => exact ih ha

/-- A tree satisfying `All post` has no reachable failure. -/
theorem Fails.not_all {es : Effects} (h : Fails es) (post : MachineState → Prop) :
    ¬ es.All post := by
  induction h with
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => exact id
  | undefined v _ ih => exact fun ha => ih (ha v)
  | read _ ih | write _ ih | exec _ ih => exact ih

/-- `All post` is exactly: no reachable failure, and `post` on every reachable leaf. -/
theorem all_iff (es : Effects) (post : MachineState → Prop) :
    es.All post ↔ ¬ Fails es ∧ ∀ x, Leaf es x → post x := by
  refine ⟨fun ha => ⟨fun hf => hf.not_all post ha, fun x hl => hl.post ha⟩, ?_⟩
  induction es with
  | done a => exact fun h => h.2 a (.done a)
  | unimplemented m => exact fun h => h.1 (.unimplemented m)
  | gp_unaligned a w => exact fun h => h.1 (.gp_unaligned a w)
  | nonmem_load d a w r => exact fun h => h.1 (.nonmem_load d a w r)
  | nonmem_store d a v r => exact fun h => h.1 (.nonmem_store d a v r)
  | undefined cont ih =>
    exact fun h v => ih v ⟨fun hf => h.1 (.undefined v hf), fun x hl => h.2 x (.undefined v hl)⟩
  | require_read_access sp ok ih =>
    exact fun h => ih () ⟨fun hf => h.1 (.read hf), fun x hl => h.2 x (.read hl)⟩
  | require_write_access sp ok ih =>
    exact fun h => ih () ⟨fun hf => h.1 (.write hf), fun x hl => h.2 x (.write hl)⟩
  | require_exec_access sp ok ih =>
    exact fun h => ih () ⟨fun hf => h.1 (.exec hf), fun x hl => h.2 x (.exec hl)⟩

/-- `t'` is `t` with every leaf `.done x` replaced by some `u` with `L x u`; every other node of
`t` is kept, with related subtrees. -/
inductive TreeRel (L : MachineState → Effects → Prop) : Effects → Effects → Prop
  | done {x : MachineState} {u : Effects} : L x u → TreeRel L (.done x) u
  | unimplemented (msg : String) : TreeRel L (.unimplemented msg) (.unimplemented msg)
  | gp_unaligned (addr : BitVec 64) (w : Nat) : TreeRel L (.gp_unaligned addr w) (.gp_unaligned addr w)
  | nonmem_load {dmem addr} {w : Width} {r₁ r₂ : w.type → DataMem → Effects} :
      (∀ v m, TreeRel L (r₁ v m) (r₂ v m)) →
      TreeRel L (.nonmem_load dmem addr w r₁) (.nonmem_load dmem addr w r₂)
  | nonmem_store {dmem addr} {w : Width} {v : w.type} {r₁ r₂ : DataMem → Effects} :
      (∀ m, TreeRel L (r₁ m) (r₂ m)) →
      TreeRel L (.nonmem_store dmem addr v r₁) (.nonmem_store dmem addr v r₂)
  | undefined {α : Type} [t : NondetSupportingType α] {c₁ c₂ : α → Effects} :
      (∀ v, TreeRel L (c₁ v) (c₂ v)) →
      TreeRel L (@Effects.undefined α t c₁) (@Effects.undefined α t c₂)
  | read {sp} {o₁ o₂ : Unit → Effects} :
      TreeRel L (o₁ ()) (o₂ ()) → TreeRel L (.require_read_access sp o₁) (.require_read_access sp o₂)
  | write {sp} {o₁ o₂ : Unit → Effects} :
      TreeRel L (o₁ ()) (o₂ ()) →
      TreeRel L (.require_write_access sp o₁) (.require_write_access sp o₂)
  | exec {sp} {o₁ o₂ : Unit → Effects} :
      TreeRel L (o₁ ()) (o₂ ()) → TreeRel L (.require_exec_access sp o₁) (.require_exec_access sp o₂)

/-- A leaf of `t'` is a leaf of the tree `u` substituted for some leaf `y` of `t`. -/
theorem TreeRel.leaf {L : MachineState → Effects → Prop} {t t' : Effects} (h : TreeRel L t t')
    {x : MachineState} (hx : Leaf t' x) : ∃ y u, Leaf t y ∧ L y u ∧ Leaf u x := by
  induction h with
  | done hL => exact ⟨_, _, .done _, hL, hx⟩
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => cases hx
  | undefined _ ih =>
    cases hx with
    | undefined v hv =>
      obtain ⟨y, u, h1, h2, h3⟩ := ih v hv
      exact ⟨y, u, .undefined v h1, h2, h3⟩
  | read _ ih =>
    cases hx with
    | read hv => obtain ⟨y, u, h1, h2, h3⟩ := ih hv; exact ⟨y, u, .read h1, h2, h3⟩
  | write _ ih =>
    cases hx with
    | write hv => obtain ⟨y, u, h1, h2, h3⟩ := ih hv; exact ⟨y, u, .write h1, h2, h3⟩
  | exec _ ih =>
    cases hx with
    | exec hv => obtain ⟨y, u, h1, h2, h3⟩ := ih hv; exact ⟨y, u, .exec h1, h2, h3⟩

/-- A failure of `t'` is a failure of `t`, or a failure of the tree substituted for a leaf. -/
theorem TreeRel.fails {L : MachineState → Effects → Prop} {t t' : Effects} (h : TreeRel L t t')
    (hf : Fails t') : Fails t ∨ ∃ y u, Leaf t y ∧ L y u ∧ Fails u := by
  induction h with
  | done hL => exact .inr ⟨_, _, .done _, hL, hf⟩
  | unimplemented => exact .inl (.unimplemented _)
  | gp_unaligned => exact .inl (.gp_unaligned _ _)
  | nonmem_load => exact .inl (.nonmem_load _ _ _ _)
  | nonmem_store => exact .inl (.nonmem_store _ _ _ _)
  | undefined _ ih =>
    cases hf with
    | undefined v hv =>
      rcases ih v hv with h | ⟨y, u, h1, h2, h3⟩
      · exact .inl (.undefined v h)
      · exact .inr ⟨y, u, .undefined v h1, h2, h3⟩
  | read _ ih =>
    cases hf with
    | read hv =>
      rcases ih hv with h | ⟨y, u, h1, h2, h3⟩
      · exact .inl (.read h)
      · exact .inr ⟨y, u, .read h1, h2, h3⟩
  | write _ ih =>
    cases hf with
    | write hv =>
      rcases ih hv with h | ⟨y, u, h1, h2, h3⟩
      · exact .inl (.write h)
      · exact .inr ⟨y, u, .write h1, h2, h3⟩
  | exec _ ih =>
    cases hf with
    | exec hv =>
      rcases ih hv with h | ⟨y, u, h1, h2, h3⟩
      · exact .inl (.exec h)
      · exact .inr ⟨y, u, .exec h1, h2, h3⟩

end KrakenRefinement.Exec
