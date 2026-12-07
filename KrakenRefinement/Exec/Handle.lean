import KrakenRefinement.Exec.Mirror
import KrakenRefinement.Exec.Tree

/-!
# Leaf soundness of the effect handlers

`handleEffectsT ρ k es` (mirror of `eval`'s `handleEffects`) follows ONE path of `es`: the one
that resolves every `undefined` with `ρ`. `evalEffectsT h u es` (mirror of the fuzz runner's
`evalEffects`) does the same with `t.from_hash h`. For every resolver:

* an `.ok x` (resp. `some (d, _)`) result is a reachable leaf `x` (resp. one with data `d`);
* an `.error` (resp. `none`) result is a reachable failure, so `es.All post` is `False`;
* hence `es.All post` forces the handler to reach a leaf satisfying `post`.

The handlers never fail on an `undefined` node: they always resolve it, so their failures are
exactly the four failure constructors, the ones where `Effects.All` is `False`.
-/

namespace KrakenRefinement.Exec

/-! ## `handleEffectsT` -/

/-- `handleEffectsT` with continuation `k` is the resolved path followed by `k`. -/
theorem handleEffectsT_eq_bind (ρ : Resolver) (k : MachineState → Except String MachineState)
    (es : Effects) : handleEffectsT ρ k es = (handleEffectsT ρ .ok es).bind k := by
  induction es with
  | undefined cont ih => exact ih _
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih ()
  | _ => rfl

/-- An `.ok x` result of `handleEffectsT` is a reachable leaf of the tree. -/
theorem leaf_of_handleEffectsT {ρ : Resolver} {es : Effects} {x : MachineState}
    (h : handleEffectsT ρ .ok es = .ok x) : Leaf es x := by
  induction es with
  | done a => cases h; exact .done _
  | undefined cont ih => exact .undefined _ (ih _ h)
  | require_read_access _ _ ih => exact .read (ih () h)
  | require_write_access _ _ ih => exact .write (ih () h)
  | require_exec_access _ _ ih => exact .exec (ih () h)
  | _ => cases h

/-- An `.error` result of `handleEffectsT` is a reachable failure of the tree. -/
theorem fails_of_handleEffectsT {ρ : Resolver} {es : Effects} {msg : String}
    (h : handleEffectsT ρ .ok es = .error msg) : Fails es := by
  induction es with
  | done a => cases h
  | unimplemented m => exact .unimplemented m
  | gp_unaligned a w => exact .gp_unaligned a w
  | nonmem_load d a w r => exact .nonmem_load d a w r
  | nonmem_store d a v r => exact .nonmem_store d a v r
  | undefined cont ih => exact .undefined _ (ih _ h)
  | require_read_access _ _ ih => exact .read (ih () h)
  | require_write_access _ _ ih => exact .write (ih () h)
  | require_exec_access _ _ ih => exact .exec (ih () h)

/-- **Leaf soundness of `handleEffectsT`**: for every resolver, `es.All post` makes the handler
reach a leaf `x` with `post x`, and then continue with `k x`; it never stops with an error. -/
theorem handleEffectsT_of_all (ρ : Resolver) (k : MachineState → Except String MachineState)
    {es : Effects} {post : MachineState → Prop} (h : es.All post) :
    ∃ x, post x ∧ handleEffectsT ρ .ok es = .ok x ∧ handleEffectsT ρ k es = k x := by
  rw [handleEffectsT_eq_bind ρ k]
  cases hr : handleEffectsT ρ .ok es with
  | error msg => exact absurd h ((fails_of_handleEffectsT hr).not_all post)
  | ok x => exact ⟨x, (leaf_of_handleEffectsT hr).post h, rfl, rfl⟩

/-- Contrapositive form: an error of the resolved path refutes `es.All post` for every `post`. -/
theorem not_all_of_handleEffectsT_error {ρ : Resolver} {es : Effects} {msg : String}
    (h : handleEffectsT ρ .ok es = .error msg) (post : MachineState → Prop) : ¬ es.All post :=
  (fails_of_handleEffectsT h).not_all post

/-! ## `evalEffectsT` -/

/-- A `some (d, b)` result of `evalEffectsT` is the data of a reachable leaf. -/
theorem leaf_of_evalEffectsT {h : UInt64} {u : Bool} {es : Effects} {d : MachineData} {b : Bool}
    (he : evalEffectsT h u es = some (d, b)) : ∃ x, Leaf es x ∧ x.data = d := by
  induction es generalizing u with
  | done a =>
    simp only [evalEffectsT, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨a, .done a, he.1⟩
  | undefined cont ih =>
    obtain ⟨x, hx, rfl⟩ := ih _ he
    exact ⟨x, .undefined _ hx, rfl⟩
  | require_read_access _ _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih () he
    exact ⟨x, .read hx, rfl⟩
  | require_write_access _ _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih () he
    exact ⟨x, .write hx, rfl⟩
  | require_exec_access _ _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih () he
    exact ⟨x, .exec hx, rfl⟩
  | _ => simp [evalEffectsT] at he

/-- A `none` result of `evalEffectsT` is a reachable failure. -/
theorem fails_of_evalEffectsT {h : UInt64} {u : Bool} {es : Effects}
    (he : evalEffectsT h u es = none) : Fails es := by
  induction es generalizing u with
  | done a => simp [evalEffectsT] at he
  | unimplemented m => exact .unimplemented m
  | gp_unaligned a w => exact .gp_unaligned a w
  | nonmem_load d a w r => exact .nonmem_load d a w r
  | nonmem_store d a v r => exact .nonmem_store d a v r
  | undefined cont ih => exact .undefined _ (ih _ he)
  | require_read_access _ _ ih => exact .read (ih () he)
  | require_write_access _ _ ih => exact .write (ih () he)
  | require_exec_access _ _ ih => exact .exec (ih () he)

/-- **Leaf soundness of `evalEffectsT`**: for every hash `h`, `es.All post` makes it return the
data of a leaf satisfying `post`. -/
theorem evalEffectsT_of_all (h : UInt64) (u : Bool) {es : Effects} {post : MachineState → Prop}
    (ha : es.All post) : ∃ x b, post x ∧ Leaf es x ∧ evalEffectsT h u es = some (x.data, b) := by
  induction es generalizing u with
  | done a => exact ⟨a, u, ha, .done a, rfl⟩
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => exact ha.elim
  | undefined cont ih =>
    obtain ⟨x, b, hp, hl, he⟩ := ih _ true (ha _)
    exact ⟨x, b, hp, .undefined _ hl, he⟩
  | require_read_access _ _ ih =>
    obtain ⟨x, b, hp, hl, he⟩ := ih () u ha
    exact ⟨x, b, hp, .read hl, he⟩
  | require_write_access _ _ ih =>
    obtain ⟨x, b, hp, hl, he⟩ := ih () u ha
    exact ⟨x, b, hp, .write hl, he⟩
  | require_exec_access _ _ ih =>
    obtain ⟨x, b, hp, hl, he⟩ := ih () u ha
    exact ⟨x, b, hp, .exec hl, he⟩

/-- Once `sawUndef` is `true` it stays `true`. -/
theorem evalEffectsT_true_ne {h : UInt64} {d : MachineData} (es : Effects) :
    evalEffectsT h true es ≠ some (d, false) := by
  induction es with
  | done a => simp [evalEffectsT]
  | undefined c ih => exact ih _
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih ()
  | _ => simp [evalEffectsT]

/-- What the fuzzer's determinism check relies on: a run that met no `undefined`
(`sawUndef = false` at the end) gives the same result for every hash. -/
theorem evalEffectsT_hash_indep {h : UInt64} {u : Bool} {es : Effects} {d : MachineData}
    (he : evalEffectsT h u es = some (d, false)) (h' : UInt64) :
    evalEffectsT h' u es = some (d, false) := by
  induction es generalizing u with
  | done a => exact he
  | undefined cont => exact absurd he (evalEffectsT_true_ne _)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () he
  | _ => simp [evalEffectsT] at he

end KrakenRefinement.Exec
