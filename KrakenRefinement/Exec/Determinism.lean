import KrakenRefinement.Exec.Eval

/-!
# Runs that resolve no `undefined` pin down `step1`

In an `Effects` tree, only `undefined` branches. `require_*` has a `Unit` continuation, and
`nonmem_*` are failures with no leaf. So a tree in which the resolved path meets no `undefined`
has exactly one path. The fuzz runner reports this case as `sawUndef = false`.

* `evalEffectsT_unique`: if `evalEffectsT h false es = some (d, false)`, then every leaf of `es`
  has data `d` and `es` has no reachable failure.
* `fuzzStep_unique`: if the runner's per-directive step on `Host.exe` returns `some (d', false)`,
  then `step1` from `⟨d, addrOf k⟩` holds for `Q` exactly when `Q ⟨d', addrOf k + size⟩` holds.
  A hardware result that differs from `d'` is therefore one that `step1` does not allow.
-/

namespace KrakenRefinement.Exec

/-! ## Load-bearing lemmas -/

/-- A run of `evalEffectsT` that starts and ends with `sawUndef = false` traversed the only path of
the tree: every leaf has the returned data, and no failure is reachable. -/
theorem evalEffectsT_unique {h : UInt64} {es : Effects} {d : MachineData}
    (he : evalEffectsT h false es = some (d, false)) :
    (∀ x, Leaf es x → x.data = d) ∧ ¬ Fails es := by
  induction es with
  | done a =>
    simp only [evalEffectsT, Option.some.injEq, Prod.mk.injEq] at he
    refine ⟨fun x hx => ?_, fun hf => by cases hf⟩
    cases hx
    exact he.1
  | undefined cont _ => exact absurd he (evalEffectsT_true_ne _)
  | require_read_access _ _ ih =>
    obtain ⟨h1, h2⟩ := ih () he
    exact ⟨fun x hx => by cases hx with | read hx => exact h1 x hx,
      fun hf => by cases hf with | read hf => exact h2 hf⟩
  | require_write_access _ _ ih =>
    obtain ⟨h1, h2⟩ := ih () he
    exact ⟨fun x hx => by cases hx with | write hx => exact h1 x hx,
      fun hf => by cases hf with | write hf => exact h2 hf⟩
  | require_exec_access _ _ ih =>
    obtain ⟨h1, h2⟩ := ih () he
    exact ⟨fun x hx => by cases hx with | exec hx => exact h1 x hx,
      fun hf => by cases hf with | exec hf => exact h2 hf⟩
  | _ => simp [evalEffectsT] at he

/-! ## Proof helpers -/

/-- Each leaf `y` of `t` is replaced in `t'` by a related `u` whose leaves and failures are
leaves and failures of `t'`. -/
private theorem TreeRel.aux_leaf_subst {L : MachineState → Effects → Prop} {t t' : Effects}
    (h : TreeRel L t t') {y : MachineState} (hy : Leaf t y) :
    ∃ u, L y u ∧ (∀ x, Leaf u x → Leaf t' x) ∧ (Fails u → Fails t') := by
  induction h with
  | done hL => cases hy; exact ⟨_, hL, fun _ hx => hx, id⟩
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => cases hy
  | undefined _ ih =>
    cases hy with
    | undefined v hv =>
      obtain ⟨u, hu, h1, h2⟩ := ih v hv
      exact ⟨u, hu, fun x hx => .undefined v (h1 x hx), fun hf => .undefined v (h2 hf)⟩
  | read _ ih =>
    cases hy with
    | read hv =>
      obtain ⟨u, hu, h1, h2⟩ := ih hv
      exact ⟨u, hu, fun x hx => .read (h1 x hx), fun hf => .read (h2 hf)⟩
  | write _ ih =>
    cases hy with
    | write hv =>
      obtain ⟨u, hu, h1, h2⟩ := ih hv
      exact ⟨u, hu, fun x hx => .write (h1 x hx), fun hf => .write (h2 hf)⟩
  | exec _ ih =>
    cases hy with
    | exec hv =>
      obtain ⟨u, hu, h1, h2⟩ := ih hv
      exact ⟨u, hu, fun x hx => .exec (h1 x hx), fun hf => .exec (h2 hf)⟩

/-- A failure of `t` is kept in `t'`. -/
private theorem TreeRel.aux_fails {L : MachineState → Effects → Prop} {t t' : Effects}
    (h : TreeRel L t t') (hf : Fails t) : Fails t' := by
  induction h with
  | done => cases hf
  | unimplemented => exact .unimplemented _
  | gp_unaligned => exact .gp_unaligned _ _
  | nonmem_load => exact .nonmem_load _ _ _ _
  | nonmem_store => exact .nonmem_store _ _ _ _
  | undefined _ ih => cases hf with | undefined v hv => exact .undefined v (ih v hv)
  | read _ ih => cases hf with | read hv => exact .read (ih hv)
  | write _ ih => cases hf with | write hv => exact .write (ih hv)
  | exec _ ih => cases hf with | exec hv => exact .exec (ih hv)

/-! ## The fuzz runner's step, without `undefined` -/

section Host
variable [Host]

/-- **A fuzz step that met no `undefined` determines `step1`.** If the runner's per-directive
step (`fuzzConfig.parseSteps`, `KrakenRunnerX64.lean`) at index `k` returns `some (d', false)`,
then `step1 Host.exe Host.gotSlot ⟨d, addrOf k⟩ Q` holds exactly when `Q ⟨d', addrOf k + size⟩` holds. -/
theorem fuzzStep_unique {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (d : MachineData) (h : UInt64)
    {d' : MachineData}
    (he : evalEffectsT h false (c.directive.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩
      (fun s => .done ⟨s, (⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ : Std.Rco Int64).upper⟩)
      (fun _ _ => .unimplemented "jump")) = some (d', false))
    (Q : MachineState → Prop) :
    step1 Host.exe Host.gotSlot ⟨d, Host.addrOf k⟩ Q ↔ Q ⟨d', Host.addrOf k + .ofNat c.size⟩ := by
  obtain ⟨hdata, hnf⟩ := evalEffectsT_unique he
  have hleaf := fuzzStep_leaf hc hpos d h false he
  have hrel := fuzzStep_rel hc hpos d
  -- every outcome of the step is the one the runner returned
  have huniq : ∀ y, Step1Leaf Host.exe inferInstance ⟨d, Host.addrOf k⟩ y →
      y = ⟨d', Host.addrOf k + .ofNat c.size⟩ := by
    intro y hy
    obtain ⟨u, hu, h1, h2⟩ := hrel.aux_leaf_subst hy
    rcases hu with ⟨rfl, hpc⟩ | rfl
    · have := hdata y (h1 y (.done y))
      obtain ⟨yd, ypc⟩ := y
      simp only at this hpc
      subst this hpc
      rfl
    · exact absurd (h2 (.unimplemented _)) hnf
  unfold step1
  rw [all_iff]
  refine ⟨fun ⟨_, hall⟩ => hall _ hleaf, fun hq => ⟨fun hf => hnf (hrel.aux_fails hf), ?_⟩⟩
  intro y hy
  rw [huniq y hy]
  exact hq

end Host

end KrakenRefinement.Exec
