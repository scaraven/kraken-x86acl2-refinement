import KrakenRefinement.Exec.Handle
import KrakenRefinement.Exec.Straightline
import KrakenRefinement.Statement.RedZone
import KrakenRefinement.Glue.Fetch

/-!
# What a run of `eval` says about `step1`

For the total mirror `evalT` of `Executable.eval` (`Exec/Mirror.lean`), under
`AddrDeterminesOffset e` (true for `Host.exe`):

* `evalT_ok`: an `.ok s'` result is reached from the start state by a finite chain of
  `Step1Leaf` transitions (each a leaf of one `step1` tree, for some resolution of `undefined`),
  and `until_ s' = true`;
* `evalT_error`: an error other than `outOfFuel` comes from a state `t` reached the same way at
  which `step1` is `False` for every postcondition (a reachable failure of `t`'s step tree).

`until_` is tested only where `Executable.eval` tests it: at the start of each straight-line block
(the initial state and every state reached by a jump or by falling off the end of the
directives). A state inside a block is never tested, so `eval` can run past a state where `until_`
holds; `evalT_ok` therefore says nothing about intermediate states, only that the result is
reachable and satisfies `until_`.

Consequences for properties proved with `step1` under `Host`: invariants transfer to the result
(`evalT_inv`); an `Eventually (step1 Host.exe Host.gotSlot) post` fact either was met on the way or still holds
at the result (`evalT_eventually`). The fuzz runner's per-directive step (`evalEffects` with a
failing jump continuation) returns data of a `step1` leaf (`fuzzStep_leaf`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Exec

section General
variable {e : Executable} {until_ : MachineState → Bool}

/-- **`eval` results are `step1` chains.** If the mirror of `Executable.eval` with labels returns
`.ok s'`, then `s'` is reached from `s` by `Step1Leaf` transitions, and `until_ s'` holds. -/
theorem evalT_ok (hado : AddrDeterminesOffset e) (labels : Labels) :
    ∀ (fuel : Nat) (s s' : MachineState), evalT fuel e s until_ (some labels) = .ok s' →
      Steps (Step1Leaf e labels) s s' ∧ until_ s' = true := by
  intro fuel
  induction fuel with
  | zero => intro s s' h; cases h
  | succ fuel ih =>
    intro s s' h
    simp only [evalT] at h
    split at h
    · cases h
      exact ⟨.refl _, by assumption⟩
    · rw [handleEffectsT_eq_bind] at h
      cases hr : handleEffectsT (hashResolver s) .ok (e.straightline s .done labels) with
      | error msg => rw [hr] at h; cases h
      | ok y =>
        rw [hr] at h
        obtain ⟨hy, hu⟩ := ih y s' h
        exact ⟨(straightline_leaf hado (leaf_of_handleEffectsT hr)).trans hy, hu⟩

/-- **`eval` errors are `step1` failures.** An error of the mirror of `Executable.eval` with labels,
other than running out of fuel, comes from a state `t` reached from `s` by `Step1Leaf`
transitions whose step tree has a reachable failure (so `step1` is `False` at `t`). -/
theorem evalT_error (hado : AddrDeterminesOffset e) (labels : Labels) :
    ∀ (fuel : Nat) (s : MachineState) (msg : String),
      evalT fuel e s until_ (some labels) = .error msg → msg ≠ outOfFuel →
      ∃ t, Steps (Step1Leaf e labels) s t ∧ Fails (e.step t .done labels) := by
  intro fuel
  induction fuel with
  | zero => intro s msg h hne; cases h; exact absurd rfl hne
  | succ fuel ih =>
    intro s msg h hne
    simp only [evalT] at h
    split at h
    · cases h
    · rw [handleEffectsT_eq_bind] at h
      cases hr : handleEffectsT (hashResolver s) .ok (e.straightline s .done labels) with
      | error m =>
        exact straightline_fails hado (fails_of_handleEffectsT hr)
      | ok y =>
        rw [hr] at h
        obtain ⟨t, ht, hf⟩ := ih y msg h hne
        exact ⟨t, (straightline_leaf hado (leaf_of_handleEffectsT hr)).trans ht, hf⟩

/-- `Executable.eval` without labels: it rejects programs with GOT-slot references, and otherwise
runs with `e.labels panicSlots`. -/
theorem evalT_none {fuel : Nat} {s : MachineState} {r : Except String MachineState}
    (h : evalT (fuel + 1) e s until_ none = r) (hr : r ≠ .error "No GOT slot address mapping supplied") :
    evalT fuel e s until_ (some (e.labels panicSlots)) = r := by
  simp only [evalT] at h
  split at h
  · exact absurd h.symm hr
  · exact h

end General

/-! ## Transfer of `step1` facts -/

/-- Every outcome of a step satisfies what `step1` promises. -/
theorem Step1Leaf.post [Layout] [labels : Labels] {e : Executable} {s t : MachineState}
    {Q : MachineState → Prop} (h : step1 e s Q) (ht : Step1Leaf e labels s t) : Q t :=
  Leaf.post ht h

/-- A step invariant holds along every `Step1Leaf` chain. -/
theorem Steps.inv [Layout] [labels : Labels] {e : Executable} {Inv : MachineState → Prop}
    (hinv : ∀ t, Inv t → step1 e t Inv) {s s' : MachineState}
    (h : Steps (Step1Leaf e labels) s s') (hs : Inv s) : Inv s' := by
  induction h with
  | refl => exact hs
  | head hab _ ih => exact ih (Step1Leaf.post (hinv _ hs) hab)

/-- `Eventually step1 post` survives a chain that does not pass through `post` (the last state
excepted). -/
theorem Steps.eventually [Layout] [labels : Labels] {e : Executable} {post : MachineState → Prop}
    {s s' : MachineState} (h : Steps (fun a b => ¬ post a ∧ Step1Leaf e labels a b) s s')
    (hs : Eventually (step1 e) post s) : Eventually (step1 e) post s' := by
  induction h with
  | refl => exact hs
  | head hab _ ih =>
    obtain ⟨hna, hab⟩ := hab
    cases hs with
    | done _ hp => exact absurd hp hna
    | step _ mid hstep hk => exact ih (hk _ (Step1Leaf.post hstep hab))

private theorem Steps.mono {α : Type _} {R R' : α → α → Prop} (hR : ∀ a b, R a b → R' a b) {s s' : α}
    (h : Steps R s s') : Steps R' s s' := by
  induction h with
  | refl => exact .refl _
  | head hab _ ih => exact .head (hR _ _ hab) ih

/-- A chain either avoids `post` (before its end) or passes through a `post` state. -/
theorem Steps.split_post {α : Type _} {R : α → α → Prop} (post : α → Prop) {s s' : α}
    (h : Steps R s s') :
    Steps (fun a b => ¬ post a ∧ R a b) s s' ∨
      ∃ t, post t ∧ Steps (fun a b => ¬ post a ∧ R a b) s t ∧ Steps R t s' := by
  induction h with
  | refl a => exact .inl (.refl a)
  | @head a b c hab hbc ih =>
    by_cases hpa : post a
    · exact .inr ⟨a, hpa, .refl a, .head hab hbc⟩
    · rcases ih with h | ⟨t, ht, h1, h2⟩
      · exact .inl (.head ⟨hpa, hab⟩ h)
      · exact .inr ⟨t, ht, .head ⟨hpa, hab⟩ h1, h2⟩

/-! ## Under `Host` -/

section Host
variable [Host] {until_ : MachineState → Bool}

/-- `Host.exe` satisfies the layout condition of the general theorems. -/
theorem host_addrDeterminesOffset : AddrDeterminesOffset Host.exe := Host.addr_determines_offset

/-- `evalT_ok` for `Host.exe` with the labels `step1` uses. -/
theorem evalT_ok_host {fuel : Nat} {s s' : MachineState}
    (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s') :
    Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true :=
  evalT_ok host_addrDeterminesOffset _ fuel s s' h

/-- An error of `eval` on `Host.exe` (other than fuel) is a reachable state where `step1` is
`False` for every postcondition. -/
theorem evalT_error_host {fuel : Nat} {s : MachineState} {msg : String}
    (h : evalT fuel Host.exe s until_ (some inferInstance) = .error msg) (hne : msg ≠ outOfFuel) :
    ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q := by
  obtain ⟨t, ht, hf⟩ := evalT_error host_addrDeterminesOffset _ fuel s msg h hne
  exact ⟨t, ht, fun Q => hf.not_all Q⟩

/-- When `Host.gotSlot` is the function `Executable.eval` installs without labels, the labels
`step1` uses are the ones `eval` computes. -/
theorem host_labels_eq (hg : Host.gotSlot = panicSlots) :
    (inferInstance : Labels) = Host.exe.labels panicSlots := by
  show Host.exe.labels Host.gotSlot = _
  rw [hg]

/-- `evalT_ok_host` for `eval` called without labels (`labels = none`). -/
theorem evalT_none_ok_host (hg : Host.gotSlot = panicSlots) {fuel : Nat} {s s' : MachineState}
    (h : evalT (fuel + 1) Host.exe s until_ none = .ok s') :
    Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true := by
  have h' := evalT_none h (by intro hc; cases hc)
  rw [← host_labels_eq hg] at h'
  exact evalT_ok_host h'

/-- `evalT_error_host` for `eval` called without labels, other than its GOT-slot refusal. -/
theorem evalT_none_error_host (hg : Host.gotSlot = panicSlots) {fuel : Nat} {s : MachineState}
    {msg : String} (h : evalT (fuel + 1) Host.exe s until_ none = .error msg)
    (hne : msg ≠ outOfFuel) (hgot : msg ≠ "No GOT slot address mapping supplied") :
    ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q := by
  have h' := evalT_none h (by intro hc; cases hc; exact hgot rfl)
  rw [← host_labels_eq hg] at h'
  exact evalT_error_host h' hne

/-- Invariants proved with `step1` hold at every result of `eval`. -/
theorem evalT_inv {Inv : MachineState → Prop} (hinv : ∀ t, Inv t → step1 Host.exe Host.gotSlot t Inv)
    {fuel : Nat} {s s' : MachineState}
    (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s') (hs : Inv s) : Inv s' :=
  (evalT_ok_host h).1.inv hinv hs

/-- An `Eventually (step1 Host.exe Host.gotSlot) post` fact at the start: on the way to `eval`'s result some
reachable state satisfies `post`, or the fact still holds at the result. -/
theorem evalT_eventually {post : MachineState → Prop} {fuel : Nat} {s s' : MachineState}
    (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s')
    (hs : Eventually (step1 Host.exe Host.gotSlot) post s) :
    (∃ t, post t ∧ Steps (Step1Leaf Host.exe inferInstance) s t ∧
      Steps (Step1Leaf Host.exe inferInstance) t s') ∨
    Eventually (step1 Host.exe Host.gotSlot) post s' := by
  rcases (evalT_ok_host h).1.split_post post with h' | ⟨t, ht, h1, h2⟩
  · exact .inr (h'.eventually hs)
  · exact .inl ⟨t, ht, h1.mono fun _ _ hab => hab.2, h2⟩

/-- `Step1Leaf` and the existing `Reach` (`Statement/RedZone.lean`): `Reach t s'` is "the step
from `t` cannot fail, and `s'` is one of its outcomes". -/
theorem reach_iff (t s' : MachineState) :
    Reach t s' ↔ step1 Host.exe Host.gotSlot t (fun _ => True) ∧ Step1Leaf Host.exe inferInstance t s' := by
  unfold Reach step1 Step1Leaf
  rw [all_iff, all_iff]
  constructor
  · rintro ⟨⟨hf, -⟩, hn⟩
    refine ⟨⟨hf, fun _ _ => trivial⟩, Classical.byContradiction fun hl => hn ⟨hf, ?_⟩⟩
    rintro x hx rfl
    exact hl hx
  · rintro ⟨⟨hf, -⟩, hl⟩
    exact ⟨⟨hf, fun _ _ => trivial⟩, fun ⟨_, h⟩ => h s' hl rfl⟩

/-- The step tree at index `k` against the fuzz runner's tree for the same directive: a leaf of
the step is replaced by itself (at the address after the directive) or by the runner's failing
jump continuation. -/
theorem fuzzStep_rel {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (d : MachineData) :
    TreeRel (fun y u => (u = .done y ∧ y.pc = Host.addrOf k + .ofNat c.size) ∨
        u = .unimplemented "jump")
      (Host.exe.step ⟨d, Host.addrOf k⟩ .done inferInstance)
      (c.directive.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩
        (fun s => .done ⟨s, (⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ : Std.Rco Int64).upper⟩)
        (fun _ _ => .unimplemented "jump")) := by
  rw [KrakenRefinement.Glue.step_eq_directive hc hpos _ rfl]
  exact directive_interp_rel _ _ _ (fun _ => .done (.inl ⟨rfl, rfl⟩))
    (fun _ _ => .done (.inr rfl))

/-- **The fuzz runner's step.** `fuzzConfig.parseSteps` (`KrakenRunnerX64.lean`) runs the
directive at index `k` with `evalEffects`, `next` going to the address after it and `jmp`
failing. When that returns `some (d', b)`, the state `⟨d', addrOf k + size⟩` is an outcome of
`step1` from `⟨d, addrOf k⟩`. -/
theorem fuzzStep_leaf {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (d : MachineData) (h : UInt64)
    (u : Bool) {d' : MachineData} {b : Bool}
    (he : evalEffectsT h u (c.directive.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩
      (fun s => .done ⟨s, (⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ : Std.Rco Int64).upper⟩)
      (fun _ _ => .unimplemented "jump")) = some (d', b)) :
    Step1Leaf Host.exe inferInstance ⟨d, Host.addrOf k⟩ ⟨d', Host.addrOf k + .ofNat c.size⟩ := by
  obtain ⟨x, hx, rfl⟩ := leaf_of_evalEffectsT he
  obtain ⟨y, u, hy, hu, hux⟩ := (fuzzStep_rel hc hpos d).leaf hx
  rcases hu with ⟨rfl, hpc⟩ | rfl
  · have hxy : x = y := by cases hux; rfl
    subst hxy
    obtain ⟨xd, xpc⟩ := x
    simp only at hpc
    subst hpc
    exact hy
  · cases hux

end Host

end KrakenRefinement.Exec
