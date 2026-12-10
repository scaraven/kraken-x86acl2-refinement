import KrakenRefinement.Ext.SetX
import KrakenRefinement.Features.Defs

/-!
# The per-batch feature-bound tactic

`feat_guard` closes `∀ i, P i → featuresNeeded i ⊆ F` for one batch predicate `P` the way
`not_vex_guard` (`Ext/SetX.lean`) closes `∀ i, P i → ¬ Enc.IsVex i`: it unfolds every instruction
predicate, splits the disjunctions and existentials, and computes `featuresNeeded` on each form,
splitting enumeration and structure parameters (`cases_finite_local`) until it reduces. It needs
each form to be `∃ …, i = …` (or `False`), with side conditions, as `not_vex_guard` does.

`feat_cases [l₁, …, lₙ]` combines per-batch lemmas `lₖ : ∀ i, Pₖ i → featuresNeeded i ⊆ Fₖ` into
`featuresNeeded i ⊆ F` from `h : P₁ i ∨ … ∨ Pₙ i`, checking `Fₖ ⊆ F` by `decide`. A lemma may also
have the form `∀ i, Pₖ i → usesHighVec i = false → featuresNeeded i ⊆ Fₖ` (a `_low` bound); its
hypothesis is then taken from the context.

A batch with a VEX or SHA operation on variable registers is proved through `featuresAt`
(`features_of_at`, `features_low_of_at`): `featuresNeeded` there depends on `usesHighVec i`, which
`feat_guard` could only compute by splitting every register (32 cases per operand).
-/

namespace KrakenRefinement.Features

/-- `featuresNeeded i ⊆ F` or `= []` for a closed enough `i`, by computation. -/
macro "feat_close" : tactic => `(tactic| first | exact rfl | exact subset_of_all rfl)

/-- Close `∀ i, P i → featuresNeeded i ⊆ F` for one batch predicate `P`. -/
macro "feat_guard" : tactic => `(tactic| (
  unfold_instr_preds
  simp (maxSteps := 4000000) only
    [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; feat_close) | skip)
  all_goals (repeat' (first | (subst_vars; feat_close) | cases_finite_local))))

syntax "feat_cases" " [" ident,* "]" : tactic
macro_rules
  | `(tactic| feat_cases [$ls,*]) => do
    let tacs ← ls.getElems.mapM fun l =>
      `(tacticSeq| first
        | refine List.Subset.trans ($l _ ?_) (by decide); with_reducible assumption
        | refine List.Subset.trans ($l _ ?_ (by assumption)) (by decide); with_reducible assumption)
    `(tactic| (split_or_hyps <;> first $[| $tacs]*))

end KrakenRefinement.Features
