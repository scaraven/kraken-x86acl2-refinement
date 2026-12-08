import KrakenRefinement.Ext.Set
import KrakenRefinement.Glue.EncTransfer
-- Batch predicates under `Enc.encX` (EXTEND-ABC §2.1): one `import` line per batch.
import KrakenRefinement.Sim.Forms.Sse

/-!
# `S_extX`: the extended instruction set under the extended encoder `Enc.encX`

`S_extX := S_ext ∨ S_sse ∨ S_C` (`doc/design/EXTEND-ABC.md` §2.1): the scalar set `S_ext`
(`Ext/Set.lean`), the legacy SSE batch A-SSE (`Sim.Sse.S_sse`, §1.3) and group C, the VEX forms
(§1.5).

**State at E10.** `S_sse` holds the legacy SSE moves between xmm registers. `S_C` is the empty
disjunction `False`: no VEX form has landed (none of `vmovups`/`vmovdqu`/`vpaddd`/`vzeroupper`/
`mulx`). When one lands, its batch predicate is appended to the body of `S_C` (as `S_A`/`S_B`
grow in `Ext/Set.lean`). The VEX.256 stores `vmovups`/`vmovdqu [m], ymm` stay out of `S_C`
whatever lands: the model stores only 16 of their 32 bytes (issue I-7).

* `ext_le_extX`: `S_ext ⊆ S_extX`;
* `ext_not_vex`: no `S_ext` instruction is a VEX instruction (`Enc.IsVex`), so `Enc.encX` encodes
  every `S_ext` instruction as `Enc.enc` does. The proof unfolds every instruction predicate of
  `S_ext` (`unfold_instr_preds`) and does not depend on which batches `S_A`/`S_B` hold, only on
  each form being of the shape `∃ …, i = .regular …` (or `False`).
-/

namespace KrakenRefinement.Ext

open Lean Elab Tactic Meta in
/-- Unfold, in the goal, every definition in the `KrakenRefinement` namespace of type
`Instr → Prop` (the instruction-set predicates and their batches), repeatedly. -/
elab "unfold_instr_preds" : tactic => withMainContext do
  let env ← getEnv
  let instrPred : Name → Bool := fun n =>
    (`KrakenRefinement).isPrefixOf n &&
    match env.find? n with
    | some (.defnInfo d) => d.type.isArrow && d.type.bindingBody!.isProp &&
        d.type.bindingDomain!.isConstOf ``Instr
    | _ => false
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← deltaExpand t instrPred
  replaceMainGoal [← g.replaceTargetDefEq t']

set_option linter.unusedVariables false in
/-- Group C (EXTEND-ABC §1.5), the VEX forms: the disjunction of the landed C batches. -/
def S_C (i : Instr) : Prop :=
  False

/-- Every proved instruction form under the extended encoder `Enc.encX`. -/
def S_extX (i : Instr) : Prop := S_ext i ∨ Sim.Sse.S_sse i ∨ S_C i

/-- `S_ext` is contained in `S_extX`. -/
theorem ext_le_extX : ∀ i, S_ext i → S_extX i := fun _ h => Or.inl h

/-- No instruction of `S_ext` is a VEX instruction. -/
theorem ext_not_vex : ∀ i, S_ext i → ¬ Enc.IsVex i := by
  unfold_instr_preds
  simp only [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; simp [Enc.isVexB]))

end KrakenRefinement.Ext
