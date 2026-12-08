import KrakenRefinement.Check

/-!
Axiom audit of the checkers' soundness lemmas (run from the repository root):

  timeout 600 lake env lean test/lockstep3/Axioms.lean

Fails (throws) if any of them depends on an axiom outside `propext`, `Classical.choice`,
`Quot.sound` (so `sorryAx`, `Lean.ofReduceBool` from `native_decide`, `Lean.trustCompiler`, or a
custom axiom would be reported).
-/

open Lean Elab Command in
elab "#audit_check" : command => do
  let names := [``KrakenRefinement.Check.stepSim_at_of_checks, ``KrakenRefinement.Check.step1_eq_all,
    ``KrakenRefinement.Check.post_of_findLeaf, ``KrakenRefinement.Check.not_step1C_of_anyFail,
    ``KrakenRefinement.Check.findLeaf_sound, ``KrakenRefinement.Check.leaf_of_mem_leafList,
    ``KrakenRefinement.Check.fails_of_anyFail, ``KrakenRefinement.Check.r_of_checkR,
    ``KrakenRefinement.Check.frame_of, ``KrakenRefinement.Check.sameDom_of,
    ``KrakenRefinement.Check.regsAgree_of, ``KrakenRefinement.Check.flagsAgree_of,
    ``KrakenRefinement.Check.pcAgree_of, ``KrakenRefinement.Check.memAgree_of,
    ``KrakenRefinement.Check.userMode64_of, ``KrakenRefinement.Check.codeAt_of,
    ``KrakenRefinement.Check.codeDisjoint_of, ``KrakenRefinement.Check.codeFits_of,
    ``KrakenRefinement.Check.encodable_of, ``KrakenRefinement.Check.mem_of_coversB,
    ``KrakenRefinement.Check.getElem?_eq_of_eraseAll_eq]
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (!ok.contains ·)
    unless bad.isEmpty do throwError "{n} depends on {bad}"
    logInfo m!"{n}: {axs}"

#audit_check
