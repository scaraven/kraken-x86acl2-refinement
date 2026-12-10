import KrakenRefinement.Ext.Set
import KrakenRefinement.Glue.EncTransfer
-- Batch predicates under `Enc.encX` (EXTEND-ABC §2.1): one `import` line per batch.
import KrakenRefinement.Sim.Forms.Sse
import KrakenRefinement.Sim.Forms.Vex
import KrakenRefinement.Sim.Forms.VexPadd
import KrakenRefinement.Sim.Forms.VexMulx
import KrakenRefinement.Sim.Forms.VexMem
import KrakenRefinement.Sim.Forms.MemSrc.Mulx
import KrakenRefinement.Sim.Forms.MemSrc.Vpaddd
import KrakenRefinement.Sim.Forms.VexBmi2
import KrakenRefinement.Sim.Forms.AddrAnyX
import KrakenRefinement.Sim.Forms.VexA
import KrakenRefinement.Sim.Forms.AddrAny32X

/-!
# `S_extX`: the extended instruction set under the extended encoder `Enc.encX`

`S_extX := S_ext ∨ S_sse ∨ S_C` (`doc/design/EXTEND-ABC.md` §2.1): the scalar set `S_ext`
(`Ext/Set.lean`), the legacy SSE batch A-SSE (`Sim.Sse.S_sse`, §1.3) and group C, the VEX forms
(§1.5).

`S_sse` (E10, E13b, E14) holds the 16 legacy SSE forms of A-14/A-15: `movups`/`movaps`/
`movdqu`/`movdqa` between xmm registers (`SseMovRR`) and with a memory operand in both directions
(`SseMovLoad`, `SseMovStore`), and `paddd`/`pshufd` with an xmm or memory source (`SseArithRR`,
`SseArithM`). `S_C` holds `Sim.Vex.S_vex` (E12: `vmovups`/`vmovdqu` between xmm or ymm registers,
`vzeroupper`), `Sim.Vex.S_vexPadd` (E13a: `vpaddd` xmm/ymm with three registers),
`Sim.Vex.S_mulx` (E13a: `mulx` r64/r32 with a register source) and `Sim.Vex.S_vexMem` (E15:
`vmovups`/`vmovdqu` xmm/ymm loads and xmm stores). Every memory operand of `S_sse` and `S_C` is
`[b + ix + e]` with a base register at address size 64; rip-relative and base-less operands and
address size 32 are not admitted. A new C batch predicate is appended to the body of `S_C` (as
`S_A`/`S_B` grow in `Ext/Set.lean`). The VEX.256 stores `vmovups`/`vmovdqu [m], ymm` stay out of
`S_C` whatever lands: the model stores only 16 of their 32 bytes (issue I-7,
`not_extX_ymm_store` in `Ext/VexI7.lean`).
Stage S7 appends `Sim.AddrAny.S_addrAnyX`: the memory forms of `S_sse` and `S_C` (moves, `paddd`,
`pshufd`, `vpaddd`, `mulx`) with any address-size-64 operand, rip-relative and base-less included;
the sentence above on `[b + ix + e]` is about the other batches.
Stage T2 appends `Sim.VexA.S_vexA` (`vmovaps`/`vmovdqa`, BMI2 with a memory source, address
size 64) and `Sim.AddrAny32X.S_addrAny32X`: the memory forms of `S_addrAnyX` and `S_vexA` at
address size 32 (the `67` prefix; a base register or none, no rip-relative operand), 34
address-size-32 variants of existing cells.

* `ext_le_extX`: `S_ext ⊆ S_extX`;
* `ext_not_vex`: no `S_ext` instruction is a VEX instruction (`Enc.IsVex`), so `Enc.encX` encodes
  every `S_ext` instruction as `Enc.enc` does. The proof unfolds every instruction predicate of
  `S_ext`, including parameterised families such as `NarrowRR (o : BOp) (w : Width)`
  (`unfold_instr_preds`), splits locals of enumeration or structure type
  (`cases_finite_local`) and closes each case by computation. It names no batch; it needs each
  form to be `∃ …, i = .regular …` (or `False`), with side conditions, where the operation is a
  closed term once its enumeration parameters are split. A form whose operation depends on a
  parameter of a recursive or indexed type, a Boolean classifier `f i = true`, or a `match` on
  `i` would need its own lemma.
-/

namespace KrakenRefinement.Ext

open Lean Elab Tactic Meta in
/-- Unfold, in the goal, every definition in the `KrakenRefinement` namespace whose type is a
telescope `(x₁ : α₁) → … → Instr → Prop` (the instruction-set predicates, their batches and
parameterised form families), repeatedly. -/
elab "unfold_instr_preds" : tactic => withMainContext do
  let env ← getEnv
  let rec endsInInstrPred : Expr → Bool
    | .forallE _ d b _ => (d.isConstOf ``Instr && b.isProp) || endsInInstrPred b
    | _ => false
  let instrPred : Name → Bool := fun n =>
    (`KrakenRefinement).isPrefixOf n &&
    match env.find? n with
    | some (.defnInfo d) => endsInInstrPred d.type
    | _ => false
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← deltaExpand t instrPred
  replaceMainGoal [← g.replaceTargetDefEq t']

open Lean Elab Tactic Meta in
/-- Case-split the first local of a finite enumeration type (an inductive type whose constructors
all take no arguments) or of a structure type (one constructor, no indices); fail if none. It does
not look at which locals the goal uses, so callers should retry their closer between splits: each
split multiplies the goals by the constructor count. -/
elab "cases_finite_local" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars ld.type)
    let .const c _ := ty.getAppFn | continue
    let some (.inductInfo iv) := (← getEnv).find? c | continue
    if iv.numIndices != 0 || iv.isRec then continue
    if (← isProp ty) then continue
    let ctors ← iv.ctors.mapM fun k => do
      let some (.ctorInfo ci) := (← getEnv).find? k | throwError "not a constructor"
      pure ci
    let enum := iv.numParams == 0 && ctors.all (·.numFields == 0) && ctors.length > 1
    let struct := ctors.length == 1 && ctors.all (·.numFields > 0)
    if enum || struct then
      let gs ← (← getMainGoal).cases ld.fvarId
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "cases_finite_local: no local of finite or structure type"

set_option linter.unusedVariables false in
/-- Group C (EXTEND-ABC §1.5), the VEX forms: the disjunction of the landed C batches. -/
def S_C (i : Instr) : Prop :=
  False
  ∨ Sim.Vex.S_vex i
  ∨ Sim.Vex.S_vexPadd i
  ∨ Sim.Vex.S_mulx i
  ∨ Sim.Vex.S_vexMem i
  ∨ Sim.MemSrc.S_mulxMem i
  ∨ Sim.MemSrc.S_vpadddMem i
  ∨ Sim.Vex.S_bmi2 i
  ∨ Sim.AddrAny.S_addrAnyX i
  ∨ Sim.VexA.S_vexA i
  ∨ Sim.AddrAny32X.S_addrAny32X i

/-- Every proved instruction form under the extended encoder `Enc.encX`. -/
def S_extX (i : Instr) : Prop := S_ext i ∨ Sim.Sse.S_sse i ∨ S_C i

/-- `S_ext` is contained in `S_extX`. -/
theorem ext_le_extX : ∀ i, S_ext i → S_extX i := fun _ h => Or.inl h

/-- No instruction of `S_ext` is a VEX instruction. -/
theorem ext_not_vex : ∀ i, S_ext i → ¬ Enc.IsVex i := by
  unfold_instr_preds
  simp (maxSteps := 4000000) only [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; simp [Enc.isVexB]; done) | skip)
  -- Forms over a parameter (`NarrowRR (o : BOp) w`): split one parameter at a time, stopping as
  -- soon as `isVexB` of the instruction computes to `false`.
  all_goals (repeat' (first | (subst_vars; exact Bool.eq_false_iff.mp rfl) | cases_finite_local))

end KrakenRefinement.Ext
