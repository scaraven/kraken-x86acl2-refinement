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
import KrakenRefinement.Sim.Forms.VexStoreY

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
`S_A`/`S_B` grow in `Ext/Set.lean`). Until round 4 the VEX.256 stores `vmovups`/`vmovdqu [m], ymm`
were kept out of `S_C`: the model stored only 16 of their 32 bytes (issue I-7,
`not_extX_ymm_store` in `Ext/VexI7.lean`). Round 4 stage P4 fixed I-7 in the translator and
appends `Sim.VexStoreY.S_vexStoreY` (the four VEX.256 stores at address size 64, and at 32 with a
base register or none); `not_extX_ymm_store` now states that the rest stays out.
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
  ∨ Sim.VexStoreY.S_vexStoreY i

/-- Every proved instruction form under the extended encoder `Enc.encX`. -/
def S_extX (i : Instr) : Prop := S_ext i ∨ Sim.Sse.S_sse i ∨ S_C i

/-- `S_ext` is contained in `S_extX`. -/
theorem ext_le_extX : ∀ i, S_ext i → S_extX i := fun _ h => Or.inl h

open Lean Meta in
/-- Split every hypothesis whose type is syntactically `_ ∨ _` (no unfolding: a batch predicate
that is itself a disjunction stays whole), recursively, and close each goal that has a `False`
hypothesis. -/
partial def splitOrHyps (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    if ty.isAppOfArity ``Or 2 then
      let gs ← g.cases ld.fvarId
      return (← gs.toList.mapM (splitOrHyps ·.mvarId)).flatten
    if ty.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) ld.toExpr)
      return []
  return [g]

open Lean Elab Tactic in
/-- `split_or_hyps`: `splitOrHyps` on the main goal. -/
elab "split_or_hyps" : tactic => do replaceMainGoal (← splitOrHyps (← getMainGoal))

/-- `upstream_cases [l₁, …, lₙ]` closes `upstreamOpB i = false` from a hypothesis `h : P₁ i ∨ … ∨
Pₙ i` (any order, any nesting, `False` disjuncts allowed) given lemmas `lₖ : ∀ i, Pₖ i →
upstreamOpB i = false`: it splits the disjunctions and closes each case by the lemma whose
predicate matches the hypothesis at reducible transparency (so a mismatch fails without
unfolding). -/
syntax "upstream_cases" " [" ident,* "]" : tactic
macro_rules
  | `(tactic| upstream_cases [$ls,*]) => do
    let tacs ← ls.getElems.mapM fun l =>
      `(tacticSeq| refine $l _ ?_; with_reducible assumption)
    `(tactic| (split_or_hyps <;> first $[| $tacs]*))


/-- Close `∀ i, P i → ¬ Enc.IsVex i` for one batch predicate `P`: unfold every instruction
predicate, split the disjunctions and existentials, and compute `isVexB`, splitting enumeration
and structure parameters (`cases_finite_local`) until it reduces. -/
macro "not_vex_guard" : tactic => `(tactic| (
  unfold_instr_preds
  simp (maxSteps := 4000000) only [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; simp [Enc.isVexB]; done) | skip)
  -- Forms over a parameter (`NarrowRR (o : BOp) w`): split one parameter at a time, stopping as
  -- soon as `isVexB` of the instruction computes to `false`.
  all_goals (repeat' (first | (subst_vars; exact Bool.eq_false_iff.mp rfl) | cases_finite_local))))

/-! One lemma per batch of `S_ext`: a single proof over the whole of `S_ext` exceeds the default
heartbeat limit since round 3. A batch appended to `S_A` or `S_B` appends its lemma here and its
name to the list in `ext_not_vex`. -/

theorem notVex_xmss3a20 : ∀ i, Programs3a20.S_xmss3a20 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_unary2 : ∀ i, Sim.Unary2.S_unary2 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_shift2 : ∀ i, Sim.Shift2.S_shift2 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_extMisc : ∀ i, Sim.ExtMisc.S_extMisc i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_aluCarry : ∀ i, Sim.AluCarry.S_aluCarry i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_reg32 : ∀ i, Sim.Reg32.S_reg32 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrow : ∀ i, Sim.Narrow.S_narrow i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrowRI : ∀ i, Sim.Narrow.S_narrowRI i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_bt : ∀ i, Sim.Bt.S_bt i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_memSrc : ∀ i, Sim.MemSrc.S_memSrc i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_memIx : ∀ i, Sim.MemIx.S_memIx i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_bts : ∀ i, Sim.Bts.S_bts i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_bts16 : ∀ i, Sim.Bts.S_bts16 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrowShift : ∀ i, Sim.NarrowShift.S_narrowShift i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrowCarry : ∀ i, Sim.NarrowCarry.S_narrowCarry i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrowMul : ∀ i, Sim.NarrowMul.S_narrowMul i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_narrowImul : ∀ i, Sim.NarrowImul.S_narrowImul i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_bitCount : ∀ i, Sim.BitCount.S_bitCount i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwAlu : ∀ i, Sim.Rmw.S_rmwAlu i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwCarry : ∀ i, Sim.Rmw.S_rmwCarry i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwUnary : ∀ i, Sim.Rmw.S_rmwUnary i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwShift : ∀ i, Sim.Rmw.S_rmwShift i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwShiftN : ∀ i, Sim.Rmw.S_rmwShiftN i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwShxd : ∀ i, Sim.Rmw.S_rmwShxd i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_addrAny : ∀ i, Sim.AddrAny.S_addrAny i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_xchg : ∀ i, Sim.Xchg.S_xchg i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_t3 : ∀ i, Sim.T3.S_t3 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_t4Mul : ∀ i, Sim.T4.S_t4Mul i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_t4Shxd16 : ∀ i, Sim.T4.S_t4Shxd16 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_t4Shxd16M : ∀ i, Sim.T4.S_t4Shxd16M i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_t4BtcM : ∀ i, Sim.T4.S_t4BtcM i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwAny : ∀ i, Sim.Rmw.S_rmwAny i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwAny32 : ∀ i, Sim.Rmw.S_rmwAny32 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_bitCountAny32 : ∀ i, Sim.BitCount32.S_bitCountAny32 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_p1 : ∀ i, Sim.PushPop.S_p1 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_p1a32 : ∀ i, Sim.PushPop.S_p1a32 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_p2BtcMR : ∀ i, Sim.P2.S_p2BtcMR i → ¬ Enc.IsVex i := by not_vex_guard
theorem notVex_adx : ∀ i, Sim.Adx.S_adx i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rot816 : ∀ i, Sim.Rot816.S_rot816 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_addr32 : ∀ i, Sim.Addr32.S_addr32 i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_string : ∀ i, Sim.Rep.S_string i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rmwShiftNAll : ∀ i, Sim.Rmw.S_rmwShiftNAll i → ¬ Enc.IsVex i := by not_vex_guard

theorem notVex_rot816X : ∀ i, Sim.Rot816X.S_rot816X i → ¬ Enc.IsVex i := by not_vex_guard

/-- No instruction of `S_ext` is a VEX instruction. -/
theorem ext_not_vex : ∀ i, S_ext i → ¬ Enc.IsVex i := by
  intro i h
  unfold S_ext S_A S_B at h
  upstream_cases [
    notVex_xmss3a20,
    notVex_unary2,
    notVex_shift2,
    notVex_extMisc,
    notVex_aluCarry,
    notVex_reg32,
    notVex_narrow,
    notVex_narrowRI,
    notVex_bt,
    notVex_memSrc,
    notVex_memIx,
    notVex_bts,
    notVex_bts16,
    notVex_narrowShift,
    notVex_narrowCarry,
    notVex_narrowMul,
    notVex_narrowImul,
    notVex_bitCount,
    notVex_rmwAlu,
    notVex_rmwCarry,
    notVex_rmwUnary,
    notVex_rmwShift,
    notVex_rmwShiftN,
    notVex_rmwShxd,
    notVex_addrAny,
    notVex_xchg,
    notVex_t3,
    notVex_t4Mul,
    notVex_t4Shxd16,
    notVex_t4Shxd16M,
    notVex_t4BtcM,
    notVex_rmwAny,
    notVex_rmwAny32,
    notVex_bitCountAny32,
    notVex_p1,
    notVex_p1a32,
    notVex_p2BtcMR,
    notVex_rot816,
    notVex_addr32,
    notVex_string,
    notVex_adx]
    notVex_rmwShiftNAll,
    notVex_rot816X]

end KrakenRefinement.Ext
