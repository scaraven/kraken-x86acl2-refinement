import KrakenRefinement.Programs3a20.Set
-- Batch predicates (EXTEND-ABC §5.1): each stage appends its batch's `import` line here.
import KrakenRefinement.Sim.Forms.Unary2
import KrakenRefinement.Sim.Forms.Shift2
import KrakenRefinement.Sim.Forms.ExtMisc
import KrakenRefinement.Sim.Forms.AluCarry
import KrakenRefinement.Sim.Forms.Reg32
import KrakenRefinement.Sim.Forms.Rot816
import KrakenRefinement.Sim.Forms.Narrow
import KrakenRefinement.Sim.Forms.Addr32
import KrakenRefinement.Sim.Forms.NarrowRI
import KrakenRefinement.Sim.Forms.Bt
import KrakenRefinement.Sim.Forms.Rep
import KrakenRefinement.Sim.Forms.MemSrc
import KrakenRefinement.Sim.Forms.MemIx
import KrakenRefinement.Sim.Forms.Bts
import KrakenRefinement.Sim.Forms.Bts16
import KrakenRefinement.Sim.Forms.NarrowShift
import KrakenRefinement.Sim.Forms.NarrowCarry
import KrakenRefinement.Sim.Forms.NarrowMul
import KrakenRefinement.Sim.Forms.NarrowImul
import KrakenRefinement.Sim.Forms.BitCount
import KrakenRefinement.Sim.Forms.Rmw
import KrakenRefinement.Sim.Forms.RmwCarry
import KrakenRefinement.Sim.Forms.RmwUnary
import KrakenRefinement.Sim.Forms.RmwShift
import KrakenRefinement.Sim.Forms.RmwShiftN
import KrakenRefinement.Sim.Forms.RmwShxd
import KrakenRefinement.Sim.Forms.AddrAny
import KrakenRefinement.Sim.Forms.Xchg
import KrakenRefinement.Sim.Forms.T3
import KrakenRefinement.Sim.Forms.T4
import KrakenRefinement.Sim.Forms.T4.Shxd16Forms
import KrakenRefinement.Sim.Forms.T4.Shxd16M
import KrakenRefinement.Sim.Forms.T4.BtcM
import KrakenRefinement.Sim.Forms.RmwAny
import KrakenRefinement.Sim.Forms.RmwAny32
import KrakenRefinement.Sim.Forms.BitCount32
import KrakenRefinement.Sim.Forms.PushPop.Batch
import KrakenRefinement.Sim.Forms.PushPop.Batch32
import KrakenRefinement.Sim.Forms.P2.BtcMR
import KrakenRefinement.Sim.Forms.Adx
import KrakenRefinement.Sim.Forms.Rot816X
import KrakenRefinement.Sim.Forms.RmwShiftNAll

/-!
# `S_ext`: the extended instruction set under the unchanged encoder `Enc.enc`

`S_ext := S_xmss3a20 ∨ S_A ∨ S_B` (`doc/design/EXTEND-ABC.md` §2.1). `S_A` collects the scalar
forms of group A (§1.1-1.2) and `S_B` those of group B (§1.4); each is a disjunction of batch
predicates, one or two per stage (E1-E8, E11).

**Contents.** `S_A` holds `S_unary2` (E2), `S_shift2` (E3), `S_extMisc` (E4), `S_aluCarry` and
`S_reg32` (E1), `S_narrow` (E8), `S_narrowRI` and `S_bt` (E11); `S_B` holds `S_rot816` (E7),
`S_addr32` (E5) and `S_string` (E6). Both bodies start with the empty disjunct `False` of stage
E0, at which `S_ext i ↔ S_xmss3a20 i` held; every later stage only added disjuncts. `bts`
(model defect I-8 under lean-sail v6) entered `S_A` with `btc` as `S_bts` and `S_bts16` (round 2,
stage S3) after the vendored lean-sail moved to main; `S_B` admits 8- and 16-bit
rotates only at literal counts at most the rotation width (model defect I-6; round 4 stage P4
fixed it in the translator and appends `S_rot816X` to `S_B` and `S_rmwShiftNAll` to `S_A`: the
narrow rotates of a register or memory operand at every count and by `cl`). The legacy SSE and
VEX forms need `Enc.encX` and are in `S_extX` (`Ext/SetX.lean`), not here; the coverage table is
EXTEND-ABC §5.1.

**Extension protocol (the stages ran in parallel and were merged in landing order).**
A stage that lands batch `S_<b>` (a `def`, not an `abbrev`: the proof of `instrSim_A`/`instrSim_B`
in `HeadlineExt.lean` splits `∨` at reducible transparency and must not unfold it) makes exactly
these appends, one line per batch at each place (a stage with two batches, such as E1, makes
two), and edits nothing else in the shared files:
1. here, an `import` of the module that defines `S_<b>`, at the end of the import block;
2. here, `  ∨ <Ns>.S_<b> i` at the end of the body of `S_A` or `S_B`;
3. in `HeadlineExt.lean`, an `import` of the module that proves `instrSim_<b>`, and
   `    | exact <Ns>.instrSim_<b>` at the end of the proof of `instrSim_A` or `instrSim_B`;
4. in `test/headline/Axioms.lean`, an `import` of each of its modules that `HeadlineExt.lean`
   does not import (at least its embedding and witness modules, see below), at the end of the
   import block, and `#check_std_axioms` lines for its new theorems, at the end of the file;
5. in the root `KrakenRefinement.lean`, an `import` of each new module, at the end of the file.
Where a stage's theorems go (import cycles forbid other placements):
- `S_<b>`: a module that imports neither `Ext/Set.lean` nor `HeadlineExt.lean` (`Ext/Set.lean`
  imports it, and `HeadlineExt.lean` imports `Ext/Set.lean`);
- the `instrSim_<b>` proof: a module that does not import `HeadlineExt.lean` (which imports it);
- the embedding `∀ i, S_<b> i → S_ext i` (for `progIn_mono`, EXTEND-ABC §2.3 (1), (4)): a module
  that imports `Ext/Set.lean`, never the module defining `S_<b>`;
- the §2.3 (4) witness, which applies `headline_ext`: a module that imports `HeadlineExt.lean`.
The last two are outside `HeadlineExt.lean`'s imports, hence the `Axioms.lean` imports of item 4.
A stage's own files never depend on where its disjunct sits in `S_A`/`S_B`: it proves its
embedding with the tactic `ext_embed` below, never with an `Or.inl`/`Or.inr` chain, which breaks
when another stage's line is merged before or after its own.
Two stages' appends to the same place conflict textually; the merge keeps both lines, in any
order (a disjunction's order does not matter to any proof here). Every append adds a disjunct,
so it is a strengthening: `S_ext` before the append implies `S_ext` after it. No stage removes
or narrows a disjunct, and no stage edits `S_ext`, `xmss3a20_le_ext` or any statement of
`HeadlineExt.lean`: `xmss3a20_le_ext`'s proof `Or.inl h` holds in every shape.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Programs3a20

set_option linter.unusedVariables false in
/-- Group A, scalar forms (EXTEND-ABC §1.1-1.2): the disjunction of the landed A batches.
The 16 SSE forms of A (§1.3) need `Enc.encX` and are not here. -/
def S_A (i : Instr) : Prop :=
  False
  ∨ Sim.Unary2.S_unary2 i
  ∨ Sim.Shift2.S_shift2 i
  ∨ Sim.ExtMisc.S_extMisc i
  ∨ AluCarry.S_aluCarry i
  ∨ Reg32.S_reg32 i
  ∨ Sim.Narrow.S_narrow i
  ∨ Sim.Narrow.S_narrowRI i
  ∨ Sim.Bt.S_bt i
  ∨ Sim.MemSrc.S_memSrc i
  ∨ Sim.MemIx.S_memIx i
  ∨ Sim.Bts.S_bts i
  ∨ Sim.Bts.S_bts16 i
  ∨ Sim.NarrowShift.S_narrowShift i
  ∨ Sim.NarrowCarry.S_narrowCarry i
  ∨ Sim.NarrowMul.S_narrowMul i
  ∨ Sim.NarrowImul.S_narrowImul i
  ∨ Sim.BitCount.S_bitCount i
  ∨ Sim.Rmw.S_rmwAlu i
  ∨ Sim.Rmw.S_rmwCarry i
  ∨ Sim.Rmw.S_rmwUnary i
  ∨ Sim.Rmw.S_rmwShift i
  ∨ Sim.Rmw.S_rmwShiftN i
  ∨ Sim.Rmw.S_rmwShxd i
  ∨ Sim.AddrAny.S_addrAny i
  ∨ Sim.Xchg.S_xchg i
  ∨ Sim.T3.S_t3 i
  ∨ Sim.T4.S_t4Mul i
  ∨ Sim.T4.S_t4Shxd16 i
  ∨ Sim.T4.S_t4Shxd16M i
  ∨ Sim.T4.S_t4BtcM i
  ∨ Sim.Rmw.S_rmwAny i
  ∨ Sim.Rmw.S_rmwAny32 i
  ∨ Sim.BitCount32.S_bitCountAny32 i
  ∨ Sim.PushPop.S_p1 i
  ∨ Sim.PushPop.S_p1a32 i
  ∨ Sim.P2.S_p2BtcMR i
  ∨ Sim.Adx.S_adx i
  ∨ Sim.Rmw.S_rmwShiftNAll i

set_option linter.unusedVariables false in
/-- Group B (EXTEND-ABC §1.4): the disjunction of the landed B batches (string operations,
narrow rotates at safe literal counts, address size 32). -/
def S_B (i : Instr) : Prop :=
  False
  ∨ Sim.Rot816.S_rot816 i
  ∨ Sim.Addr32.S_addr32 i
  ∨ Sim.Rep.S_string i
  ∨ Sim.Rot816X.S_rot816X i

/-- Every proved scalar form, under the unchanged encoder `Enc.enc`. -/
def S_ext (i : Instr) : Prop := S_xmss3a20 i ∨ S_A i ∨ S_B i

/-- `S_xmss3a20` is contained in `S_ext`. Its statement and proof are fixed from E0. -/
theorem xmss3a20_le_ext : ∀ i, S_xmss3a20 i → S_ext i := fun _ h => Or.inl h

/-- Closes `∀ i, P i → S_ext i` (or `→ S_A i`, `→ S_B i`) when `P` is `S_xmss3a20` or a batch
predicate appended to `S_A` or `S_B`, wherever it sits (not `S_A`/`S_B` themselves, nor a
sub-batch of `S_xmss3a20`): the shape-independent embedding for a batch `P`. -/
macro "ext_embed" : tactic =>
  `(tactic| (intro i h; simp only [S_ext, S_A, S_B, h, true_or, or_true]))

end KrakenRefinement.Ext
