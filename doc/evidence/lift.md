# From Kraken's `step1` to the headline's `step1C` (stage LIFT, guard G4a generic part)

Modules: `KrakenRefinement/Lift/{Safe,Kinds,Step1,Check}.lean` (the generic lift) and
`KrakenRefinement/Headline/Step1.lean` (the headline corollary, the per-program checks, the
witnesses). Both are imported by the default target. Axiom audit: the block at the end of
`test/headline/Axioms.lean`.

## 1. The theorem in words

`headline` takes a Kraken run under `step1C`: Kraken's step with every successor at a canonical
pc and rsp. leanVM proves runs under Kraken's own `step1`. `eventually_step1C_of_step1`
(`Lift/Step1.lean`) says:

> For every code layout (`Host`) and every Kraken start state `s`: if Kraken proves
> `Eventually (step1 Host.exe) post s`, then `Eventually step1C post s` also holds, provided
> (1) every instruction address is canonical (`CodeFits`), (2) the program passes a syntactic
> stack-discipline check (`StackDiscipline Host.prog`), (3) every state satisfying `post` has a
> canonical pc and rsp, (4) every mapped byte of `s` is in `[2^13, 2^47 - 2^12)` (`DomMargin`),
> and (5) the start `rsp` is within 4 KiB of a mapped byte (`StackNear`).

The lift is generic: it is one theorem for every program and every postcondition, and it does not
look at the leanVM proof. A change to the x86-64 assembly changes only the program-dependent side
conditions: (1) and (2) of the lift (`CodeFits` is about `Host.addrOf`, so it depends on the program
and its layout too), plus `ProgIn` and `Encodable` for `headline_step1` (`Encodable` needs a linked
layout of the new program). Each is a fact about the concrete program and its layout, not about a
run (`stackCheck` for (2), the census for `ProgIn`, the layout proof for `Encodable`, whose second
half is (1)), and is re-established for the new program. No proof about a run changes. The stack
check has **not** been run on the assembly at leanVM 3a2085219b: its Kraken programs are not in this
build. That assembly adds one pattern absent from the vendored code, stack probes (`subq $4096,%rsp;
movq $0,(%rsp)` repeated, then a smaller `subq`, and a large `addq` before the epilogue pops).
`stackCheck` accepts that pattern on a small model program (a pinned test in
`test/headline/Axioms.lean`), so the check is expected to pass. That is an expectation, not a
result. (Stage COMPOSE has since run it in the kernel on the six 3a2085219b programs, on leanVM's
own definitions of them and on `verifyHost`'s program; all pass: `doc/evidence/compose.md`.)

Supporting evidence, also not the kernel check: a text scan of the 3a2085219b assembly
(`signatures-x86_64.s`, sha256 `1fcccc71a977…`) for every instruction that writes `%rsp`. It finds
11 `subq $n,%rsp`, all with `0 ≤ n ≤ 4096`, each directly after a `pushq` or a `movq $0, (%rsp)`
with no label in between; 5 `addq $n,%rsp`, each directly followed by `popq`; no other instruction
with `%rsp` as its destination operand; no `leave` or `enter`. So the `sub` and `add` clauses would
pass, and there is no frame-pointer prologue. The scan does not classify the remaining instructions,
so an instruction that `rspKind` puts in class `other` would not show up in it, and it does not
check that branch labels are defined.

`headline_step1 : RefinementStep1For Enc.enc S_xmss` (`Headline/Step1.lean`) is the headline
with that premise. `RefinementStep1For` is `RefinementFor` (`Statement/Main.lean`) with
`Eventually step1C post s` replaced by `Eventually (step1 Host.exe) post s`, plus hypotheses
(2) to (5). Hypothesis (1) needs no new premise, because it is the second half of `Encodable`,
which the headline already assumes. The corollary is `refinementStep1_of_refinement headline`.
`headline_ret` is the same theorem for the postcondition of leanVM's `Spec`, written as `Spec`
writes it: `st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data` with `r : Int64` and
`Q : MachineData → Prop`. Here (3) and (5) are discharged from `Canonical r.toBitVec` and
`rspOf s.data ∈ s.data.dmem`. `test/headline/Axioms.lean` pins this: an `example` transcribes
leanVM's `retOf` and `Spec` (Basic.lean at 3a2085219b) and passes `hspec m hP`, for
`hspec : Spec entry P Q`, to `headline_ret` unchanged.

The existing `eventually_step1C_of_inv_until` and `Headline/Lift.lean` are unchanged. The new
lift is proved through `eventually_step1C_of_inv_until`, with the invariant `LiftInv`. No existing
statement changed (`Statement/*`, `Headline.lean`, `Headline/Lift.lean` are untouched).

## 2. How the proof goes (what a reviewer needs to check the hypotheses against)

* **pc.** At an address where no directive has positive size, Kraken's step is the identity
  (`step1 s P = P s`). So in an `Eventually` derivation, a state that does not satisfy `post`
  either takes a real step at an instruction address, or only "steps" to itself.
  `pc_of_eventually` shows by induction on the derivation that a state which does not satisfy
  `post` and eventually reaches `post` is at `Host.addrOf k` for an instruction `k`. `CodeFits`
  makes that address canonical. A successor that satisfies `post` is covered by (3). The pc half
  needs no invariant.
* **rsp.** `rspKind` (`Lift/Kinds.lean`) classifies each instruction by what it does to `rsp`,
  the pc and the domain of the data memory. `safe_kind` proves, from Kraken's `Operation.interp`
  and for every class except `other`, what every successful outcome satisfies (`KindPost`). The
  `Safe` predicate (`Lift/Safe.lean`) counts failure leaves as satisfied, and
  `all_of_safe` combines it with the step proof. Every successful Kraken step keeps the domain of
  the data memory, so (4) holds along the whole run (`DomMargin.of_domEq`). The invariant is
  `StackTop` (rsp is at most 4 KiB above a mapped byte, so rsp < 2^47 and is canonical), and
  `StackNear` holds whenever the pc is at a `sub $n,%rsp`.
  * push and call: the new rsp is mapped.
  * pop and ret: the old rsp is mapped and the new one is 8 above it.
  * `keep`/`access`/`branch`/`jmp`: rsp and the domain are unchanged.
  * `sub $n,%rsp` (n ≤ 4096): it runs from a state where `StackNear` holds, so rsp − n does not
    wrap and stays at most 4 KiB above a mapped byte. `StackNear` holds there because the program
    check requires the directive before it to be an instruction that accesses memory near rsp
    (`Establishes`), and requires that no label shares its address. So control reaches the `sub`
    only by falling through from that access. `eq_of_addrOf_eq_instr` makes "only by falling
    through" precise: a jump target is a label address, and an address shared with an instruction
    whose predecessor is an instruction belongs to that instruction alone.
  * `add $n,%rsp`: the program check requires the next instruction to be an `Establishes`
    instruction or `ret`. Suppose the successor does not satisfy `post`. It is still in the
    `Eventually` derivation, so it takes a successful step (`exists_of_all`). That step's
    `KindPost` puts rsp near a mapped byte.

## 3. The hypotheses: why a Linux process meets them, and why each is needed

| Hypothesis | Holds for a Linux process because | Needed because |
|---|---|---|
| `CodeFits` | the text segment is in the lower canonical half; it is already a conjunct of `Encodable` | argument below |
| `post → CanonSucc` | a function returns to a canonical return address (the caller's), and rsp_entry + 8 is canonical under (4) and (5) | **Lean counterexample** `lift_needs_canonPost` |
| `DomMargin` | `vm.mmap_min_addr` (65536 by default ≥ 2^13) keeps the bottom unmapped; x86-64 `TASK_SIZE` is `2^47 − 4096`, so the top page below 2^47 is never mapped | **Lean counterexample** `lift_needs_margin` (upper part); lower part: see below |
| `StackNear` | at a function entry rsp points at the return address, which `call` wrote, so it is mapped. A run of a `Spec` that ends with the function's `ret` also shows it: that `ret` reads the 8 bytes at the entry rsp, and Kraken's read fails on unmapped bytes (`retOf` itself uses `getD 0` and does not require them mapped) | argument below |
| `StackDiscipline` | frame-pointer-free compiler output moves rsp by push/pop/call/ret and immediate `sub`/`add` in prologues and epilogues; checked per program (§4). Frame-pointer code fails the check (§6) | argument below |

**`lift_needs_canonPost`** (`Headline/Step1.lean`, on the leaf of `Statement/Witness.lean` at its
`ret`): rsp = `0x7FFF_0000_1000` and the 8 bytes there hold `2^47`. The leaf passes the program
check, the domain satisfies `DomMargin`, rsp is mapped (`StackNear`), and `CodeFits` holds
(`leaf_codeFits`). Kraken proves `Eventually (step1 Host.exe) (pc = 2^47)`, while
`Eventually step1C` of the same postcondition is refuted. This is issue I-1a: Kraken accepts a
return to a non-canonical address.

**`lift_needs_margin`** (same leaf, at its `push`): rsp = `2^64 − 2^47` (canonical, the lowest
upper-half address), and the 16 bytes around it are mapped. `push` moves rsp into the
non-canonical gap and `pop` moves it back, to a postcondition whose pc and rsp are canonical. The
program check, `post → CanonSucc` and `StackNear` hold, and `DomMargin` fails. Kraken proves the
`step1` run, and the `step1C` run is refuted. This counterexample maps non-canonical addresses,
which a process cannot do. The upper margin is needed even with canonical memory only, for the
following reason (argument, not formalised). With bytes `[2^47 − 8, 2^47)` mapped and
rsp = `2^47 − 8`, the discipline-respecting sequence `pop %rax; push %rax` passes through
rsp = `2^47` and returns to `2^47 − 8`. The margin's upper bound rules out exactly this.
The **lower** bound `2^13` is used by the proof to rule out wrap-around below 0. Examples are a
`sub` from a small rsp, and an access `j(%rsp)` that wraps to a small mapped address. Wrapping
below 0 lands in the canonical upper half, so the lower bound may not be necessary for the
statement. It was not shown necessary, and a more careful proof could drop it. It costs nothing
on Linux (`mmap_min_addr`).

**`CodeFits`** (argument). Take a `Host` whose layout puts a one-byte `nop` at `2^47 − 1` and a
`ret` at `2^47`, with the 8 bytes at a lower-half rsp mapped and holding a canonical return
address. The program passes the check, the domain satisfies the margin, rsp is mapped, and the
post "pc at the return address" is canonical. Kraken's `step1` proves `nop` then `ret`. `step1C`
fails at the `nop`, whose successor pc `2^47` is not canonical. This is the pc half of I-1a: on
hardware the fetch at `2^47` faults.

**`StackNear`** (argument). Take the program `push %rbx; sub $4096,%rsp; add $4096,%rsp; ret`,
which passes the check. Start at the `sub` with an empty data memory (so `DomMargin` holds
vacuously) and rsp = `2^64 − 2^47 + 8`, a canonical value. `sub` moves rsp into the
non-canonical gap and `add` moves it back. The postcondition "pc at the `ret`, rsp =
`2^64 − 2^47 + 8`" is canonical. Kraken's `step1` proves both steps (neither touches memory), and
`step1C` fails at the `sub`.

**`StackDiscipline`** (argument). Each clause rules out a run of the same kind:
* `mov %rax,%rsp; mov %rbx,%rsp` with rax = `2^47`. This is the `other` class. The run touches no
  memory, the end state is canonical, and the intermediate rsp is not canonical.
* `add $8192,%rsp; sub $8192,%rsp` near the top of the stack region. This breaks the `add`
  lookahead and the `sub` lookbehind.
* A loop `L: sub $4096,%rsp; dec %rcx; jnz L` with rcx = 2^52 on entry. It touches no memory.
  After 2^52 iterations rsp has moved by 2^52 · 2^12 = 2^64, so it is back at its start value and
  the end state is canonical. On the way it passes through the non-canonical gap: from a
  lower-half rsp_0, rsp is in `[2^47, 2^64 − 2^47)` once the iteration count exceeds
  `(rsp_0 + 2^47) / 4096`. The label at the `sub` breaks only the lookbehind.
* The last clause, that every jump target is a defined label, is different. It is used by the
  proof but not shown necessary. Kraken resolves an undefined label to address `-1`
  (`getD (-1)` in `Executable.labels`). The proof needs to know that a jump never lands on a
  `sub`, and with an undefined label that holds only if no instruction sits at `-1`. The check
  rules the case out syntactically.

None of the first three programs is formalised.

## 4. The program condition on the vendored programs

`stackCheck p` is decided by `decide +kernel` (`stack_*` in `Headline/Step1.lean`), and
`stackDiscipline_of_check` is its soundness proof. It holds on all eight vendored function bodies
(`<p>Fn.code`), on `sixHost`'s program (`stack_sixHost`) and on the six single-function host
programs (`stack_<p>Host`). Counts of each class, from `#eval` (the kernel check is the
`decide +kernel`; the counts are informational):

| Function | instrs | push | pop | call | ret | sub rsp | add rsp | access | jcc/jmp | keep | other | `stackCheck` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| memcpy | 27 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 6 | 20 | 0 | true |
| memset | 26 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 6 | 19 | 0 | true |
| keccak_f | 615 | 6 | 6 | 0 | 1 | 1 | 1 | 148 | 1 | 451 | 0 | true |
| Hasher::update | 103 | 6 | 6 | 3 | 1 | 1 | 1 | 14 | 6 | 65 | 0 | true |
| Hasher::finalize | 82 | 4 | 4 | 6 | 1 | 1 | 1 | 21 | 2 | 42 | 0 | true |
| LayerSignature::read | 182 | 6 | 6 | 4 | 1 | 1 | 1 | 36 | 20 | 107 | 0 | true |
| xmss_verify | 214 | 10 | 6 | 17 | 1 | 1 | 3 | 33 | 5 | 138 | 0 | true |
| wots_leaf | 570 | 6 | 6 | 27 | 1 | 1 | 1 | 191 | 23 | 314 | 0 | true |

xmss_verify needs the `cmp` form of `access` and the `ret`/access lookahead after `add`. It has
`addq $16,%rsp` followed by `cmpb $1,112(%rsp)`.

The headline gives nothing for xmss_verify and wots_leaf at their ELF layout (issue I-2). Their
check is recorded for when a layout exists.

## 5. Non-vacuity

* **Leaf** (`Witness.leaf_eventually_step1C_generic`): every hypothesis holds on the leaf
  `push %rbx; pop %rbx; ret` from `d0`. The checks are `leaf_codeFits` by kernel decision,
  `leaf_stack`, `leaf_domMargin`, `leaf_stackNear` and `leaf_post_canon`. The lift turns Kraken's
  plain `leaf_eventually_step1` into `Eventually step1C leafPost`, re-deriving
  `leaf_eventually_step1C` of `Statement/Witness.lean` without a hand-written invariant.
* **Start states** (`start_lift_hyps`): on `sixHost`, each of the six start states of
  `Programs/Start.lean` has an `R` partner (for every choice source with an inhabited state
  type). Each also satisfies the program condition, `DomMargin` (`startMem_domMargin`, every
  mapped byte is in `[0x2001c8, 0x7FFF_0000_8000)`) and a mapped rsp (so `StackNear`, and the
  `headline_ret` premise). The 8 bytes at rsp hold the return address `0x2015c0`
  (`startMem_ret_load`), which is canonical. `Axioms.lean`
  instantiates `start_lift_hyps` at Sail's `trivialChoiceSource`. What is left for
  `headline_step1`/`headline_ret` on these states is the Kraken run itself. No whole-function run
  is proved here; leanVM's proofs would supply it. (`start_lift_hyps` does not restate `ProgIn`
  and `Encodable`; on `sixHost` they are `sixHost_progIn` and `six_encodable`.)
* **Since stage COMPOSE (2026-12-08)**, for the 3a2085219b generation on `verifyHost`:
  `start990_lift_hyps` (`Headline990/Step1.lean`) states the same facts, `ProgIn` and
  `Encodable` included, for the six start states of `Programs3a20/Start.lean`, and leanVM's proofs
  do supply the run: `memcpy_reached`, `memset_reached`, `keccakF_reached` and `verify_reached`
  (`compose/Compose/Witness*.lean`) are model runs to the return from four of those states,
  obtained by composing `headline_990_ret` with leanVM's contracts (`doc/evidence/compose.md` §3).

## 6. What is not done

* No leanVM proof is composed with `headline_step1`. leanVM's `Spec` proofs are not in this
  repository's build. `headline_ret` takes their postcondition verbatim (pinned by the
  transcribed-`Spec` example). `Spec` quantifies over the leanVM
  `Host` and the start memory, and its precondition `P m` would have to imply `DomMargin`, a
  mapped rsp and a canonical return address; this is not checked here.
  **Since stage COMPOSE (2026-12-08)** this is done for leanVM PR #990's head 3a2085219b
  (`compose/`, a separate Lake package that imports leanVM's proofs from prebuilt `.olean` files;
  `doc/evidence/compose.md`). Of the three conditions on `P m`: a mapped rsp is
  discharged from leanVM's `StackOk` (`rsp_mem_of_stackOk`); `DomMargin` and a canonical return
  address are not implied by leanVM's preconditions and stay hypotheses of the composed theorems
  (`spec_refines`, `<f>_refines`, `verify_refines`); they are shown satisfiable jointly with
  leanVM's preconditions on synthetic start states (`*_nonvacuous`). Nothing is composed for the
  ae850bda programs.
* The necessity of `CodeFits`, `StackNear` and `StackDiscipline` is argued in prose, not
  formalised. The lower margin bound and the defined-label clause are used by the proof and not
  shown necessary.
* The discipline is syntactic and conservative. A program that moves rsp in any other way
  (`lea`/`mov` into rsp, `and $-16,%rsp`, `sub` after a label, `sub` of more than 4 KiB without
  probes) fails the check, even if it is harmless. The most common such program is a
  frame-pointer build: the prologue `push %rbp; mov %rsp,%rbp; sub $N,%rsp` fails, because the
  instruction before the `sub` is a `mov` (class `keep`, not an access), and the epilogue's
  `leave` or `mov %rbp,%rsp` is class `other`. Neither the vendored code nor the 3a2085219b
  assembly uses a frame pointer. Accepting such code would need the `sub` lookbehind to skip
  label-free `keep` instructions and a rule for restoring rsp from rbp.

## 7. Axioms

`timeout 1800 lake env lean test/headline/Axioms.lean` checks with `#check_std_axioms` (an error
unless the axioms are within `propext`, `Classical.choice`, `Quot.sound`):
`eventually_step1C_of_step1`, `stackDiscipline_of_check`, `refinementStep1_of_refinement`,
`headline_step1`, `headline_ret`, the fifteen `stack_*` checks, `leaf_eventually_step1C_generic`,
`start_lift_hyps`, `lift_needs_canonPost` and `lift_needs_margin`. Three `example`s pin the stated
types of `eventually_step1C_of_step1` and `headline_step1`, and that `headline_ret` accepts a
transcribed leanVM `Spec`. Thirteen `stackCheck` examples, decided by the kernel, pin that the
check rejects a violation of each clause, each in isolation (a `sub` with no access before it,
`sub $4097`, two `sub`s in a row, a negative `sub`, a label at a `sub`, a `mov` into rsp, an
`add` followed by neither an access nor `ret`, a `jmp` to an undefined label, a `sub` after an
access at `4097(%rsp)`), the accepting neighbours of the last two (a `jmp` to a defined label,
an access at `4096(%rsp)`), and that it accepts the stack-probe pattern. The older example of an
`add` followed by a `sub` also violates the `sub` clause, so it does not pin the `add` clause
alone; the `add`-then-`mov` example does. No `sorry`, `axiom`, `native_decide`,
`bv_decide`, `implemented_by` or `extern` in the new modules.

## 8. Extension: `StackDisciplineX` (stage EL, 2026-12-08)

Modules: `KrakenRefinement/Ext/Lift/{Kinds,Step1,Check,Headline}.lean` (`doc/design/EXTEND-ABC.md`
§2.6, decision D-R (a)). The modules of §1-7 are unchanged (byte-identical, same `.olean.hash`).

* `rspKindX` keeps `rspKind`'s class wherever it is not `other` and classifies, through
  `extraKind`, `mul`, `imul1`, `mulx` (neither destination `rsp`-based), `rcl`, `rcr` (destination
  not `rsp`-based), `movs`, `stos` (with and without `rep`) and the ten AVX operations of `avxKeep`
  as `keep`, and an indirect `jmp` through a register or memory (operand size 64) as the new class
  `jmpInd` (`rsp` and the domain kept, pc unconstrained). `safe_kindX` proves each class's
  guarantee from Kraken's `Operation.interp`/`AvxOperation.interp`; for `rep` strings by induction
  over `repeatString` (`safe_repeatString`) and the address-size-32 count-0 case of `repString`.
* `StackDisciplineX` is `StackDiscipline` over `rspKindX` plus one clause: an indirect `jmp`
  directly follows an `Establishes` instruction. `stackDisciplineX_of : StackDiscipline p →
  StackDisciplineX p`. `eventually_step1C_of_step1X` is the lift of §1 with `StackDisciplineX`;
  its invariant asks for `StackNear` at every `sub` and every indirect `jmp` (`AtNeed`).
* `stackCheckX` decides it (`stackDisciplineX_of_check`). It accepts
  `push %rbx; mul %rbx; rep movsb; pop %rbx; jmp *%rax` (`stackCheckX_witness`), which `stackCheck`
  rejects, and `mul %rbx; ret`. Kernel-decided guards pin the rejections: a jump-table `jmp` after
  a `mov`, `push; add $8,%rsp; jmp *%rax`, an indirect `jmp` at directive 0 or after a label, an
  indirect `jmp` at operand size 32, `mulx` and `rcl` into `rsp`, and `addps` (not `avxKeep`).
* `headline_ext_step1X : RefinementStep1XFor Enc.enc S_ext` and `headline_ext_retX`; the old
  `headline_step1`, `headline_990_step1`, `headline_ret` and `headline_990_ret` statements are
  re-derived from it (`headline_step1_of_ext`, `headline_990_step1_of_ext`, `headline_ret_of_ext`,
  `headline_990_ret_of_ext`; `test/headline/Axioms.lean` checks by `rfl` that the last two have
  the old theorems' types). `headline_ext_step1X_hyps` discharges its program and start-state
  premises on the six start states of `verifyHost`.

Not done at EL: the joint witness of EXTEND-ABC §2.3 (6) (every premise of `headline_ext_step1X`
on the witness program, with an `Eventually (step1 Host.exe)` run through `mul` and `rep movsb`)
needed `mul`, `rep movsb` and `jmp r64` in `S_ext` (stages E2, E6, E4); only its `stackCheckX`
part was here. It landed with E6: `headline_ext_step1X_joint` and `headline_ext_retX_joint`
(`KrakenRefinement/Ext/RepJointWitness.lean`; EXTEND-ABC "Stage E6 as landed"). Stage E10 added
`headline_extX_step1X : RefinementStep1XFor Enc.encX S_extX`
(`KrakenRefinement/Ext/Lift/HeadlineX.lean`). Jump-table `jmp`s and `add $n,%rsp; jmp *%reg` tail
calls stay outside the step1 route.
