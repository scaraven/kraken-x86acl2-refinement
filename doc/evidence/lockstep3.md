# Three-way lockstep: Kraken `step1`, Kraken's interpreters, x86isa (Stage D item 2, DESIGN §5.3 M3)

Code: `KrakenRefinement/Check/*.lean` (proved Bool checkers), `test/lockstep3/` (harness, drivers,
results). Kraken: fork 6930e39c (`.lake/packages/Kraken`). Model: the vendored x86isa Sail
model, `runN`. Runs of 2026-12-07/08 on a 48-core host shared with other jobs.

## What one checked step is

For each executed Kraken step from `(s, σ)` (with `R s σ` at the start, checked by `checkR`):

1. **Kraken `step1`.** The harness builds the tree `Executable.step Host.exe s .done labels`
   (`step1 Host.exe s P` is `Effects.All P` of it by `rfl`: `Check.step1_eq_all`). It searches the
   tree's leaves (`Check.findLeaf`, `Check.leafList`, `Check.anyFail`). `undefined` Booleans and
   flags are enumerated. `undefined` words are tried at 0, at all-ones, and at every GPR and zmm
   value of the model successor σ'. For check (a) and for the failure search (`anyFail`), the
   hashes Kraken's interpreters use are also tried. They are not candidates in the search of
   check (b). If a failure leaf is reachable (`anyFail = true`, so `step1C` is false by
   `not_step1C_of_anyFail`), the run stops: the step carries no obligation.
2. **Kraken's interpreters.** These are Kraken's `Executable.eval.handleEffects` on the step tree
   (resolving `undefined` with `hash` of the block-start registers, as `eval` does) and the fuzz
   runner's real `evalEffects` (`KrakenRunnerX64.lean:104`, reached through the bridge module
   `test/lockstep3/Lockstep3/Runner.lean`, which uses `import all`) on the directive, with hashes
   0, all-ones and `hash s.regs`. The total mirrors `handleEffectsT`/`evalEffectsT` run on the
   same inputs. At every block start, the real `Executable.eval` runs over the whole block and is
   compared with `evalT` and with the step-by-step chain. A block starts at the run's start and
   after every jump that eval's handler takes, including a jump, call or `ret` whose target is the
   fall-through address. The harness detects a taken jump as `evalChain` does: it runs eval's
   handler on the directive's tree with the jump continuation marked. Before round 1 the harness
   started a new block only when the successor pc differed from the fall-through address. That
   missed the generated `ret` programs, where the return address is the fall-through address
   (review R1-6). The rows were rerun with the fix (see Results).
3. **x86isa.** `runN n σ`, where `n` is the number of model instructions the directive encodes to
   (1, or the number of NOPs of a padding directive). It runs under three `SailChoice` sources:
   trivial, all-ones, random (seeded). σ₀ is `userState` plus only what R names: the GPRs,
   zmms, rflags and rip of `s`; the code bytes `codeList Enc.enc hints` (instruction bytes only,
   no data-directive bytes); and the `dmem` bytes at the addresses `L` of R's `dmem` clause.

Checks:
- **(a)** eval's handler result and every runner result are leaves of the `step1` tree. The
  mirrors equal the originals, and the block-level `eval` = `evalT` = chain.
- **(b)** some leaf `s'` passes `checkR (codeList Enc.enc hints) L s' σ'`, `sameDomB L s s'`
  and `frameB L s σ σ'`. These are the proved checkers. `Check.stepSim_at_of_checks` turns
  `findLeaf … = some s'`, `runN n σ = some σ'` and these three `true`s into the conclusion of
  `StepSimFor` at `(s, σ)` (`∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R s' σ' ∧ Frame s σ σ' ∧
  SameDom s s'`) for every `Q` that `step1C s` guarantees. `CanonSucc s'` is counted
  separately. The run continues from `(s', σ')`.
- **(c)** when (b) holds but eval's own (hash-resolved) leaf is not R-related, the step is
  counted as demonic `undefined` (expected). When no leaf is R-related, the run stops. The step
  is recorded with the probe leaf that has the fewest violated clauses, as a soundness-bug
  candidate.

### The checkers decide the compiled clauses

Every clause of R, and `Frame` and `SameDom`, is decided by a Bool function in
`KrakenRefinement/Check/Clauses.lean`, with a soundness lemma stated against the compiled
`Statement` definitions:

| clause | checker | lemma |
|---|---|---|
| `RegsAgree` | `regsAgreeB` | `regsAgree_of` |
| `FlagsAgree` | `flagsAgreeB` | `flagsAgree_of` |
| `PcAgree` | `pcAgreeB` | `pcAgree_of` |
| `MemAgree` over `L` | `memAgreeB` | `memAgree_of` |
| `CodeAt` | `codeAtB (codeList E hints)` | `codeAt_of` (via `mem_codeList`) |
| `CodeDisjoint` | `codeDisjointB` | `codeDisjoint_of` |
| `UserMode64` | `userMode64B` | `userMode64_of` |
| `R` (all clauses) | `checkR` | `r_of_checkR` |
| `Frame` | `frameB` | `frame_of` |
| `SameDom` | `sameDomB` | `sameDom_of` |
| `Encodable`, `CodeFits` | `encodableB`, `codeFitsB` | `encodable_of`, `codeFits_of` |
| leaf search | `findLeaf`, `leafList`, `anyFail` | `findLeaf_sound`, `leaf_of_mem_leafList`, `fails_of_anyFail` |

`ExtHashMap` domains are compared without listing keys: `coversB` erases the named keys and
tests `isEmpty` (`Check/Map.lean`, `mem_of_coversB`, `getElem?_eq_of_eraseAll_eq`). There is no
`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in
`KrakenRefinement/Check`. The axiom audit `timeout 600 lake env lean test/lockstep3/Axioms.lean`
throws on any axiom outside the standard three. Its output: every listed lemma depends on
`[propext, Classical.choice, Quot.sound]`, and `codeFits_of` on `[propext, Quot.sound]`.

## Results

All tables in `test/lockstep3/results/*.md` are produced by `test/lockstep3/regen.sh`. It unpacks
the stored rows `test/lockstep3/results/*.jsonl.gz` and runs `summarize.py` (modes `forms`, `xmss`,
`mutations` and `cells`) and `cccount.py` on them. The `cl` count split also reads
`test/lockstep3/results/clcounts.tsv`, the output of `ClCount.lean`. Mutation rows carry the field `kmut`, which
`RunForms.lean`/`RunXmss.lean` write when `L3_KMUT` is set.

Round 1 of review changed the harness in two ways. Kraken's block starts now follow eval after a
taken jump to the fall-through address (R1-6). The model-side mutations `mframe` and `merr` are
new (R1-7). The census-form and leanXMSS rows were rerun with the new code and replaced:
`forms.jsonl.gz` has 3,232 rows and `xmss.jsonl.gz` has 108. Compared with the stored rows,
ignoring `ms` and the new counter `jumps_to_fall`, 3,196 of 3,232 form rows and all 108 leanXMSS
rows are identical. The 36 that differ are the `ret a64 w64` rows, and they differ only in
`block_eval`: 10 blocks (all equal) instead of 1. `jumps_to_fall` is 0 in every leanXMSS row.
The directed rows are not rerun. Their programs contain no jump except `jcc` to a label past a
`nop`, and a rerun of `jcc a64 w64 label` (576 rows) reproduces the stored rows exactly. The
mutation rows were also rerun.

`summarize.py` counts a run as bad in any of these cases: a counter or a failure record says so,
`R` fails at the start, `encodableB` is not true, or the stop reason is not one of "stop pc
reached", "max_steps" and "kraken step1 false". Before round 1, a model fault where Kraken
steps showed only in the stop reason (R1-1). Now it is also a (b) failure with a failure record.
All 16,134 form rows and 108 leanXMSS rows have a benign stop reason: 16,131 "stop pc reached"
and 3 "kraken step1 false" among the form rows, and "stop pc reached" or "max_steps" among the
leanXMSS rows. `encodable` is true in every row, and `bad_runs` is 0 in every table.

### Totals

| suite | runs | Kraken steps | model steps | steps with `undefined` | (a) eval leaf / runner leaf | (b) R-related leaf | (c) demonic | no R-related leaf | mirrors / block eval differ |
|---|---|---|---|---|---|---|---|---|---|
| census forms | 3,228 | 35,424 | 35,514 | 10,194 | 35,424 / 96,957 pass, 0 fail | 35,424 pass, 0 fail | 5,378 | **0** | 0 / 0 (6,132 blocks) |
| directed flag forms (pass 2) | 11,196 | 114,810 | 114,810 | 60,120 | 114,810 / 335,700 pass, 0 fail | 114,810 pass, 0 fail | 32,721 | **0** | 0 / 0 (13,845 blocks) |
| short cells, ext mode (pass 3) | 1,170 | 11,700 | 11,700 | 7,110 | 11,700 / 35,100 pass, 0 fail | 11,700 pass, 0 fail | 4,045 | **0** | 0 / 0 (1,170 blocks) |
| zero-count cells, cnt0 mode (round 1) | 540 | 5,400 | 5,400 | 0 | 5,400 / 16,200 pass, 0 fail | 5,400 pass, 0 fail | 0 | **0** | 0 / 0 (540 blocks) |
| leanXMSS | 108 | 167,793 | 167,805 | 50,928 | 167,793 / 474,327 pass, 0 fail | 167,793 pass, 0 fail | 25,463 | **0** | 0 / 0 (9,744 blocks) |

`CanonSucc` failed on 0 found leaves. The runner returned `none` on 9,315 (forms) and 29,052
(leanXMSS) calls: these are directives that jump (the runner has no jump handler) and failure
leaves. `eval_error` (eval's handler failing where `step1` holds) was 0. **No soundness-bug
candidate was found, so there is no reproducer to minimise.**

### (iii) Random programs per census form

There are 90 form keys in `test/census/results/forms-llvm.tsv`; the operand size is part of the
key. Each run has K = 10 instances of the form with random operands (edge-biased register
values, random flags). The text is parsed by Kraken's own parser. The harness records every
generated instruction whose key differs from the requested one, apart from the `nop`/`ret`
helpers; there were none in any run. Each form gets 12 start states (seeds),
each under the three choice sources: `run.py forms --jobs 14 --nstates 12 --k 10`.

- 89 of 90 forms meet "≥ 100 steps of the form, ≥ 10 start states, all three choice sources".
  Most have 360 steps of the form over 12 states. The exception is `nopalign a64 w64 16,none`:
  240 steps over 8 states. Four of its generated programs put an `.align` where it needs no
  padding. `mkHost` refuses them, because they have an instruction of size 0 (issue I-2), so
  they are not run.
- Three runs (`mov a64 w64 r64,m[reg+idx*1+0]`, one start state × 3 choice sources) stopped at
  step 0. A `(%rsp,%r13,1)` load reaches above the mapped stack, a failure leaf is reachable,
  so `step1C` is false and no obligation exists. The model faults there too. This is a
  generator limitation, kept as is.
- **The (form × flag class) target is not met in general.** The flag class of a step is the
  model's CF/ZF/SF/OF after the step, for forms that write flags, and the flags the step reads
  (unchanged by it) for `jcc`/`cmovcc`/`setcc`. The condition code of a reader (16 per form,
  drawn at random per instance) is not part of the cell. `test/lockstep3/cccount.py` reports it
  separately; see "Condition codes" below. Forms that neither write nor read flags have
  the single class `-`. **88 of 316 observed (form × class) cells** meet ≥ 100 steps, ≥ 10
  states and 3 choice sources. Most of the others are rare outcomes (for example `add` with
  OF=1, or particular CZSO combinations for `cmovcc`) seen in 1–9 states. Reaching all cells
  needs directed generation of operands per class. The list of cells below the target is in
  `test/lockstep3/results/forms.md`. Pass 2 adds that generator; see the next section.

### (iii-b) Directed operands per flag class (pass 2)

`test/lockstep3/Lockstep3/Directed.lean`, `RunDirected.lean`; `run.py forms --directed --jobs 44 --perclass 12 --k 10`.
Only the 44 census forms whose mnemonic writes or reads flags are run. Each start state is aimed
at one target class (CF, ZF, SF, OF):
- Flag readers (`jcc`, `cmovcc`, `setcc`) do not change flags. For them the start flags are set
  to the target and the instances are those of the random generator.
- For flag writers, a search chooses operand values so that `flagsOf`, a small estimate of each
  mnemonic's flags, gives the target. The values go into unused registers, distinct heap or
  stack slots, or the immediate. A register or slot an earlier instance wrote is solved with its
  value fixed. The start flags are also the target, which covers `inc`'s kept CF, `rol`'s SF/ZF
  and zero counts. The program contains only instances of the form: `other_forms` is empty in
  all 11,196 runs. Immediates are never 0, because `$0` is a separate census key (`imm:0`).
- `flagsOf` only steers the generator and is not trusted. The class recorded is the one x86isa
  computes, and every step goes through the same checks (a)/(b)/(c). A flag the architecture
  leaves undefined is a wildcard in the search, and the model's choice source decides it.
- Each form runs 12 start states for each class the search reaches (`L3_LIST=1` lists them;
  for example `xor`/`and`/`test`: 3 classes, `add r64,r64`: 9, readers and `rol`: 16), each under
  the three choice sources, with K = 10 instances. Steps that land in the run's target class:
  82–100 % for add/sub/cmp/logic, 100 % for readers, `inc` and `rol $1`. For forms with an
  undefined flag the figure is 24–62 % (`imul` 24 %, shifts and rotates by more than 1 about
  45 %): the other steps take the choice source's value of that flag (table in
  `test/lockstep3/results/directed.md`).

Results (`test/lockstep3/results/directed.md`, rows in `test/lockstep3/results/directed.jsonl.gz`): 114,810 steps, all
passing (a) and (b), 0 mirror or block differences, and 32,721 demonic (c) steps. **0 steps had
no R-related leaf.** The directed runs alone: 224 of 311 observed (form × class) cells meet ≥ 100
steps, ≥ 10 start states and 3 choice sources. Together with the random runs of (iii)
(`test/lockstep3/results/forms-combined.md`, both row sets in one directory), **271 of 361 observed cells** meet the target (the denominator is the observed cells; see (iii-d)):
- **81 cells fall short only by the number of choice sources.** Each has ≥ 100 steps and ≥ 10
  states. All 81 differ in a flag x86isa leaves undefined: OF of `shl`/`shr`/`rol`/`shrd` by a
  count other than 1, or SF/ZF of `imul`. The trivial source sets that flag to 0 and the all-ones
  source to 1, so one of them can never produce the cell. `test/lockstep3/choicecheck.py`
  checks this rule on the rows. 77 cells miss exactly the source that disagrees with the cell's bit. The other
  4 are `imul` cells with SF ≠ ZF, seen only under the random source. All 81 match the rule.
- **9 cells fall short otherwise**: `nopalign` (I-2, see above); `add`/`sub`/`cmp r64,imm:int` with
  C1·O1 combinations (3–6 steps, from random runs only, because the directed search did not reach
  them); `shl r64,cl`/`shl r64,imm8:int` C1Z1 (58–67 steps); `shrd` C1Z1S0O1 (45 steps, 3 states);
  `shr r64,cl` C0Z1S1O1 (30 steps, 1 state: a zero count keeps random start flags).
- Disclosed: the first directed batch had two generator bugs, which I fixed before the rerun.
  (1) For `(%rsp,idx,1)` with an index up to 0xff, the preset slot reached past the mapped stack.
  The start state then held `dmem` keys outside `L`, so `R` failed at step 0 (9 runs of
  `xor r64,m[reg+idx*1+0]`, all reported as "start state not R-related"). Indices are now
  < 0xf0. (2) The search could choose immediate 0, so 624 runs contained instances of
  another key (`imm:0`). I reran the 8 memory forms and the 11 `imm:int` forms with the fixed code and
  replaced their rows. The rows of the other 25 forms come from the first batch: they depend on
  neither fix, and a rerun of `shl r64,cl` reproduces its stored rows exactly (36/36; also
  18/18 and 9/9 for one rerun form of each fix).

### (iii-c) The eight short cells, ext mode (pass 3)

`Directed.pickValX`, `RunDirected.lean` with `L3_CELLS`;
`run.py forms --directed --cells test/lockstep3/cells-pass3.tsv --jobs 7 --perclass 30 --k 10`.
The search of (iii-b) did not reach eight of the nine short cells (all but `nopalign`). The ext
mode runs only the listed (form, class) cells and changes the generator in three ways:
- `pickValX` adds four value cases to `pickVal`'s five: values tied to the shift count `m`
  (`2^(w-m)`, `2^(m-1)`, `2^m`, …; a zero `shl` result with CF set needs `a = k·2^(w-m)`, a zero
  `shrd` result with CF set needs `a ∈ [2^(m-1), 2^m)` and `b ≡ 0 mod 2^m`), values within `2^31`
  of `2^63`, values in the negative 32-bit immediate range, and small odd multiples of powers of two.
  With a negative immediate, a value just above `2^63` gives `add`'s C1·O1 and one just below
  `2^63` gives `sub`/`cmp`'s.
- The `cl` count is also drawn as 0 or 64 (a count of 0 mod 64 keeps the start flags, which are
  the target).
- The search makes 4000 tries instead of 400.
Default-mode runs are unchanged: `ext` is a parameter that defaults to off. A rerun of
`shl r64,cl` in default mode with `L3_PERCLASS=1` reproduces its 36 stored rows (source text
and stats). Ext rows use their own seed range (offset 5555, not 7777) and carry `"ext": true`.
A cell listed n times in the file gets n × perclass start states: `shl r64,cl` twice,
`shr r64,cl` four times, `shrd` twice.

Results (`test/lockstep3/results/cells.md`, rows in `test/lockstep3/results/cells.jsonl.gz`): 1,170 runs and 11,700 steps,
all passing (a) and (b), with 0 mirror or block differences and 4,045 demonic (c) steps. **0 steps had no
R-related leaf.** With all three row sets in one directory (`test/lockstep3/results/forms-combined.md`), **277
of 361 observed cells** (as of pass 3; 292 of 376 with round 1, see (iii-d)) meet ≥ 100 steps, ≥ 10 states and 3 sources. Of the other 84:
- 83 fall short only by choice source: the 81 of (iii-b), plus the two `shl r64,imm8:int` C1Z1
  cells, whose OF is undefined. In the combined table these two have 949 and 977 steps over 81
  states (890 and 910 steps over 60 states from the ext rows alone).
  `choicecheck.py` on the combined rows: all consistent (imul 8, rol 16, shl 40, shr 18, shrd 1).
- `nopalign` (I-2).
- The other six cells meet the full target from the ext rows alone (table in `test/lockstep3/results/cells.md`).
  How each cell is reached matters. `shr r64,cl` C0Z1S1O1 is reachable only with a zero count, so
  all its 1,290 steps are flag-keeping steps.
  For `shl r64,cl` C1Z1S0O0 (550 of 700 steps with a nonzero count) and `shrd` C1Z1S0O1 (299 of
  749), the third choice source comes from count-0 programs. Their nonzero-count steps alone are
  choice-limited, because OF is undefined. `ClCount.lean` recomputes each program's count
  from its seed. The regenerated source matches the stored text for all 240 `cl` programs.

### (iii-d) Zero-count cells of the `cl` forms (round 1)

The coverage denominator is the set of **observed** cells: (form, class) pairs that occur in
some row. The cell definition counts a flag-keeping step, such as a `cl` shift by a count that
is 0 mod 64, in the class of its start flags. Every one of the 16 classes is therefore
reachable for `shl r64,cl`, `shr r64,cl` and `shrd r64,r64,cl`. The rows of passes 1–3 contained
12, 9 and 12 of them. The 15 missing ones, all with ZF=SF=1 or (for `shr`) SF=1, arise only
from a zero count. The default generator never draws count 0, and the ext mode ran only the
listed cells (review R1-2). `cells-pass4.tsv` lists them. `run.py forms --directed --cells
test/lockstep3/cells-pass4.tsv --cnt0 --seed 2 --jobs 3 --perclass 12 --k 10` runs them, with
every count drawn as 0 or 64 (`L3_CNT0`, rows tagged `"cnt0": true`, seeds from `L3_SEED=2`).
The run took 950 s wall and 2,005 s summed.

Results (`test/lockstep3/results/cells-cnt0.md`, rows in `test/lockstep3/results/cells-cnt0.jsonl.gz`): 540 runs, 5,400 steps,
all passing (a) and (b), 0 mirror or block differences, 0 `undefined` steps, and 0 demonic steps.
Each of the 15 cells has 360 steps over 12 states under all three sources. All three row sets
plus these (`test/lockstep3/results/forms-combined.md`): **292 of 376 observed cells** meet the target. The
other 84 are the 83 choice-limited cells and `nopalign`.

**Not covered: 28 reachable zero-count cells of the immediate shifts** (re-review R2, R1-2 carried). The same flag-keeping argument applies to the five `imm8:int` shift forms: an immediate that is 0 modulo the count mask (64, 128, 192 at 64 bits; a multiple of 32 at 32 and 8 bits) keeps the start flags, so all 16 classes are reachable, while 12 (`shl`) or 8 (`shr`) are observed. That leaves 4 + 8 + 8 + 4 + 4 = 28 reachable cells (`shl r64`, `shr r64`, `shr r32`, `shl r32`, `shl r8`, each `, imm8`) with 0 steps; the directed generator never draws such an immediate. The leanXMSS census has no shift by an immediate that is 0 mod the mask, and the step simulation for these forms is proved for every count (batch B2, `doc/evidence/c2-aluImm.md`), so this is a gap in the test evidence only. An earlier version of this paragraph said the observed cells were all the reachable cells; that was wrong for these forms. (Since stage HW, 2026-12-08: these 28 cells are covered on the CPU, with the model and Kraken alongside: 512 vectors, all agree; `doc/evidence/hw-model.md`, "The 28 zero-count immediate-shift cells". Those are one-instruction hardware vectors, not lockstep3 runs.)

### Condition codes of the flag readers

The cell of `jcc`/`cmovcc`/`setcc` is the input flag class. The condition code is drawn at
random per instance and is not part of the cell. `cccount.py` reports steps per condition code,
with taken / not taken evaluated from the run's class. A reader program holds only instances of
its form, so the flags are constant through the run. The table is at the end of
`test/lockstep3/results/forms-combined.md`. Each of the 16 conditions of each of the three forms has at least
282 steps over at least 78 start states. Each condition that does not read PF is both taken and
not taken at least 75 times. This includes the six that leanXMSS uses (e, ne, b, ae, be, a).
`p`/`np` read PF, which the class does not record, so their taken / not-taken split is not
reported.

### (i) Six Encodable leanXMSS functions at the real ELF layout (`elf6`)

The programs are leanVM's own Kraken programs (PR #990 head ae850bda), elaborated with leanVM's
`RustcIngest` in the Lake project made by `test/lockstep3/setup.sh`. The stored rows below came
from that project. Since the hardware stage (`doc/evidence/hw-model.md`) that project no longer
builds next to `vendor/leanxmss`, and `RunXmss.lean` imports the vendored copies of the same
programs and runs at the repository root (its docstring); on memcpy:0 it reproduced the three
stored rows exactly, ignoring `ms`. Everything in this file is about the ae850bda programs and the
stand-in ELF (`llvm.json`). The 3a2085219b programs, which the composed theorems use, were run in
lockstep later and only in part: xmss_verify's first 9,000 steps on `verifyHost`
(`test/hw/RunXmss3a20.lean`; `doc/evidence/hw-model.md`, "The 3a2085219b generation"). Layout
`elf6`:

- memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and LayerSignature::read form one
  program, each at its address in the LLVM-built ELF (`llvm.json` from `test/encoder-vs-elf/run.sh`).
- Each directive gets its ELF size. Each instruction gets the first hint in `hintsToTry .llvm`
  whose `Enc.encode` reproduces its ELF bytes, matched against ELF label addresses, as in
  `test/encoder-vs-elf/Check.lean`.
- Labels that are used but not defined (panic entries, the entries of xmss_verify and wots_leaf)
  are label directives at their ELF addresses.
- The round-constant table is a label plus a 192-byte data directive at its ELF address.
- Gaps are zero-filled data directives. They are never executed and are not loaded into σ.
- **Measured:** with this layout, `Enc.encode` equals the ELF bytes for all 1,035 instructions
  of the six functions (0 differ). The entry addresses equal the ELF symbols
  (`test/lockstep3/results/layout.txt`). So `R`'s code clause is checked against the ELF's own bytes here.

Start states follow leanVM's preconditions:
- rsp = 0x7ffecafee1f8 with the return address 0x400800 at [rsp]. The run stops when pc
  reaches 0x400800.
- The stack is mapped for leanVM's stack bound + 128 bytes below rsp (+32 above). The heap
  region is at 0x7ffe00001000.
- The round constants and the GOT slots are in `dmem`.
- Arguments: for `memcpy`/`memset`, `n` is random in 0..96. For `update`, `pos`/`len` stay
  within one block. `update_absorb` takes `pos + len ≥ 136`, so the keccak absorb path runs.
  For `finalize`, `pos` is random in 0..135. For `layer_read`, the cursor holds 1200 + r bytes.
- Start state 0 has patterned registers and memory with fixed arguments. Start states 1–3 are
  random.

Each of the 7 specs × 4 start states × 3 choice sources runs to return or to 3,000 Kraken steps:

| spec | Kraken steps per run (states 0..3) | stop | `undefined` steps per run |
|---|---|---|---|
| memcpy | 118, 253, 388, 58 | returned | 5 |
| memset | 87, 259, 175, 63 | returned | 4 |
| update | 143, 398, 78, 403 | returned | 6 |
| layer_read | 2,377 (all four) | returned | 49 |
| update_absorb | 3,000 | step bound | 1,196–1,381 |
| finalize | 3,000 | step bound | 1,134–1,352 |
| keccak_f | 3,000 | step bound | 1,503 |

All 84 runs pass (a) and (b) on every step. keccak_f, finalize and update_absorb are bounded
prefixes (3,000 steps each). The bound comes from interpreted speed (below), not from a
failure.

### (ii) xmss_verify and wots_leaf at a shifted layout (`shift8`)

These two functions have empty `.align`s at their ELF addresses (issue I-2), so they are not
Encodable there. Layout `shift8` contains all eight functions:
- xmss_verify starts 8 bytes after its ELF address (0x204a68 instead of 0x204a60). Its empty
  first `.align` then pads 8 bytes.
- In wots_leaf, the last instruction before its empty final `.align` whose 32-bit-displacement
  form is 3 bytes longer, `movq 64(%rsp), %rax`, is encoded with a disp32 hint. That `.align`
  then pads 13 bytes.
- Every other item is at its ELF address. An item would move up by a multiple of 16 only if it
  overlapped the previous one, and none did: memcpy, memset, keccak_f, update, finalize,
  layer_read and wots_leaf are at their ELF addresses.
- Instruction sizes come from the encoder (a fixed point of `fixSizes`). The 16 `.align` sizes
  are `[8, 7, 13, 9, 8, 7, 1, 2, 1, 15, 7, 9, 4, 1, 5, 13]`; none is 0.
- `Enc.encode` equals the ELF bytes for 1,776 instructions. 43 differ: the moved code's
  `.align` paddings, operands that are relative to code outside the moved range, and the disp32
  instruction.

Arguments: xmss_verify gets pk/msg/sig pointers into a mapped 0xb00-byte heap with random (or
patterned) contents. It is **not** a KAT signature, so the run follows the path that random
inputs take. wots_leaf gets leanVM's argument registers and stack arguments, with `layer` and
`e` random. Each of the 2 functions × 4 states × 3 choice sources runs a bounded prefix of
**1,000 Kraken steps**: 24 runs, 24,000 steps, all passing (a) and (b). wots_leaf has 121
`undefined` steps per run, xmss_verify 37. **The full XMSS KAT run of §5.3 was not done.**

### Mutation self-test

The harness can perturb Kraken's leaf set (`Opts.kmut`) on instructions whose form starts
with a given prefix:
- `flag` flips CF in every leaf;
- `store` flips bit 0 of the first `dmem` byte the leaf changed;
- `jump` adds 1 to a leaf's pc when it is not the fall-through address;
- `succ` adds 1 to every leaf's pc.

The mutated tree replaces `step1`'s tree in (b), so every probe leaf is mutated. Two
model-side mutations (round 1, R1-7) leave Kraken's leaves alone and perturb the model's
successor σ':
- `mframe` changes the byte at address 8, which lies outside `L` and the code. `Frame` forbids
  that, while `R` does not name the byte.
- `merr` discards σ', as if the model had faulted where Kraken steps.

They exercise the `frameB` verdict and the model-error path of R1-1.

| suite | mutation | program / form | runs | caught | clause the closest leaf violates |
|---|---|---|---|---|---|
| forms | flag | `add a64 w64 r64,r64` | 36 | 36 | `R.flags.cf` |
| forms | flag | `cmp a64 w64 r64,r64` | 36 | 36 | `R.flags.cf` |
| forms | store | `mov a64 w64 m[reg+int],r64` | 36 | 36 | `R.dmem` |
| forms | store | `push a64 w64 r64` | 36 | 36 | `R.dmem` |
| forms | jump | `jcc a64 w64 label` | 36 | 36 | `R.pc` |
| forms | jump | `call a64 w64 rel:label-after` | 36 | 36 | `R.pc` |
| forms | jump | `ret a64 w64` | 36 | **0** | — |
| forms | succ | `ret a64 w64` | 36 | 36 | `R.pc` |
| leanXMSS memcpy | flag | `cmp` | 12 | 12 | `R.flags.cf` |
| leanXMSS memcpy | store | `mov` | 12 | 12 | `R.dmem` |
| leanXMSS memcpy | jump | `jcc` | 12 | 12 | `R.pc` |
| leanXMSS memcpy | succ | `ret` | 12 | 12 | `R.pc` |
| forms | mframe | `add a64 w64 r64,r64` | 36 | 36 | `(b) Frame fails` (stop "Frame fails") |
| forms | merr | `add a64 w64 r64,r64` | 36 | 36 | `(b) model error where Kraken steps` |
| leanXMSS memcpy | mframe | `mov` | 12 | 12 | `(b) Frame fails` |
| leanXMSS memcpy | merr | `cmp` | 12 | 12 | `(b) model error where Kraken steps` |

All 16 rows were rerun with the round-1 code (`test/lockstep3/results/mutations.md`, generated by
`summarize.py mutations`). The first twelve give the same verdicts as before. No mutation
reaches the `sameDomB` verdict alone or check (a). The checkers are proved sound, so this gap
concerns only the harness plumbing.

`jump:ret` caught nothing. The generated `ret` programs return to the instruction right after
the `ret` (the return address is the fall-through address), so `jump` changes no leaf, and the
mutation is vacuous there. `succ:ret` covers that case. These mutations perturb the leaf set
(Kraken's semantics as the check sees it). They are not edits to a copy of Kraken's Lean
source.

### Run time

The harness runs interpreted (`lake env lean … #eval`), because `KrakenRunnerX64`, which the
runner bridge imports, declares `main`.
- census forms: 10,949 s summed over runs, 35,424 steps (≈ 310 ms per step, including per-run
  layout and Host construction), 1,293 s wall on 14 processes. The round-1 rerun, whose `ms`
  are the stored ones, took 7,379 s summed and 993 s wall on 12 processes.
- leanXMSS `elf6`: 17,828 s summed, 143,793 steps (≈ 124 ms per step), 1,594 s wall on 28
  processes. The round-1 rerun (stored) took 19,768 s summed and 1,818 s wall on 20 processes,
  under heavier host load.
- `shift8` (round-1 rerun: 7,548 s summed, 1,172 s wall on 8): 6,678 s summed, 24,000 steps (≈ 278 ms per step; the code list is larger and the
  checks are linear in it), 1,047 s wall on 8 processes.
- directed flag forms (pass 2): 35,165 s summed, 114,810 steps (≈ 306 ms per step), 2,363 s
  wall on 44 processes for the first batch, plus about 20 minutes for the reruns of 19 forms.
- ext cells (pass 3): 2,443 s summed, 11,700 steps (≈ 209 ms per step), 828 s wall on 7
  processes (one per form).
- mutation runs: under 1 minute each.
- Check (a) and the block-level `eval` add cost. With a mutation set (`kmut`), both are off.

## Coverage against DESIGN §5.3

| §5.3 item | status |
|---|---|
| compiled, never the kernel | yes (`#eval`) |
| undefined resolved by search (Bool enumeration, words from the model) | yes: Bools/flags enumerated. Words are tried at 0, all-ones and every model GPR/zmm value after the step. The interpreters' hash values are added only for check (a) and the failure search `anyFail`, never for check (b) |
| three choice sources varying `undefined_nat` | yes: trivial, all-ones, seeded random (`runChoice`) |
| ≥ 100 steps × ≥ 10 states × 3 sources per (form × size × flag class) | per form (size in the key): 89/90. Per (form × flag class), out of the **observed** cells: random runs alone 88/316; with the directed runs (pass 2) 271/361; with the ext runs (pass 3) 277/361; with the zero-count runs (round 1) 292/376. 83 of the remaining 84 meet steps and states, and miss a choice source that cannot produce an architecturally undefined flag value. The other one is `nopalign` (I-2). The 361 of pass 3 left out 15 reachable zero-count cells of the `cl` forms. Round 1 added them (iii-d). 28 reachable zero-count cells of the five `imm8:int` shift forms are not observed (iii-d); for the other forms observed equals reachable by the reviewer's derivation. Condition codes of the readers: see "Condition codes" |
| full XMSS KAT run or a bounded prefix of stated length | KAT not run. xmss_verify: 1,000-step prefix on random inputs, at `shift8` |
| mutation self-test | yes, by perturbing the leaf set (flag, store, jump, successor) and the model result (`mframe`, `merr`). The `ret` row is vacuous for `jump` (see above) |
| σ loads only the bytes R names | yes: `buildσ` loads R's registers, the instruction bytes and `dmem` at `L`. No data-directive bytes, unless they are in `dmem` (the round constants) |
| the checker decides the compiled clauses | yes: `checkR`/`frameB`/`sameDomB` with soundness lemmas, `stepSim_at_of_checks` |

## TCB consequence

- **Claim G's TCB (§4.1) is unchanged.** This is testing, not proof. A passing step says that
  one concrete instance of `StepSimFor`'s conclusion holds at that `(s, σ)`, and only if the
  compiled evaluation of the Bool checkers agrees with their kernel meaning. That relies on the
  Lean compiler/interpreter, the runtime `Std.ExtHashMap`, and the compiled x86isa model. The
  harness's own search and state construction are not trusted for a pass: a pass is a checker
  returning `true` on the states the harness built. A weak search could only cause false
  alarms, or miss a demonic choice in check (c).
- **What the evidence covers.** On every executed step (203,217 steps; 318,027 with the directed runs of pass 2; 329,727 with the ext runs of pass 3; 335,127 with the zero-count runs of round 1), Kraken's `eval` handler
  and the fuzz runner's `evalEffects` produced leaves of `step1`'s tree. Their total mirrors
  agree with them. Kraken's hardware-differential testing, which runs those interpreters, is
  therefore evidence about `step1`, the semantics the refinement is stated over, on these
  programs.
- **What it does not cover.** Each step had an R-related leaf, but the steps are those of these
  programs from these start states: not all states, and not the KAT path of xmss_verify.
  `CodeFits` and the Host-level `Encodable` are not re-proved per run: `encodableB` is
  reported, and `mkHost` refuses size-0 instructions.

## Reproducing

```
cd <repo>; timeout 1800 lake build Lockstep3
python3 test/lockstep3/run.py forms --work W/forms --jobs 14 --nstates 12 --k 10
python3 test/lockstep3/summarize.py forms W/forms
python3 test/lockstep3/run.py forms --directed --work W/forms --jobs 44 --perclass 12 --k 10
python3 test/lockstep3/summarize.py forms W/forms   # random and directed rows together
python3 test/lockstep3/run.py forms --directed --cells test/lockstep3/cells-pass3.tsv --work W/forms --jobs 7 --perclass 30 --k 10
python3 test/lockstep3/summarize.py forms W/forms   # all three row sets
python3 test/lockstep3/run.py forms --directed --cells test/lockstep3/cells-pass4.tsv --cnt0 --seed 2 --work W/forms --jobs 3 --perclass 12 --k 10
test/lockstep3/regen.sh W/regen   # every results/*.md from the stored rows
# the stored xmss rows came from the setup.sh project, which no longer builds next to
# vendor/leanxmss; to rerun a job, use RunXmss.lean at the repository root (its docstring)
test/lockstep3/setup.sh <leanVM>/formal W/proj
python3 test/lockstep3/run.py xmss --work W/x6 --proj W/proj --elfjson llvm.json --maxsteps 3000 \
  --only memcpy,memset,keccak_f,update,update_absorb,finalize,layer_read
python3 test/lockstep3/run.py xmss --work W/x8 --proj W/proj --elfjson llvm.json --maxsteps 1000 --jobs 8 \
  --only xmss_verify,wots_leaf
python3 test/lockstep3/run.py forms --work W/m --jobs 1 --kmut flag:add --only "add a64 w64 r64,r64"
python3 test/lockstep3/run.py xmss --work W/xm --proj W/proj --elfjson llvm.json --kmut store:mov --only memcpy
```

A single job finishes in under a minute, for example
`L3_JOB=memcpy:0 L3_ELFJSON=llvm.json L3_OUT=o.jsonl timeout 600 lake env lean RunXmss.lean`
in `W/proj`, or `L3_ONLY="add a64 w64 r64,r64" L3_NSTATES=2 L3_OUT=o.jsonl timeout 600 lake env lean
test/lockstep3/RunForms.lean` at the repository root.
