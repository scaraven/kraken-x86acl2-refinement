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
   value of the model successor σ'. For check (a) only, the hashes Kraken's interpreters use are
   also tried. If a failure leaf is reachable (`anyFail = true`, so `step1C` is false by
   `not_step1C_of_anyFail`), the run stops: the step carries no obligation.
2. **Kraken's interpreters.** These are Kraken's `Executable.eval.handleEffects` on the step tree
   (resolving `undefined` with `hash` of the block-start registers, as `eval` does) and the fuzz
   runner's real `evalEffects` (`KrakenRunnerX64.lean:104`, reached through the bridge module
   `test/lockstep3/Lockstep3/Runner.lean`, which uses `import all`) on the directive, with hashes
   0, all-ones and `hash s.regs`. The total mirrors `handleEffectsT`/`evalEffectsT` run on the
   same inputs. At every block start, the real `Executable.eval` runs over the whole block and is
   compared with `evalT` and with the step-by-step chain.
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

All tables are produced by `test/lockstep3/summarize.py` from the JSON lines in
`test/lockstep3/results/*.jsonl.gz`. The full tables are in `test/lockstep3/results/{forms,xmss,mutations}.md`.

### Totals

| suite | runs | Kraken steps | model steps | steps with `undefined` | (a) eval leaf / runner leaf | (b) R-related leaf | (c) demonic | no R-related leaf | mirrors / block eval differ |
|---|---|---|---|---|---|---|---|---|---|
| census forms | 3,228 | 35,424 | 35,514 | 10,194 | 35,424 / 96,957 pass, 0 fail | 35,424 pass, 0 fail | 5,378 | **0** | 0 / 0 (5,808 blocks) |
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
  (unchanged by it) for `jcc`/`cmovcc`/`setcc`. Forms that neither write nor read flags have
  the single class `-`. **88 of 316 observed (form × class) cells** meet ≥ 100 steps, ≥ 10
  states and 3 choice sources. Most of the others are rare outcomes (for example `add` with
  OF=1, or particular CZSO combinations for `cmovcc`) seen in 1–9 states. Reaching all cells
  needs directed generation of operands per class, which this harness does not do. The list
  of cells below the target is in `results/forms.md`.

### (i) Six Encodable leanXMSS functions at the real ELF layout (`elf6`)

The programs are leanVM's own Kraken programs (PR #990 head ae850bda), elaborated with leanVM's
`RustcIngest` in the Lake project made by `test/lockstep3/setup.sh`. Layout `elf6`:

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
  (`results/layout.txt`). So `R`'s code clause is checked against the ELF's own bytes here.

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

The mutated tree replaces `step1`'s tree in (b), so every probe leaf is mutated.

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

`jump:ret` caught nothing. The generated `ret` programs return to the instruction right after
the `ret` (the return address is the fall-through address), so `jump` changes no leaf, and the
mutation is vacuous there. `succ:ret` covers that case. These mutations perturb the leaf set
(Kraken's semantics as the check sees it). They are not edits to a copy of Kraken's Lean
source.

### Run time

The harness runs interpreted (`lake env lean … #eval`), because `KrakenRunnerX64`, which the
runner bridge imports, declares `main`.
- census forms: 10,949 s summed over runs, 35,424 steps (≈ 310 ms per step, including per-run
  layout and Host construction), 1,293 s wall on 14 processes.
- leanXMSS `elf6`: 17,828 s summed, 143,793 steps (≈ 124 ms per step), 1,594 s wall on 28
  processes.
- `shift8`: 6,678 s summed, 24,000 steps (≈ 278 ms per step; the code list is larger and the
  checks are linear in it), 1,047 s wall on 8 processes.
- mutation runs: under 1 minute each.
- Check (a) and the block-level `eval` add cost. With a mutation set (`kmut`), both are off.

## Coverage against DESIGN §5.3

| §5.3 item | status |
|---|---|
| compiled, never the kernel | yes (`#eval`) |
| undefined resolved by search (Bool enumeration, words from the model) | yes: Bools/flags enumerated. Words are tried at 0, all-ones and every model GPR/zmm value after the step. Hash values are used only to test check (a) |
| three choice sources varying `undefined_nat` | yes: trivial, all-ones, seeded random (`runChoice`) |
| ≥ 100 steps × ≥ 10 states × 3 sources per (form × size × flag class) | per form (size in the key): 89/90. Per (form × flag class): 88/316 cells |
| full XMSS KAT run or a bounded prefix of stated length | KAT not run. xmss_verify: 1,000-step prefix on random inputs, at `shift8` |
| mutation self-test | yes, by perturbing the leaf set: flag, store, jump, successor. The `ret` row is vacuous for `jump` (see above) |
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
- **What the evidence covers.** On every executed step (203,217 steps), Kraken's `eval` handler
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
