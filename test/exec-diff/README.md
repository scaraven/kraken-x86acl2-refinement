# Differential test: Kraken's partial interpreters vs the total mirrors

`KrakenRefinement/Exec/Mirror.lean` copies Kraken's `partial def`s `Executable.eval` (with its
`handleEffects`) and the fuzz runner's `evalEffects` as total functions (`evalT`, `handleEffectsT`,
`evalEffectsT`). The theorems of `KrakenRefinement/Exec/` are about the mirrors. That the mirrors
compute what the originals compute is **not proved** (Lean cannot unfold a `partial def`); this test
is the evidence for it, and mirror fidelity is a TCB item (`doc/evidence/exec-link.md`).

## Port to upstream Kraken (2026-12-09)

Kraken is now `scaraven/kraken@f714b538` (upstream main 5b3a3cbd plus PR #274;
`doc/PORT-KRAKEN-MAIN.md`). Upstream's `Executable.eval` runs one `Executable.step` per call and
takes plain `Labels` (default `e.labels`): there is no `labels = none` path, no GOT refusal and no
`straightline`. The harness follows: the `labels = none`, GOT-refusal and "without labels"
variants below are gone, and the divergence walk steps with Kraken's `Executable.step`. On the new
pin: corpus 2 agrees 39/39 with 0 mismatches; the mutation checks report 14 (`runstart`) and 10
(`const`) mismatches and fail, as they should.

**Run with `LEAN_BACKTRACE=0`.** Upstream's `Kraken.unresolvedLabel` (`Kraken/Layout.lean`) is
opaque in proofs but `panic!`s when run. Two corpora evaluate labels their programs do not
define (counted from the `unresolved label: <name>` panic lines of the stored runs; the
`runs resolving >= 1 undefined` counter is something else, runs that resolved an `undefined`
value such as a flag):
* the random programs (corpus 3) jump to the labels `L0`-`L3` whether or not the program defines
  them, on purpose. All 10311 panics of the corpora 1+2+3 run are on these four labels (2352 `L0`,
  2811 `L1`, 2493 `L2`, 2655 `L3`), and all lie between the `[+ corpus 2]` and `[+ corpus 3]`
  report lines, that is, in corpus 3; corpora 1 and 2 have none;
* corpus 4 parses only the text of 12 functions of the ae850bda file. Its 84 panics are 72 calls
  into `rust_begin_unwind` (which the harness does not parse; the panic paths call it) and 12 reads
  of `.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5`, the Keccak round-constant table in `.rodata`,
  which the harness does not lay out. This is a property of the harness's parse, not of the hosts
  of the headlines: `sixHost` lays out the round-constant table (`rodata_label`), and
  `Programs/Resolved.lean` and `Programs/ResolvedFns.lean` prove that every label used by
  `sixHost`, `verifyHost` and the sixteen per-function hosts has an address.

Each panic prints a message and, by default, a symbolised backtrace; `#eval` collects all of it,
and the output grows by about 14 kB per panic (858 panics, 12 MB, for 200 random cases). Corpora
1+3 panic 10311 times. With backtraces on, the run did not finish: after the summary reached
`progress.log`, one `lean` thread spent more than 30 minutes on the output, and 100 vs 200 random
cases took about 80 s vs 276 s after the `#eval` returned (superlinear). The panics do not change
any result: the panicking call returns its default value, and `eval` and `evalT` call the same
`label!`. With `LEAN_BACKTRACE=0` the panic is one line. All four corpora then run and exit 0.

**Programs that define a label twice.** `fakeHost` (`Exec/FakeLayout.lean`) needs
`(Kraken.Program.labels prog).Nodup`, because upstream's `WellFormedLayout` has `unique_labels`.
The harness counts the eval cases whose program fails it (`eval cases whose program defines a
label twice`). It does not reject them: the eval-vs-evalT comparison does not need a `Host`, and
the Host-free `evalT_ok`/`evalT_error` with `Step1Leaf.post` link `eval` to `step1` for every
executable. Only the `*_host` theorems reached through `fakeHost` do not apply to them. Corpora 1,
2 and 4 have none; corpus 3 has 804 of its 2000 random programs.

Full output, without the PANIC lines, is in `RESULTS-upstream.txt`:

```
corpora 1+2+3 (98 s, exit 0, 10311 PANIC lines):
[corpus 1] eval-vs-evalT cases: 246, agree: 246
[+ corpus 2] eval-vs-evalT cases: 285, agree: 285          (corpus 2: 39/39)
[all]
eval-vs-evalT cases: 2285, agree: 1746, skipped (outOfFuel): 539, of which shown divergent (block-start state repeats): 531
evalEffects-vs-evalEffectsT cases: 39402, agree: 39402
divergence walks: block transitions by Kraken's handler 17486, disagreeing with the mirror 0
max (prog.map fakeSizeBound).sum over the eval cases: 1290 (fakeHost needs < 65536)
eval cases whose program defines a label twice (no fakeHost; Host-free link only): 804
mismatches: 0
corpus 4, leanXMSS ae850bda (186 s, exit 0, 84 PANIC lines):
eval-vs-evalT cases: 48, agree: 24, skipped (outOfFuel): 24, of which shown divergent (block-start state repeats): 24
divergence walks: block transitions by Kraken's handler 880, disagreeing with the mirror 0
max (prog.map fakeSizeBound).sum over the eval cases: 27225 (fakeHost needs < 65536)
eval cases whose program defines a label twice (no fakeHost; Host-free link only): 0
mismatches: 0
```

The sections below describe the run on the fork 6930e39c.

## Command

From the repository root (Kraken's runner is built as a library from the read-only checkout; the
first command builds it and the mirror module):

```
timeout 1800 lake build KrakenRunnerX64Lib KrakenRefinement
LEAN_BACKTRACE=0 XMSS_ASM=/path/to/signatures-x86_64.s timeout 3000 lake env lean test/exec-diff/ExecDiff.lean
```

Prerequisite for corpus 4: the leanXMSS assembly `signatures-x86_64.s` (leanVM PR #990 head
ae850bda, `formal/lean_sig_asm/rustc/asm/`). It is not in this repository; set `XMSS_ASM` to its
path. Without it corpus 4 is skipped with a printed `[corpus 4] SKIPPED: XMSS_ASM not set` line
and the other corpora still run (a set but missing path is an error). `EXECDIFF_CORPORA` selects
corpora by digit (default `1234`), e.g. `EXECDIFF_CORPORA=2` runs only the hand-written cases
(a few seconds).

`ExecDiff.lean` is a `module` that does `import all KrakenRunnerX64` (to reach the runner's private
`evalEffects`, `fuzzConfig`, `runKraken`) and runs everything with `#eval`. It throws (non-zero exit,
an error message) if any case disagrees. Progress goes to `test/exec-diff/progress.log`
(git-ignored); the name of every case is written there before the partial `eval` is called. If a
mirror differed from `eval` on a run where `eval` diverges, `eval` would be called and Lean would
abort with "deep recursion" (exit 134) before printing a report: the last `eval …` line of the log
then names the case. `Axioms.lean` in this directory is the axiom audit of the proved part:
`timeout 600 lake env lean test/exec-diff/Axioms.lean`.

## What is compared

Equality means: the same final `MachineData` (`BEq`, which compares registers, zmm registers, flags,
direction flag and data memory) and pc, or the same error string.

1. **Kraken's hardware-test assembly corpus** `Kraken/X64/Test/asm/**/*.S` (82 files on the
   upstream pin, 69 on the fork; the files the runner is fuzzed with against hardware). Per file:
   * the runner's own `runKraken` (calls `Executable.eval`) vs `evalT` on the same program/state;
   * `Executable.eval` vs `evalT` with the default labels (`e.labels`; on the fork also with
     `labels = none`, which upstream's `eval` no longer has), and with a stop condition (`rax % 3 = 1`) that can fire at an intermediate block boundary;
   * the runner's real `fuzzConfig.parseSteps` closures (which call `evalEffects`) vs the same
     construction with `evalEffectsT`, on the state sequence the original produces, with hashes
     `0`, `-1` and `hash regs`.
2. **Hand-written cases**: the GOT-slot tests of `Kraken/X64/SemanticsTests.lean` (`mov`/`lea`/
   `jmp`/`call` through `gotSlot`, explicit labels), the same without labels (`eval` must refuse:
   "No GOT slot address mapping supplied"), a data byte and a data word reached (unimplemented), a
   misaligned `movaps` store (#GP), unmapped load and store, and a program where `until_` holds in
   the middle of a straight-line block (eval runs past it; the mirror must too). And 24 cases that
   pin down which state `eval` hashes to resolve `undefined` (the block start): AF of `andq`/`testq`
   is `undefined` and the final flags are compared, (a) in a second block entered by a jump after a
   `movq $c, %rbx` in the first, (b) after a `movq $c, %rbx` earlier in the same block, for 12
   constants `c`. Mutation check (committed): `EXECDIFF_MUTANT=runstart` compares `eval` with a
   copy of `evalT` (`evalMut` in `ExecDiff.lean`) that hashes the run-start state instead of the
   block start, `EXECDIFF_MUTANT=const` with one resolving from `from_hash 0`. With
   `EXECDIFF_CORPORA=2` they report 7 and 17 mismatches and fail (exit 1), as they should; unmutated,
   corpus 2 reports 0:
   ```
   EXECDIFF_CORPORA=2 EXECDIFF_MUTANT=runstart timeout 600 lake env lean test/exec-diff/ExecDiff.lean
   EXECDIFF_CORPORA=2 EXECDIFF_MUTANT=const timeout 600 lake env lean test/exec-diff/ExecDiff.lean
   ```
3. **2000 random programs** (seed 20261207): random instructions from the runner's own generator
   (`fuzzConfig.genInstr`, parsed), labels, `jcc`/`jmp`/`call` to labels (some absent: target -1),
   `ret`, data bytes/words, empty data, flag-`undefined` producers (`mul`, `imul`, shifts, `bt`,
   `shrd`, `and`), random registers and flags, stack mapped; alternately with and without labels,
   one third with a stop condition on `rax`. Each instruction's effect tree is also run through
   `evalEffects` vs `evalEffectsT` with three hashes.
4. **leanXMSS x86-64** (`signatures-x86_64.s`, leanVM PR #990 head ae850bda): the file is split into
   functions and the ones Kraken's parser accepts (12 of 14; not `rust_begin_unwind` (`ud2`) and not
   `sphincs_verify` (parser recursion limit)) are concatenated into one program; each function is
   started 4 times with a mapped stack holding a sentinel return address, 4 mapped buffers in the
   argument registers, and a GOT mapping for `memcpy`/`memset`, until the sentinel is reached; and
   once without labels (GOT refusal).

Fuel: `evalT` gets 20000 blocks (corpora 1, 2), 2000 (corpus 3), 5000 (corpus 4). A run whose
`evalT` result is `outOfFuel` is counted as skipped and `eval` is not called. Skipped runs are
split: "shown divergent" means a block-start state repeated (within the last 16 blocks) before
`until_` held or an error occurred; `eval` is a function of the block-start state, so it cannot
return (typically a jump to an address where no directive starts, which `eval` re-enters with the
same state). The remaining skipped runs are not known to diverge: they may be long runs. The walk
that shows divergence uses no mirror code for the block transition: it calls Kraken's own handler,
`Executable.eval.handleEffects` (the partial `where` function of `eval`, reachable by name), with
`eval`'s resolver for the block start and stop condition `fun _ => true`, so that each `.done t` leaf
returns `.ok t` at once (`krakenBlock`). It also computes each transition with `handleEffectsT` and
counts a disagreement as a mismatch (the report's `divergence walks` line). What the walk does take
from Kraken unchanged is `Executable.straightline`, which is a total `def`, not mirrored.

Size bound: `ExecDiff.lean` computes `(prog.map fakeSizeBound).sum` (the hypothesis of
`fakeLayout_addrDeterminesOffset`/`fakeHost`, `KrakenRefinement/Exec/SizeBound.lean`) for the program
of every `eval` case, prints the maximum and fails if it reaches `2^16`.

Coverage counters come from a separate walk over the blocks `evalT` visits, with `eval`'s resolver
(test instrumentation, not compared): runs that resolved an `undefined`, runs with two or more blocks
(a jump or fall-off re-entered `eval`), runs where `until_` stopped the run after at least one block,
and `until_` true at the start.

## Results (2026-12-07, Lean v4.36.0, Kraken fork 6930e39c; full output in `RESULTS.txt`)

```
eval-vs-evalT cases: 2390, agree: 1833, skipped (outOfFuel): 557, of which shown divergent (block-start state repeats): 550
  results: ok 624, unimplemented 406, #GP 160, unmapped load 503, unmapped store 54, GOT refusal 17
  coverage: runs resolving >= 1 undefined 183, runs with >= 2 blocks 185, blocks in total 4154
            until_ true at start 180, until_ stopped the run after >= 1 block 444, labels = none 843
evalEffects-vs-evalEffectsT cases: 37449, agree: 37449; some 19881 (undefined seen 4590), none 17568
divergence walks: block transitions by Kraken's handler 15391, disagreeing with the mirror 0
max (prog.map fakeSizeBound).sum over the eval cases: 27225 (fakeHost needs < 65536)
mismatches: 0
time 205163 ms
```

`cases` includes the 69 `runKraken`-vs-`evalT` comparisons (counted in `agree`, not in the result
breakdown). The size bound is 1290 at most over corpora 1-3 (the 69 hardware-test files, the
hand-written and the random programs) and 27225 for the concatenated leanXMSS program. Every
non-skipped case agreed. Of the 557 skipped runs, 550 are shown to diverge by a
walk over Kraken's own block transitions (15391 transitions computed by
`Executable.eval.handleEffects`, all equal to `handleEffectsT`'s), so `eval` does not return on them
either; this rests on calling Kraken's `where` function directly being the same computation as the
call inside `eval`, not on the mirror; 7 (all in the random corpus) are not known to diverge and
are not compared. Limits: the leanXMSS runs are shallow (60 cases: 8 reach the sentinel, 16 stop at
an unmapped load, 12 are GOT refusals, 24 diverge, all of them shown divergent; why each load is
unmapped was not investigated); the random programs rarely run long; the `panic!` message of an
unresolved GOT slot is not compared (it goes to stderr and differs in its source position; both
return `0`).
