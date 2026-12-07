# Kraken's executable interpreters and `step1`

Modules: `KrakenRefinement/Exec/{Mirror,Tree,Param,Handle,Straightline,Eval,Determinism,SizeBound,FakeLayout,Witness}.lean`
(imported by `KrakenRefinement.Exec`). Test: `test/exec-diff/`. Kraken: kevaundray fork 6930e39c
(the `.lake/packages/Kraken` checkout; line numbers below are for it).

## Why

The refinement theorem (`Statement/Main.lean`) is about `step1 Host.exe`: one Kraken step, the
`Effects.All` of the tree `Executable.step` builds from the directives at `s.pc`. Kraken is tested
against hardware through two other functions:

* `Executable.eval` (`Kraken/X64/Semantics.lean:1098-1121`), used by the runner's `runKraken`
  (`KrakenRunnerX64.lean:78-92`): it interprets `Executable.straightline` (the directives from `s.pc`
  to the end of the program, falling through) and resolves every `undefined` by hashing;
* the runner's `evalEffects` (`KrakenRunnerX64.lean:104-108`), used by `fuzzConfig.parseSteps`
  (`:167-176`) for the per-instruction differential fuzzer.

Both are `partial def`s: Lean cannot unfold them, so nothing can be proved about them directly.
This work links them to `step1` so that Kraken's eval-vs-hardware testing counts as evidence about
the semantics the refinement theorem is stated over.

## Step 1: total mirrors (`Exec/Mirror.lean`, a `module`)

| Original (fork 6930e39c) | Mirror | Difference |
|---|---|---|
| `Executable.eval e s until_ labels` (`Semantics.lean:1098-1099`) | `evalT fuel e s until_ labels` | extra first argument `fuel`; `evalT 0 … = .error outOfFuel` (`outOfFuel = "evalT: out of fuel"`), where `eval` would recurse; every call spends one unit |
| `:1100-1101` `match labels with \| some labels =>` | `match labels with \| some labels' =>` | pattern variable renamed, so that `labels` (the `Option`) stays visible, as it does in `eval`'s `where` clause |
| `:1102` `if until_ s then .ok s else` | same | — |
| `:1103` `handleEffects (Executable.straightline e s .done labels)` | `handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels) (Executable.straightline e s .done labels')` | `handleEffects` is a `where` function that closes over `e s until_ labels`; the mirror passes the two things it uses from them explicitly: the resolver built from the block-start `s`, and the `.done` continuation (`:1113`) |
| `:1104-1108` `\| none => if e.program.any (…) then .error "No GOT slot address mapping supplied" else` | same, verbatim | — |
| `:1109` `eval e s until_ (some (e.labels (fun name => panic! s!"unresolved GOT slot: {name}")))` | `evalT fuel e s until_ (some (e.labels panicSlots))` | `panicSlots` is the same lambda as a named definition; its `panic!` message carries a different source position (stderr only; both return `default = 0`) |
| `:1111-1112` `handleEffects es := match es with` | `handleEffectsT ρ k : Effects → …` by pattern matching | structural recursion on `Effects` |
| `:1113` `\| .done s => eval e s until_ labels` | `\| .done s => k s` | `k` is instantiated by `evalT` with exactly `fun s => evalT fuel e s until_ labels` |
| `:1114` `\| .unimplemented msg => .error msg` | same | — |
| `:1115` `\| .gp_unaligned addr w => .error s!"#GP: …"` | same string | — |
| `:1116-1118` `require_read/write/exec_access _ ok => handleEffects (ok ())` | same | — |
| `:1119-1120` `nonmem_load`/`nonmem_store` errors | same strings | — |
| `:1121` `\| @Effects.undefined _ t cont => handleEffects (cont (t.from_hash (hash s.1.regs)))` | `\| @Effects.undefined α t cont => handleEffectsT ρ k (cont (@ρ α t))` | the value comes from the resolver argument `ρ`; `evalT` passes `hashResolver s := fun _ [t] => t.from_hash (hash s.1.regs)`, with `s` the state at which the current `eval` call started (as in `eval`, where `s` is the closed-over parameter, not the state at the `undefined` node) |
| `evalEffects h sawUndef` (`KrakenRunnerX64.lean:104-108`) | `evalEffectsT h sawUndef` | verbatim, renamed; Lean accepts it as structural recursion |

The `until_` test is where `eval` has it: at the start of each call, i.e. at the initial state and at
every state that `handleEffects` reaches through `.done`. Those are the block boundaries:
`straightline` only produces `.done` at a jump (`jmp` continuation) or at the end of the directive
list. A state inside a straight-line block is never tested.

## Step 2: fidelity by differential test (not proved)

`test/exec-diff/ExecDiff.lean` runs the originals and the mirrors on the same inputs and compares the
results (same final `MachineData` and pc, or the same error string). Command and corpus:
`test/exec-diff/README.md`. Result (2026-12-07):

* `eval` vs `evalT`: 2390 cases (69 of them the runner's `runKraken` vs `evalT`), 1833 compared and
  equal, 557 skipped because `evalT` ran out of fuel, **0 mismatches**. Of the skipped runs, 550 are
  shown to diverge (a block-start state repeats, so `eval` cannot return either); the walk that
  shows it computes each block with Kraken's own handler `Executable.eval.handleEffects` (called by
  name, stop condition `fun _ => true`), not with the mirror, and 15391 such transitions all equal
  `handleEffectsT`'s. 7 are not known to diverge and are not compared. The equal runs include 624 `.ok` results, 406 unimplemented,
  160 #GP, 503 unmapped loads, 54 unmapped stores, 17 GOT refusals; 183 runs resolved an
  `undefined`, 185 crossed at least one block boundary, 444 were stopped by `until_` after at least
  one block, 843 ran without labels. 24 hand-written cases make the block-start hashing observable
  (a mutant hashing the run-start state fails 7 of them, a constant resolver 17; committed as
  `EXECDIFF_MUTANT=runstart|const`).
* `evalEffects` vs `evalEffectsT`: 37449 cases (the runner's real `parseSteps` closures on the 69
  hardware-test files, and every instruction of the 2000 random programs, three hashes each),
  **0 mismatches**; 4590 of them resolved an `undefined`, 17568 returned `none`.

## Step 3: what is proved

Vocabulary (`Exec/Tree.lean`, `Exec/Straightline.lean`):

* `Leaf es x`: `.done x` is reachable in the tree `es` by choosing values at `undefined` nodes
  (through `require_*`, never through the failure constructors).
* `Fails es`: one of `unimplemented`, `gp_unaligned`, `nonmem_load`, `nonmem_store` is reachable
  that way.
* `all_iff : es.All post ↔ ¬ Fails es ∧ ∀ x, Leaf es x → post x` (so these two notions are exactly
  Kraken's demonic `Effects.All`).
* `Step1Leaf e labels s t := Leaf (e.step s .done labels) t`: `t` is an outcome of the step that
  `step1` evaluates. `Steps R`: finite chains of `R`.
* `AddrDeterminesOffset e`: directives at equal addresses have equal offsets. For `Host.exe` it is
  `Host.addr_determines_offset` (`host_addrDeterminesOffset`); `addrDeterminesOffset_of_lt` proves it
  for any executable whose bytes end below `2^64`, and `fakeLayout_addrDeterminesOffset` for the
  runner's layout (`Exec/FakeLayout.lean`, below).

Theorems, in words:

| Theorem | Statement |
|---|---|
| `handleEffectsT_of_all` | (a) For every resolver `ρ` and continuation `k`: if `es.All post`, the handler reaches a leaf `x` with `post x` and returns `k x`; in particular it never returns an error (`not_all_of_handleEffectsT_error` is the contrapositive). |
| `leaf_of_handleEffectsT`, `fails_of_handleEffectsT` | An `.ok x` of the resolved path is a `Leaf`; an `.error` is a `Fails`. The handler always resolves `undefined`, so its errors come only from the four failure constructors, where `All` is `False`. |
| `evalEffectsT_of_all`, `leaf_of_evalEffectsT`, `fails_of_evalEffectsT` | The same for the fuzz runner's handler, for every hash `h`. |
| `evalEffectsT_hash_indep` | A run that met no `undefined` (`sawUndef = false` at the end) gives the same result for every hash (the property the fuzzer's determinism check relies on). |
| `directive_interp_rel` | Parametricity of `Directive.interp` (all 49 `Operation` and 26 `AvxOperation` forms, data, labels) in its `next`/`jmp` continuations: pointwise-related continuations give trees related by `TreeRel L` (same shape, leaves replaced by `L`-related trees). Needed because `straightline` and `step` call each instruction with different `next` continuations, and Lean has no free theorems. |
| `straightline_leaf` | (b) Under `AddrDeterminesOffset e`: every `Leaf` of `e.straightline s .done labels` is reached from `s` by `Steps (Step1Leaf e labels)`. |
| `straightline_fails` | Under the same hypothesis: a `Fails` of the straightline tree is a `Fails` of `e.step t .done labels` for some `t` reached from `s` by `Step1Leaf` steps. |
| `evalT_ok` | Under `AddrDeterminesOffset e`, for every `labels`: `evalT fuel e s until_ (some labels) = .ok s'` implies `Steps (Step1Leaf e labels) s s'` and `until_ s' = true`. |
| `evalT_error` | Same hypotheses: `evalT … = .error msg` with `msg ≠ outOfFuel` implies some `t` with `Steps (Step1Leaf e labels) s t` and `Fails (e.step t .done labels)`. |
| `evalT_none` | Without labels, `evalT` either refuses GOT references or is the run with `e.labels panicSlots`. |
| `evalT_ok_host`, `evalT_error_host` | The two for `Host.exe` and the `Labels` instance `step1` uses under `Host`; the error form gives `∀ Q, ¬ step1 Host.exe t Q`. |
| `evalT_none_ok_host`, `evalT_none_error_host` | The same for `eval` called without labels (`labels = none`), when `Host.gotSlot = panicSlots` (`host_labels_eq`: then the labels `step1` uses are the ones `eval` computes); the error form excludes the GOT-slot refusal. |
| `fakeLayout_addrDeterminesOffset` (`Exec/FakeLayout.lean`) | For every program whose hash-independent size bound `(prog.map fakeSizeBound).sum` is below `2^16` (`fakeSizeBound`, `Exec/SizeBound.lean`, a `module` so the differential test can evaluate it: 15 per instruction, the `nop` size for `nop`, 0 per label, the byte count for data): `AddrDeterminesOffset prog.fakeLayout`. The start `(hash prog).toInt64 <<< 16` has its low 16 bits clear, so it is at most `2^64 - 2^16` whatever the hash; every size is at most its bound whatever the hash. |
| `fakeHost`, `fakeHost_exe`, `fakeHost_labels` | Under the same bound, a `Host` with `Host.exe = prog.fakeLayout` (by `rfl`), `gotSlot = panicSlots`, and labels equal (by `rfl`) to `prog.fakeLayout.labels panicSlots`, the labels the runner passes to `eval` and installs in `parseSteps`. So every `Host` theorem applies to the runner's programs. |
| `Step1Leaf.post` | `step1 e s Q → Step1Leaf e labels s t → Q t`. |
| `Steps.inv`, `evalT_inv` | A `step1` invariant (`∀ t, Inv t → step1 Host.exe t Inv`) holds at every `.ok` result of `evalT` from an `Inv` state. |
| `Steps.eventually`, `Steps.split_post`, `evalT_eventually` | If `Eventually (step1 Host.exe) post s` and `evalT` returns `.ok s'`, then either some state on a `Step1Leaf` chain from `s` to `s'` satisfies `post`, or `Eventually (step1 Host.exe) post s'` still holds. |
| `reach_iff` | `Reach t s'` (`Statement/RedZone.lean`) is `step1 Host.exe t (fun _ => True) ∧ Step1Leaf Host.exe _ t s'`. |
| `fuzzStep_leaf` | Under `Host`, for a directive of positive size at index `k`: if the runner's per-directive step (`evalEffectsT h u` of `Directive.interp` with `next` to the end address and `jmp` failing) returns `some (d', b)`, then `⟨d', addrOf k + size⟩` is a `Step1Leaf` of `⟨d, addrOf k⟩`. |
| `evalEffectsT_unique` (`Exec/Determinism.lean`) | If `evalEffectsT h false es = some (d, false)` (the run met no `undefined`), every `Leaf` of `es` has data `d` and `es` has no `Fails`: only `undefined` branches, so the tree has a single path. |
| `fuzzStep_unique` | Same setting as `fuzzStep_leaf`, with `sawUndef` starting and ending `false`: for every `Q`, `step1 Host.exe ⟨d, addrOf k⟩ Q ↔ Q ⟨d', addrOf k + size⟩`. The runner's result is the only outcome `step1` allows, and the step cannot fail. |

Labels: `step1` under `Host` uses `Executable.labels Host.exe Host.gotSlot`; `eval` uses whatever is
passed, or `e.labels panicSlots` without labels. `Executable.labels` is the same function in both,
so for `e = Host.exe` they agree on `label`. They agree on `gotSlot` when `Host.gotSlot = panicSlots`
(`host_labels_eq`, proved; `fakeHost` and the witnesses are such hosts), or when the caller passes
the `Host` instance to `eval`. Not proved, code reading only: the runner rejects programs with GOT
references before running them (`runKraken`, `KrakenRunnerX64.lean:82-85`, and `parseSteps`), so in
its runs `gotSlot` is never called.

The `until_` check, precisely: `evalT_ok` says the final state satisfies `until_` and is reachable.
It says nothing about the states `eval` passed: a state inside a straight-line block that satisfies
`until_` is run past, because `eval` only tests block starts. Through `evalT_eventually` an
`Eventually step1 post` guarantee is not lost by this, but `eval`'s stopping point need not be the
first `post` state.

Non-vacuity (`Exec/Witness.lean`, by `simp`/`rfl`/`decide`, no `native_decide`):

* `w_eval`: on `main: leaq 41, %rax; jne end; incq %rax; end:` at 0x401000 (4-byte instructions),
  `evalT 2 … (until_ := pc = 0x40100c) = .ok s1` with rax = 41 at `end`; the run crosses a label and
  a taken jump, and `incq` is never executed. `w_steps` instantiates `evalT_ok_host` on it under a
  concrete `Host` whose `addr_determines_offset` comes from `addrDeterminesOffset_of_lt`.
* `d_error`, `d_fails`: a program starting with a data byte; `evalT` returns Kraken's
  `unimplemented` message and `evalT_error_host` gives a reachable state where `step1` is `False`.
* `u_eval`, `u_step`: the runner's step on `leaq 41, %rax` (index 1 of the same program) returns
  rax = 41 with `sawUndef = false` for every hash, and `fuzzStep_unique` gives
  `step1 Host.exe s0 Q ↔ Q ⟨rax = 41, 0x401004⟩`.
* On programs laid out by the runner's own `Program.fakeLayout` (start address and sizes stay
  symbolic: the hash is opaque), under `fakeHost`: `f_eval`/`f_steps` run `main: leaq 41, %rax` with
  labels and instantiate `evalT_ok_host`; `f_eval_none`/`f_none_steps` do the same without labels
  through `evalT_none_ok_host`; `f_step` instantiates `fuzzStep_unique` on the runner's step of
  `leaq`; `t_leaf` instantiates `fuzzStep_leaf` on `testq %rax, %rax`, whose AF is `undefined`
  (`test_effects`: `evalEffectsT` reports the `undefined` and resolves AF from the hash), for every
  hash.

Axioms: `lake env lean test/exec-diff/Axioms.lean` audits every constant declared in a
`KrakenRefinement.Exec.*` module: 320 theorems and 175 other constants, none outside `propext`,
`Classical.choice`, `Quot.sound`.

## What is NOT proved

* That `evalT` = `Executable.eval` and `evalEffectsT` = `evalEffects`. They are partial; the
  correspondence is the table above plus the differential test. **Mirror fidelity is a TCB item:
  tested, not proved.**
* Any converse: that every `step1` outcome is reached by `eval` (it follows one resolution of
  `undefined`, so it is not), or that `eval` returns at all.
* That eval's resolution of `undefined` (hash of the block-start registers) matches hardware; the
  theorems hold for every resolution, and hardware may choose differently. (The per-instruction
  fuzzer only keeps sequences whose result does not depend on the resolution, `stepDeterministic`.)
* Anything about `fakeLayout` programs whose size bound reaches `2^16` (about 4000 instructions at
  15 bytes each). The differential test computes the bound for the program of every `eval` case it
  runs and fails at `2^16`: at most 1290 over corpora 1-3 (the 69 hardware-test files, the
  hand-written and the 2000 random programs), 27225 for the concatenated leanXMSS program of
  corpus 4 (1885 directives). A `Host` for a given program needs the bound as a proof (`decide`
  for a literal program, as in the witnesses).
* `fuzzStep_leaf` covers one directive of positive size; the fuzzer also runs size-0 directives
  (labels), which are inert, and rejects jumps (`jmp` continuation fails), as the lemma reflects.
* The x86isa side: nothing here concerns the model or `StepSimFor`.

## TCB consequence

**Fuzzing `eval` against hardware is evidence for `step1`, modulo mirror fidelity.** The moduli, in
one place:

1. **Mirror fidelity** (tested, not proved): `eval` computes what `evalT` computes and `evalEffects`
   what `evalEffectsT` computes.
2. **The layout condition**: proved for the runner's `fakeLayout` programs below the `2^16` size
   bound (`fakeLayout_addrDeterminesOffset`, `fakeHost`); the bound holds for every program the
   differential test runs (computed and checked by `ExecDiff.lean` for every `eval` case: at most
   27225, `RESULTS.txt`), but is a per-program fact, not a theorem about the runner.
3. **Code addresses**: the hardware binary is laid out by the assembler, not by `fakeLayout`
   (the runner's comment, `KrakenRunnerX64.lean:122-123`). The theorems relate Kraken's states at
   `fakeLayout` addresses; the hardware run is a different, relocated run. The runner bridges this
   only by testing (it generates no labels, `before/after_current_instruction` or rip-relative
   operands, and `stepDeterministic` keeps only steps whose result is the same at `pc` and at
   `pc + 0x1000`), not by a theorem.

With these: if `eval` returns `s'` on a program, `s'` is reached by a chain of `step1` outcomes
(`evalT_ok_host`, or `evalT_none_ok_host` for the runner's `labels = none` calls), so a test that
compares `s'` with hardware is a test of states `step1` allows. Conversely, an `eval` error with
labels, other than fuel (`evalT_error_host`), or without labels, other than fuel and the GOT-slot
refusal "No GOT slot address mapping supplied" (`evalT_none_error_host`), is a reachable state where
`step1` is `False` for every postcondition. The GOT refusal is not a `step1` failure.

For the per-instruction fuzzer (moduli 1-3, with `evalEffectsT` for 1) the converse direction is
proved too. When a step reports `sawUndef = false`, `fuzzStep_unique` shows that its result is the
only outcome `step1` allows from that state, and that `step1` cannot fail there. A hardware run of
the same directive from the corresponding state (modulo 3) that ends in different data is then a
counterexample to `step1` itself: a bug in the semantics the refinement theorem is about, not only
in the test interpreter. Steps that resolve an `undefined` give only the one-sided `fuzzStep_leaf`; the runner
compares those only when the result does not depend on the hash.

For whole `eval` runs this uniqueness is not proved. The argument would chain `evalEffectsT_unique`
along `straightline`, but `handleEffectsT` keeps no `sawUndef` flag, so there is no hypothesis to
state it with.
