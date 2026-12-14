# TOOLCHAIN: Kraken and the x86isa model on one toolchain

Status: done. `/home/devops/riscv-fuzz/kraken-refinement` builds Kraken and the regenerated
x86isa model together on **leanprover/lean4:v4.36.0**, using the **kevaundray/kraken fork at
6930e39c**. A file that mentions both semantics type-checks. Nothing is committed.

## 1. Decision: kevaundray fork 6930e39c on v4.36.0 (option b)

### Evidence

- **Toolchains installed** (`ls ~/.elan/toolchains`): only `v4.29.0` and `v4.36.0`. The nightly
  `nightly-2026-09-21` is not installed.
- **How the fork relates to upstream.** I cloned the fork into
  `scratchpad/toolchain/kraken-fork` and fetched upstream.
  - `git merge-base 6930e39c 566929d1` = `bf9a5e33`.
  - The fork adds 4 commits on top of the merge base, all dated 2026-11-20:
    - indexed addresses without a base register;
    - register-base `bt`/`bts`;
    - parser fixes for tabs;
    - GOT slots and indirect branch targets.
  - Upstream 566929d1 is 48 commits past the merge base.
  - The fork's own `lean-toolchain` says `nightly-2026-09-21`. leanVM builds it with v4.36.0,
    and so do we: 10 modules build cleanly, see section 4.
- **The semantics files differ** (`git diff 6930e39c 566929d1 -- Kraken/...`). The changes below
  are in upstream and missing from the fork:
  - `Kraken/X64/Semantics.lean` (268 lines changed):
    - Upstream adds `Effects.resolve_label`. `ConstExpr`, `AddrExpr` and the operand `interp`
      functions become CPS and return `Effects`.
    - `class Labels` changes from `{label : Label → Int64, gotSlot : Label → Int64}` (fork) to
      `{label? : Label → Option Int64}` (upstream). **Upstream has no `gotSlot` and no `bt`/`bts`.**
  - `Kraken/X64/OmniSemantics.lean`:
    - The fork defines `step1 [Layout] [labels : Labels] (e : Executable) s post := (Executable.step e s .done labels).All post`.
      Upstream defines `step1 (e : Executable) s post := letI := e.labels; ...`.
    - Fork `Effects.All` has no `resolve_label` case.
    - Upstream adds `eventually_of_interp`, `step_at` and `ZeroSizePrefix`.
  - `Kraken/Layout.lean` (473 lines changed):
    - The fork has a global `class Layout (Instr Const)` with fields `start`,
      `instrSize : Nat → Nat` and `instrSize_pos`, and `Layout.apply`.
    - Upstream has `Layout p` and `WellFormedLayout p`, which depend on the program
      ("layout depends on Program", 15be5191).
  - `Kraken/OmniSemantics.lean`:
    - `Eventually` is the same inductive in both.
    - The fork keeps `step_cps` and `reg_dec_loop`.
    - Upstream replaces them with `tailrec_loop`/`LoopPost`.
  - `Kraken/X64/WP/Host.lean`:
    - Fork: `class Host {prog, layout : Layout, gotSlot, addr_determines_offset}`, plus a
      `Labels` instance built from `Executable.labels Host.exe Host.gotSlot`.
    - Upstream: `Host {prog, layout : WellFormedLayout prog}`.
  - `MachineState` and `MachineData` are the same in both.
- **What leanVM uses**, counted with grep in `formal/lean_sig_asm` and `formal/elf`:
  - names: `Labels` ×678, `Eventually` ×424, `step1` ×313, `Host.*` ×~800, `Placed` ×280
    (`Placed` is defined in leanVM `elf/Elf/X64/Basic.lean`, not in Kraken);
  - instructions and GOT: `gotSlot` ×42, `bt` ×12, `bts` ×15;
  - the committed `signatures-x86_64.s` has 46 `@GOTPCREL` references and 7 `bt`/`bts` uses.
  - These proofs cannot be stated against upstream: upstream has no `gotSlot` and no `bt`/`bts`,
    and it changes the `step1`/`Labels`/`Layout` signatures.

### Recommendation

Use **option (b)**: the fork on v4.36.0. Reasons:
1. The leanVM proofs we want to cover are written against it. A refinement theorem about
   upstream `step1` would not apply to their `Eventually (step1 Host.exe) …` facts.
2. The leanVM assembly needs `gotSlot` and `bt`/`bts`, which upstream cannot express.
3. v4.36.0 is installed and is what leanVM itself uses.

### What option (a), upstream 566929d1 on the nightly, would cost

- Fetch the nightly toolchain.
- Port the model again. The same v4.36-era issues are likely; unverified.
- Above all, either rebase leanVM onto upstream, or prove a theorem nobody downstream can use.
  Upstream lacks `bt`/`bts`/`gotSlot` today.

### Cost of option (b)

- We pin a fork that is behind upstream by 48 commits, including the label and layout refactors.
- If leanVM later moves to upstream, `step1`, `Labels` and `Layout` change shape. The
  statements would need porting, while `R` and the model side would carry over.

### Corrections to CONTEXT.md "Kraken semantics facts" (written for upstream)

Under the fork:
- There is no `resolve_label`, so "a label that fails to resolve → False" does not apply.
  - Labels are a total function given by a `[Labels]` instance.
  - With `Host`, `Executable.labels` maps an unknown label to `-1`.
  - `gotSlot` is an arbitrary function supplied by the `Host`.
  - So the relation `R` must tie `gotSlot l` to GOT memory contents in `dmem`, or exclude GOT use.
- Layout is a global `[Layout]` with `instrSize_pos`. Instructions always have size > 0;
  labels have size 0; data directives take their byte size.
- `step1` takes `[Layout] [Labels]` as instance arguments, not the program's own layout.

## 2. Porting lean-sail v6 and the model to v4.36.0

Layout: **copies vendored inside the package**, linked by path requires:
- `vendor/lean-sail`: `git archive` of lean-sail v6 = `c816ea7` (the rev pinned by
  sail-x86-from-acl2), plus `PROVENANCE`.
- `vendor/lean-sail-v4.36.patch`: the diff against upstream.
- `vendor/x86isa/{Out/, Out.lean, lakefile.toml, lean-toolchain, PROVENANCE}`: the generated
  model after post-processing.
- Root `lakefile.toml` requires `Kraken` (git, the fork rev, as in leanVM) and `out`
  (path `vendor/x86isa`). `out` requires `Sail` (path `../lean-sail`).

Why vendor rather than use a path into sail-x86-from-acl2:
- That checkout stays on v4.29 for the other agents, so it is untouched (task 5).
- The package becomes self-contained and reproducible.

Regenerability:
- `scripts/import-model.sh [SRC]` copies `SRC/Out` and `SRC/Out.lean`. SRC defaults to
  `sail-x86-from-acl2/lean`.
- It then runs `scripts/postprocess_model.py` and writes `vendor/x86isa/PROVENANCE`.
- Current input sha256 = `68e4d98b…945e`.
- Check: a fresh copy of the pipeline output, post-processed by the script, is byte-identical
  to `vendor/x86isa/Out` (`diff -r` clean).
- The script is idempotent and asserts how many times each edit fires.
- To regenerate after a pipeline change, run `scripts/import-model.sh`. It could also be called
  from `scripts-2026/full.sh`.

### lean-sail changes (not in the model TCB)

1. `lean-toolchain`: v4.29.0 → v4.36.0.
2. `vendor/lean-sail/Sail/ArchSemSequential.lean`, in `interpretSailEffects`, adds an explicit
   `haveI : Decidable ((0:Nat) < choice) := Nat.decLt 0 choice`.
   - Cause: v4.36 instance search no longer unfolds `def FinChoice := Nat`.
   - The decision procedure is the same one as before.
   - This is the ArchSem (V2) interpreter. The model uses ConcurrencyInterfaceV1 and never
     calls it.
   - The diff is in `vendor/lean-sail-v4.36.patch` and
     `lifecycle-design/lean-sail-v4.36.diff`.

### Model changes

These are TCB edits, but all are syntactic and applied by script. Full diff:
`lifecycle-design/model-postprocess.diff`, 189 changed lines.

- **T1 assert-paren** (toolchain). v4.36 parses a do-element that starts with `assert e` as the
  new experimental intrinsic-verification `assert`.
  - The fix wraps each of the 50 generated `assert (c) "msg"` lines in parentheses, so they
    parse as the same term application, a call of `Out.assert`.
  - Files: Prelude, Paging, LinearMemory, Registers, RegisterAccessors, Bit, PushAndPop.
- **T2 choice-generic** (decision 3). See section 3.
- **T3 unwrapValue**. The unused backend helper `unwrapValue` runs from
  `default : SequentialState ..`, which exists only for `trivialChoiceSource`.
  - Its parameter type is set to `PreSailM RegisterType trivialChoiceSource exception α`,
    which is the old meaning of `SailM α`.
  - The script asserts that nothing calls it.
- **T4 legacy-do in Out.Logging** (toolchain). This is a v4.36 performance regression.
  - The new `do` elaborator is exponential in the number of `(pure (f (← m)))` statements in
    one block.
  - Probe on copies of `printState`: 10 statements took 1.4 s, 12 took 3.7 s, 14 took 13.5 s.
    The full module did not finish in over 7 min and grew to 11 GB.
  - The same blow-up happens without T2, in a T1-only copy, so T2 is not the cause.
  - Fix: Out.Logging (print helpers only) gets `set_option backward.do.legacy true`, the
    elaborator v4.29 used. With it, 18 statements take 0.75 s.
  - The legacy elaborator cannot be used globally. v4.36 parses `(← do …)` as a do-element
    that only the new elaborator accepts ("legacy `do` elaborator only supports a term after
    `←`"), and 18 modules use that form.
  - Consequence: Logging's terms come from the legacy elaborator and every other module's from
    the new one. Logging only holds print helpers, so this does not matter for proofs.
- **Behaviour check.** `test/ModelSmoke.lean` (`lake build ModelSmoke`) is
  sail-x86-from-acl2's `Smoke.lean`, run at `⟨trivialChoiceSource⟩`.
  - A `#guard_msgs` checks the output against the v4.29 run, verbatim: add, add with
    overflow, sub, paddd, pshufd, and the expected addps model error. **Identical.**

Other v4.36 messages, not fixed: an `Ambiguous namespace PreSail` warning in lean-sail
`Sail.lean`, a warning only.

## 3. ChoiceSource outcome: done (minimal, type-checks, in the pipeline step)

Findings:
- The Sail 0.20.3 Lean backend hard-codes the string
  (`pretty_print_lean.ml:1517`: `"PreSailM RegisterType trivialChoiceSource exception"`).
- There is no backend option for it, so the change is a post-processing step (T2), not a hand
  edit.

How it works:
- `vendor/x86isa/Out/Defs.lean` gets
  `@[nospecialize] class SailChoice where src : ChoiceSource`, then `variable [SailChoice]`,
  then `abbrev SailM := PreSailM RegisterType SailChoice.src exception` (likewise `SailME`).
- Every module, and `Out.lean`, gets `variable [SailChoice]` right after `namespace Out`.
- Lean includes the instance only in declarations whose type mentions it. Pure helpers are
  unchanged; for example `x86_print_bits` takes no instance.
- Result: `@x86_fetch_decode_execute : [inst : SailChoice] → Unit → SailM Unit`.
- A theorem quantifies with `∀ cs : ChoiceSource, letI : SailChoice := ⟨cs⟩; …`; see
  `KrakenRefinement/Smoke.lean`.
- At `⟨trivialChoiceSource⟩`, `SailChoice.src` reduces to `trivialChoiceSource` by `rfl`, so the
  original model is recovered definitionally.
- `Out.lean`'s executable `main` gets a local `letI : SailChoice := ⟨trivialChoiceSource⟩`.
  There is no global instance, so nothing gets a choice source silently.

Why `@[nospecialize]`:
- It affects code generation only.
- Without it, the LCNF compiler specialises the whole model at each concrete instance:
  - compiling the smoke harness hit the 200000-heartbeat limit in the LCNF compiler;
  - `Out.lean` took 28 s instead of 0.9 s.
- Interleaved A/B on Out.EvexOpcodesDispatch, with and without the attribute, over 4 pairs on a
  loaded host:
  - CPU: with 54, 44, 34, 28 s; without 51, 32, 29, 31 s, i.e. within noise;
  - memory: 2.3–2.4 GB either way.

Caveat:
- `Inhabited (SequentialState RT (SailChoice.src ⟨trivialChoiceSource⟩))` is not found by
  instance search, because it does not reduce the projection.
- Harnesses must write `(default : SequentialState RegisterType trivialChoiceSource)`, as
  `test/ModelSmoke.lean` does.

## 4. Package and build numbers

Files (excluding corpus/, doc/, satisfiability/, which belong to other agents):
```
lean-toolchain            leanprover/lean4:v4.36.0
lakefile.toml             requires Kraken (fork 6930e39c, git) + out (vendor/x86isa);
                          libs KrakenRefinement (default), ModelSmoke (test/, opt-in)
lake-manifest.json
KrakenRefinement.lean     root: imports .Imports, .Smoke
KrakenRefinement/Imports.lean  import Kraken.X64.OmniSemantics, Kraken.X64.WP.Host, Out.Step
KrakenRefinement/Smoke.lean    modelStepOk / bothMentioned: one Prop mentioning
                               Eventually (step1 e) post s and x86_fetch_decode_execute,
                               ∀ cs : ChoiceSource; `example : True` with @step1,
                               @Eventually, @x86_fetch_decode_execute
test/ModelSmoke.lean      behavioural regression vs v4.29 (#guard_msgs)
scripts/import-model.sh, scripts/postprocess_model.py
vendor/lean-sail/, vendor/lean-sail-v4.36.patch, vendor/x86isa/
```

Extra checks (probe in `scratchpad/toolchain/probe/vis.lean`):
- From our non-module file, `step1 e s post = (Executable.step e s .done l).All post` holds by
  `rfl`.
- `unfold x86_fetch_decode_execute` works.
- `#print axioms step1` gives only `[propext, Classical.choice, Quot.sound]`.

Lake warns that Kraken "is designed for use with the module system". Our files are not
`module`s, which is harmless and means they see all bodies.

Build numbers. Method: `/usr/bin/time -v timeout … lake build`. Max RSS is the largest single
child process, i.e. the peak for one module. The host is shared, with load average 7–85 during
the runs, so wall times vary by up to 3×.

| Build | Wall | CPU (user+sys) | Peak RSS |
|---|---|---|---|
| Fully cold root `lake build`, all `.lake` removed incl. Kraken (183 jobs) | 55.5 s | 190 s | 2.40 GB |
| ↳ sum of per-module times | 161.8 s | | |
| ↳ x86isa model, imported part | 141.3 s | | |
| ↳ Kraken, 10 modules | 11.7 s | | |
| ↳ lean-sail | 8.9 s | | |
| ↳ our 3 modules | 2.1 s | | |
| Same build, earlier run at higher load | 2:09 | 252 s | 2.40 GB |
| Model package alone, earlier run (all 163 jobs incl. Out.lean) | 45 s | 148 s | 2.37 GB |
| Warm no-op | 0.25 s | | 0.17 GB |
| Warm after editing Smoke.lean | 0.95 s | | 1.67 GB |

- Biggest modules: Out.EvexOpcodesDispatch 19–72 s depending on load (26 s in the cold run),
  Vex 12 s, Step 9 s, TwoByte 7 s.
- In the v4.29 log (`/tmp/x86-regen/leanbuild8.log`) the same four took 62, 51, 27 and 16 s.
  So v4.36 is not slower than v4.29 on the model, though the comparison is not interleaved.
- Mathlib: Kraken has no dependencies (empty manifest), so there is no Mathlib to fetch or
  rebuild.

## 5. Issues hit, and fixes

1. The `0 < choice` instance in lean-sail ArchSemSequential: explicit `Nat.decLt`.
2. `assert` as a do keyword: T1.
3. `unwrapValue` needs `Inhabited` state: T3.
4. Out.Logging blew up exponentially under the new do elaborator. I first tried legacy
   globally; it broke on `(← do …)`. Fixed with T4, file-local.
5. `Out.lean` failed to synthesize `SailChoice`, because the script first skipped `Out.lean`.
   Fixed by adding `variable` there plus `letI` in `main`.
6. LCNF compiler specialisation blew up: `@[nospecialize]` on the class.
7. Unrelated slow builds from another agent shared the host; measured anyway, with load noted.

## 6. What remains / notes for other agents

- **Fork semantics.**
  - `R` and `step_sim` must be stated against the fork's `step1 [Layout] [Labels]`, or a
    `Host`.
  - GOT handling (`gotSlot`) needs a relation clause, or a `Supported` exclusion.
  - The "Kraken semantics facts" in CONTEXT.md are written for upstream; see the end of section 1.
- **Committing.** Should vendor/x86isa (36 MB of generated Lean) be committed? Two options:
  - commit it, for reproducibility without the pipeline;
  - or gitignore `vendor/x86isa/Out*` and regenerate with `scripts/import-model.sh`.
  This is the orchestrator's call.
- **Upstreaming.** The T2 change could go upstream as a Sail Lean backend option, e.g. emit
  `SailM` over a `ChoiceSource` class. Not done.
- **Unverified.** Whether lean-sail upstream already has a v4.36-compatible tag. I did not check
  the network for newer tags.
