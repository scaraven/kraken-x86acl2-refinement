# Three-way lockstep (DESIGN §5.3 M3 harness, Stage D item 2)

For each executed Kraken step from `(s, σ)` with `R s σ`: Kraken's `step1` leaves (undefined
values found by search, not by a hash), Kraken's interpreters (`Executable.eval`'s handler, the
fuzz runner's `evalEffects`, their total mirrors `handleEffectsT`/`evalEffectsT`, block-level
`Executable.eval` vs `evalT`), and x86isa's `x86_fetch_decode_execute` run `n` times under three
`SailChoice` sources. Checks (a) interpreter results are leaves, (b) some leaf passes the proved
Bool checkers of `KrakenRefinement/Check` (`checkR`, `frameB`, `sameDomB`; `stepSim_at_of_checks`
turns them into `StepSimFor`'s conclusion for that step), (c) eval's own leaf not R-related
(demonic) is counted; a step with no R-related leaf stops the run as a soundness-bug candidate.
Results and their reading: `doc/evidence/lockstep3.md`.

**Port to upstream Kraken (2026-12-09, `doc/PORT-KRAKEN-MAIN.md`).** Upstream removed
`Executable.straightline`, and `Executable.eval` now runs one `Executable.step` per call. The block
check therefore compares two independent computations: Kraken's `Executable.eval` and the mirror
`evalT`. Its third leg (`rC`, reported as `evalBody`; it was reported as `chain` before round 2 of the port) is now `Executable.eval.handleEffects`
applied to one `Executable.step`, which is the body of one `eval` call, so it is not an independent
chain any more; on the fork it was the chain of per-directive steps that `straightline` was
compared against. `mkHost` now also refuses a program that defines a label twice (upstream's
`WellFormedLayout.unique_labels`). The generators reach no such program: regenerating the
programs of the commands below without running them (forms: 90 forms × 12 states, seed 1, `K`
10; directed: 44 flag forms, 12 per class, seed 1) gives 1080 and 3732 parsed programs, none with
a duplicate label. The hardware runners of `test/hw` that also call `mkHost` reach none either:
`RunHw.lean`'s forms mode is the same 1080 programs and its directed mode (2 per class) a subset
of the 3732; its sweep mode (9528 one-instruction programs) and every case file read by
`RunCases.lean` (12 files, 2240 lines) and `RunRep.lean` (`rep/cases.tsv`, 181 lines) parse with
no duplicate label. The leanXMSS hosts of `RunXmss.lean` have distinct labels by `<x>_wf`. The
runners were typechecked on the new pin but not rerun.

Files: `Lockstep3/Core.lean` (the step check), `Lockstep3/Runner.lean` (bridge to the runner's
private `evalEffects`), `Lockstep3/Forms.lean` + `RunForms.lean` (random programs per census
form), `Lockstep3/Directed.lean` + `RunDirected.lean` (flag forms with operands aimed at each
CF/ZF/SF/OF class), `RunXmss.lean` (leanXMSS functions; it now imports the vendored programs of `vendor/leanxmss`
and `HwVec.Emit`, and runs at the repository root after `lake build Lockstep3 HwVec LeanXmss`:
see its docstring. `setup.sh`, the older Lake project with leanVM's `RustcIngest`, no longer
builds next to the vendored library; the stored `results/xmss.jsonl.gz` rows came from it, and
the new way reproduced memcpy:0's three stored rows exactly, ignoring `ms`; the other jobs
were not rerun row for row), `run.py` (parallel driver), `summarize.py` (tables), `cccount.py` (steps per condition code of
the flag readers), `regen.sh` (regenerates every `results/*.md` from the stored
`results/*.jsonl.gz`; `summarize.py` reads unpacked `forms.*.jsonl` / `xmss.*.jsonl`, which
`regen.sh` writes), `cells-pass3.tsv` + `ClCount.lean` (ext-mode cells and the count of their `cl`
programs, stored in `results/clcounts.tsv`), `cells-pass4.tsv` (the zero-count-only cells, run
with `--cnt0`), `Axioms.lean` (axiom audit of the checkers' soundness lemmas).

```
# from the repository root, after `lake build Lockstep3`
python3 test/lockstep3/run.py forms --work W/forms --jobs 14 --nstates 12 --k 10
python3 test/lockstep3/summarize.py forms W/forms
# directed (form x flag class) runs; summarize.py reads random and directed rows from one directory
python3 test/lockstep3/run.py forms --directed --work W/forms --jobs 44 --perclass 12 --k 10
# ext mode on the cells the directed search misses (pass 3)
python3 test/lockstep3/run.py forms --directed --cells test/lockstep3/cells-pass3.tsv --work W/forms --jobs 7 --perclass 30 --k 10
# the zero-count-only cells (round 1)
python3 test/lockstep3/run.py forms --directed --cells test/lockstep3/cells-pass4.tsv --cnt0 --seed 2 --work W/forms --jobs 3 --perclass 12 --k 10
# mutation self-test on one form (also mframe:add, merr:add for model-side perturbations)
python3 test/lockstep3/run.py forms --work W/mut --jobs 1 --kmut flag:add --only "add a64 w64 r64,r64"
# leanXMSS: the stored rows came from the setup.sh project below, which no longer builds next to
# vendor/leanxmss; run one job at the repository root instead (RunXmss.lean's docstring):
#   L3_JOB=memcpy:0 L3_MAXSTEPS=3000 L3_ELFJSON=llvm.json L3_OUT=rows.jsonl \
#     timeout 7200 lake env lean test/lockstep3/RunXmss.lean
test/lockstep3/setup.sh LEANVM/formal W/proj
python3 test/lockstep3/run.py xmss --work W/xmss --proj W/proj --elfjson llvm.json --maxsteps 3000
python3 test/lockstep3/summarize.py xmss W/xmss
timeout 600 lake env lean test/lockstep3/Axioms.lean
```

`llvm.json` is the output of `test/encoder-vs-elf/run.sh` (functions, labels, GOT of the
LLVM-built leanXMSS ELF).
