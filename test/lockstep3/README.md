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

Files: `Lockstep3/Core.lean` (the step check), `Lockstep3/Runner.lean` (bridge to the runner's
private `evalEffects`), `Lockstep3/Forms.lean` + `RunForms.lean` (random programs per census
form), `Lockstep3/Directed.lean` + `RunDirected.lean` (flag forms with operands aimed at each
CF/ZF/SF/OF class), `RunXmss.lean` + `setup.sh` (leanXMSS functions, in a Lake project with leanVM's
`RustcIngest`), `run.py` (parallel driver), `summarize.py` (tables), `cccount.py` (steps per condition code of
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
# leanXMSS
test/lockstep3/setup.sh LEANVM/formal W/proj
python3 test/lockstep3/run.py xmss --work W/xmss --proj W/proj --elfjson llvm.json --maxsteps 3000
python3 test/lockstep3/summarize.py xmss W/xmss
timeout 600 lake env lean test/lockstep3/Axioms.lean
```

`llvm.json` is the output of `test/encoder-vs-elf/run.sh` (functions, labels, GOT of the
LLVM-built leanXMSS ELF).
