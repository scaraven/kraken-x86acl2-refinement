# Census of the leanXMSS instruction forms

`run.sh LEANVM_FORMAL_DIR ELFJSON_DIR WORKDIR` builds a Lake project (`setup.sh`, same recipe as
`test/encoder-vs-elf/setup.sh`) that elaborates leanVM's eight Kraken programs, runs `census`
(`Census.lean`) on the ELF facts of `test/encoder-vs-elf` (`llvm.json`, `gnu.json` in that
run's WORKDIR), and aggregates with `census.py`.

Results (`results/`):
* `raw-{llvm,gnu}.tsv`: one line per directive: function, index, address, size, kind, form key,
  AT&T text, matching hint, chosen candidate and its piece shape, ELF bytes, `pilotB`, `lib7B`
  (the Stage C1 library set `S_lib7`), all
  candidate shapes under all hints.
* `forms-{llvm,gnu}.tsv`: one line per form: family, count, `S_pilot` and `S_lib7` coverage, emitted
  encodings with counts, all-hint encodings (for the registers that occur), hints, number of
  functions, an example.
* `summary-{llvm,gnu}.txt`: totals and family counts.

`DecideCost.lean` is symlinked into that project but has no Lake target; run it there with
`timeout 1200 lake env lean DecideCost.lean` after `run.sh`. It measures deciding
`countInstrs`/`allInstrs` with the classifiers on the concrete programs with `decide +kernel`
(see `doc/evidence/stageC-plan.md`).

Discussion: `doc/evidence/census.md`.
