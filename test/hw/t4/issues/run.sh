#!/usr/bin/env bash
# The Lean-evaluated counterexamples of issues I-110 and I-111: RunT4.lean (`#eval`, the executed
# model and Kraken) on the probe rows of ../cases.tsv named in i110.tsv / i111.tsv. From the
# repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/t4/issues/run.sh WORKDIR
# writes test/hw/t4/issues/i110.out and i111.out. The CPU's outcome for the same rows is in
# ../run.out and ../cmp.jsonl.gz (all nine are MODEL WRONG there).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/t4/issues
for i in i110 i111; do
  HW_CASES=$d/$i.tsv HW_OUT=$W/$i.jsonl timeout 1800 lake env lean test/hw/t4/RunT4.lean > "$W/$i.log" 2>&1
  python3 -I $d/show.py "$W/$i.jsonl" > $d/$i.out
done
