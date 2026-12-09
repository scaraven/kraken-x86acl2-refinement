#!/usr/bin/env bash
# Stage S4b vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as s4/run.sh does; the summary is s4's.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s4b/run.sh WORKDIR > test/hw/s4b/run.out
# It also writes WORKDIR/cmp.jsonl.gz (the stored test/hw/s4b/cmp.jsonl.gz) and WORKDIR/mutate.out
# (the stored test/hw/s4b/mutate.out: the store and flag mutation self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/s4b/cases.tsv HW_OUT=$W/s4b.jsonl timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -3
python3 -I $d/hw.py mkinput s4b "$W/s4b.jsonl" 2>/dev/null | "$W/runner" > "$W/s4b-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s4b-cmp.jsonl" s4b "$W/s4b.jsonl" "$W/s4b-res.txt"
python3 -I $d/s4/summary.py "$d/s4b/cases.tsv" "$W/s4b-cmp.jsonl"
gzip -nc "$W/s4b-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag} on the run of run.sh (self-test: every mutated vector is caught)"
  for m in store flag; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" s4b "$W/s4b.jsonl" "$W/s4b-res.txt"
  done; } > "$W/mutate.out"
