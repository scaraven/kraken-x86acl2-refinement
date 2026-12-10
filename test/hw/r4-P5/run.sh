#!/usr/bin/env bash
# Stage P5 vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as t5/run.sh does.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/r4-P5/run.sh WORKDIR > test/hw/r4-P5/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/r4-P5/cmp.jsonl.gz, and WORKDIR/mutate.out,
# the stored test/hw/r4-P5/mutate.out (the store and flag mutation self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/r4-P5/cases.tsv HW_OUT=$W/p5.jsonl timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -3
python3 -I $d/hw.py mkinput p5 "$W/p5.jsonl" 2>/dev/null | "$W/runner" > "$W/p5-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/p5-cmp.jsonl" p5 "$W/p5.jsonl" "$W/p5-res.txt"
python3 -I $d/r4-P5/summary.py "$d/r4-P5/cases.tsv" "$W/p5-cmp.jsonl"
gzip -nc "$W/p5-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag,reg} on the run of run.sh (self-test: every mutated vector is caught)"
  for m in store flag reg; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" p5 "$W/p5.jsonl" "$W/p5-res.txt"
  done; } > "$W/mutate.out"
