#!/usr/bin/env bash
# Stage S4 vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as rot816/run.sh does.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s4/run.sh WORKDIR > test/hw/s4/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/s4/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/s4/cases.tsv HW_OUT=$W/s4.jsonl timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -3
python3 -I $d/hw.py mkinput s4 "$W/s4.jsonl" 2>/dev/null | "$W/runner" > "$W/s4-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s4-cmp.jsonl" s4 "$W/s4.jsonl" "$W/s4-res.txt"
python3 -I $d/s4/summary.py "$d/s4/cases.tsv" "$W/s4-cmp.jsonl"
gzip -nc "$W/s4-cmp.jsonl" > "$W/cmp.jsonl.gz"
