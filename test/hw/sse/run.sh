#!/usr/bin/env bash
# Stage E10 (A-SSE as landed: SseMovRR) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX`:
#   test/hw/sse/run.sh WORKDIR > test/hw/sse/run.out
# Emit.lean writes the cases with the bytes `Enc.encodeAtX` emits (both hint directions);
# sse_hw.c runs them; check.py compares with the effect both sides were proved to have.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/sse
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_hw" $d/sse_hw.c
timeout 600 lake env lean --run $d/Emit.lean > "$W/cases.tsv"
"$W/sse_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the same results against the VEX.128 expectation (upper bytes cleared) must differ:"
python3 -I $d/check.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
