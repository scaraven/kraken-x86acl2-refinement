#!/usr/bin/env bash
# Stage E12 (S_vex as landed: VexMovRR, VZeroUpper) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX`:
#   test/hw/vex/run.sh WORKDIR > test/hw/vex/run.out
# Emit.lean writes the cases with the bytes `Enc.encodeAtX` emits (both hint directions, C5 and
# C4) and Kraken's executed result; the E10 harness test/hw/sse/sse_hw.c runs the bytes on this
# CPU (zmm registers on AVX-512F hardware); check.py compares CPU with Kraken.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_hw" test/hw/sse/sse_hw.c
timeout 600 lake env lean --run test/hw/vex/Emit.lean > "$W/cases.tsv"
"$W/sse_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/vex/check.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the same results against the legacy-SSE expectation (upper bytes kept) must differ:"
python3 -I test/hw/vex/check.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
