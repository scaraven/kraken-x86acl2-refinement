#!/usr/bin/env bash
# Stage E13a (S_vexPadd: vpaddd xmm/ymm, three registers) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX Lockstep3.Core`:
#   test/hw/vex/run_padd.sh WORKDIR > test/hw/vex/run_padd.out
# EmitPadd.lean writes the cases with the bytes `Enc.encodeAtX` emits (both source orders, C5 and
# C4) and Kraken's executed result; the E10 harness test/hw/sse/sse_hw.c runs the bytes on this
# CPU; check_padd.py compares CPU with Kraken and Kraken with the lane-wise sum restated in Python.
# ModelPadd.lean executes the x86isa model on the same bytes and start registers and compares it
# with Kraken's result (HW_MUTATE=1: its self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_hw" test/hw/sse/sse_hw.c
timeout 600 lake env lean --run test/hw/vex/EmitPadd.lean > "$W/cases.tsv"
"$W/sse_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/vex/check_padd.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: against an expectation keeping the destination's upper bytes every case must differ:"
python3 -I test/hw/vex/check_padd.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
echo "# the model on the same cases (ModelPadd.lean), then its self-test (expects no change):"
HW_CASES="$W/cases.tsv" timeout 900 lake env lean test/hw/vex/ModelPadd.lean 2>&1 | tail -1
HW_MUTATE=1 HW_CASES="$W/cases.tsv" timeout 900 lake env lean test/hw/vex/ModelPadd.lean 2>&1 | tail -1
