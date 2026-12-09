#!/usr/bin/env bash
# Stage E14 (SseArithRR: paddd xmm, xmm and pshufd xmm, xmm, imm8) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX Lockstep3.Core`:
#   test/hw/sse/arith/run_arith.sh WORKDIR > test/hw/sse/arith/run_arith.out
# EmitArith.lean writes the cases with the bytes `Enc.encodeAtX` emits and Kraken's executed
# result; the E10 harness test/hw/sse/sse_hw.c runs the bytes on this CPU; check_arith.py compares
# CPU with Kraken and Kraken with the effect restated in Python. ModelArith.lean executes the
# x86isa model on the same bytes and start registers and compares it with Kraken's result
# (HW_MUTATE=1: its self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_hw" test/hw/sse/sse_hw.c
timeout 600 lake env lean --run test/hw/sse/arith/EmitArith.lean > "$W/cases.tsv"
"$W/sse_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/sse/arith/check_arith.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: expectation with the upper bytes cleared, pshufd's selectors reversed;" \
  "every case must differ:"
C=test/hw/sse/arith/check_arith.py
python3 -I "$C" "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
echo "# the model on the same cases (ModelArith.lean), then its self-test (expects no change):"
M=test/hw/sse/arith/ModelArith.lean
HW_CASES="$W/cases.tsv" timeout 900 lake env lean "$M" 2>&1 | tail -1
HW_MUTATE=1 HW_CASES="$W/cases.tsv" timeout 900 lake env lean "$M" 2>&1 | tail -1
