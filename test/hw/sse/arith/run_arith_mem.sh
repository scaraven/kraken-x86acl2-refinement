#!/usr/bin/env bash
# Stage E14 (SseArithM: paddd/pshufd with a memory source) vectors on this machine's CPU
# (AVX-512F), Kraken and the x86isa model. From the repository root, after `lake build Lockstep3`:
#   test/hw/sse/arith/run_arith_mem.sh WORKDIR > test/hw/sse/arith/run_arith_mem.out
# The runner is E13b's test/hw/sse/mem/sse_mem_hw.c (same start state and line format).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/sse/arith
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_mem_hw" test/hw/sse/mem/sse_mem_hw.c
timeout 900 lake env lean $d/EmitArithMem.lean > "$W/cases.tsv"
"$W/sse_mem_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_arith_mem.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: upper bytes cleared, pshufd's selectors reversed; every 'agree' case must fail:"
python3 -I $d/check_arith_mem.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
