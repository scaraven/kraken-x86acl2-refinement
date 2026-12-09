#!/usr/bin/env bash
# Stage E15 (VexMovLoad, VexMovStore; ymm stores for I-7) vectors on this machine's CPU
# (AVX-512F), Kraken and the x86isa model. From the repository root, after `lake build Lockstep3`:
#   test/hw/vex/mem/run_vexmem.sh WORKDIR > test/hw/vex/mem/run_vexmem.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/vex/mem
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_mem_hw" test/hw/sse/mem/sse_mem_hw.c
timeout 900 lake env lean $d/EmitVexMem.lean > "$W/cases.tsv"
"$W/sse_mem_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_vexmem.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the same results against the legacy-SSE load / dropped-store expectation must fail:"
python3 -I $d/check_vexmem.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
