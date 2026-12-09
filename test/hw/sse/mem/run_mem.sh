#!/usr/bin/env bash
# Stage E13b (SseMovLoad, SseMovStore) vectors on this machine's CPU (AVX-512F), Kraken and the
# x86isa model. From the repository root, after `lake build Lockstep3`:
#   test/hw/sse/mem/run_mem.sh WORKDIR > test/hw/sse/mem/run_mem.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/sse/mem
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_mem_hw" $d/sse_mem_hw.c
timeout 900 lake env lean $d/EmitMem.lean > "$W/cases.tsv"
"$W/sse_mem_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_mem.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the same results against the VEX.128 load / dropped-store expectation must fail:"
python3 -I $d/check_mem.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
