#!/usr/bin/env bash
# Stage S5 `vpaddd xmm/ymm, xmm/ymm, [m]` vectors on this machine's CPU (AVX-512F), Kraken and the
# x86isa model, before the proofs. From the repository root, after `lake build Lockstep3`:
#   test/hw/s5/vpaddd/run.sh WORKDIR > test/hw/s5/vpaddd/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/s5/vpaddd
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_mem_hw" test/hw/sse/mem/sse_mem_hw.c
timeout 900 lake env lean $d/EmitVpadddM.lean > "$W/cases.tsv"
"$W/sse_mem_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_vpaddd_mem.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the same results against a load 4 bytes further on must fail:"
python3 -I $d/check_vpaddd_mem.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
