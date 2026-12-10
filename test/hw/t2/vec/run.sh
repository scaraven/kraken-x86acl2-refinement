#!/usr/bin/env bash
# Stage T2 (items 1 and 2): vmovaps/vmovdqa (register, load, store, misaligned operands) and
# shlx/shrx/sarx/rorx with a memory source, at seven address-size-64 operands, on this machine's
# CPU (AVX-512F, BMI2), Kraken and the x86isa model. From the repository root, after
# `lake build Lockstep3 KrakenRefinement.Ext.LayoutX`:
#   test/hw/t2/vec/run.sh WORKDIR > test/hw/t2/vec/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/t2/vec
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_any_hw" test/hw/s7/vec/sse_any_hw.c
timeout 900 lake env lean $d/EmitT2.lean > "$W/cases.tsv"
"$W/sse_any_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_t2.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: restated 4 bytes further on (register moves: from the next register), must fail:"
python3 -I $d/check_t2.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
