#!/usr/bin/env bash
# Stage S7 (pass 2): the vector/VEX/mulx memory forms with rip-relative and base-less operands, on
# this machine's CPU (AVX-512F, BMI2), Kraken and the x86isa model. From the repository root,
# after `lake build Lockstep3 KrakenRefinement.Ext.LayoutX`:
#   test/hw/s7/vec/run.sh WORKDIR > test/hw/s7/vec/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/s7/vec
gcc -O2 -mavx -Wall -Wextra -o "$W/sse_any_hw" $d/sse_any_hw.c
timeout 900 lake env lean $d/EmitVec.lean > "$W/cases.tsv"
"$W/sse_any_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_vec.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the moves against the restated effect 4 bytes further on must fail:"
python3 -I $d/check_vec.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
