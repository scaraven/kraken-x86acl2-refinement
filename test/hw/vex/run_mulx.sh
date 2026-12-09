#!/usr/bin/env bash
# Stage E13a (S_mulx: mulx r64/r32 with a register source) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX`:
#   test/hw/vex/run_mulx.sh WORKDIR > test/hw/vex/run_mulx.out
# EmitMulx.lean writes the cases with the bytes `Enc.encodeAtX` emits and Kraken's executed
# result; vex_gpr_hw.c runs the bytes on this CPU (BMI2 required); check_mulx.py compares CPU,
# Kraken and the product restated in Python. The model is not executed.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -qw bmi2 /proc/cpuinfo || { echo "this CPU has no BMI2"; exit 1; }
gcc -O2 -Wall -Wextra -o "$W/vex_gpr_hw" test/hw/vex/vex_gpr_hw.c
timeout 600 lake env lean --run test/hw/vex/EmitMulx.lean > "$W/cases.tsv"
"$W/vex_gpr_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/vex/check_mulx.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: with hi and lo exchanged every case whose halves differ must differ:"
python3 -I test/hw/vex/check_mulx.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
