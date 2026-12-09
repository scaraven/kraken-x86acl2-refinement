#!/usr/bin/env bash
# Stage S1 BMI2 vectors (rorx, shlx, shrx, sarx with a register source, 32 and 64 bits) on this
# machine's CPU, as test/hw/vex/run_mulx.sh does for mulx. From the repository root, after
# `lake build KrakenRefinement.Ext.LayoutX Lockstep3.Core`:
#   test/hw/s1/run_bmi2.sh WORKDIR > test/hw/s1/run_bmi2.out
# EmitBmi2.lean writes the cases with the bytes `Enc.encodeAtX` emits and Kraken's executed result;
# test/hw/vex/vex_gpr_hw.c runs the bytes on this CPU; check_bmi2.py compares CPU, Kraken and the
# effect restated in Python; test/hw/vex/ModelMulx.lean (generic over GPR-only instructions)
# executes the x86isa model on the same bytes and start registers and compares it with Kraken's
# result, rflags unchanged (HW_MUTATE=1: its self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -qw bmi2 /proc/cpuinfo || { echo "this CPU has no BMI2"; exit 1; }
gcc -O2 -Wall -Wextra -o "$W/vex_gpr_hw" test/hw/vex/vex_gpr_hw.c
timeout 600 lake env lean --run test/hw/s1/EmitBmi2.lean > "$W/bmi2.tsv"
"$W/vex_gpr_hw" < "$W/bmi2.tsv" > "$W/bmi2-results.txt"
python3 -I test/hw/s1/check_bmi2.py "$W/bmi2.tsv" "$W/bmi2-results.txt" | tail -1
echo "# DIFFER lines (none expected):"
python3 -I test/hw/s1/check_bmi2.py "$W/bmi2.tsv" "$W/bmi2-results.txt" | grep DIFFER || true
echo "# self-test: with the count unmasked, every case whose effect changes must differ:"
python3 -I test/hw/s1/check_bmi2.py "$W/bmi2.tsv" "$W/bmi2-results.txt" --mutate | tail -1 || true
echo "# the model on the same cases (ModelMulx.lean), then its self-test (expects no change):"
HW_CASES="$W/bmi2.tsv" timeout 900 lake env lean test/hw/vex/ModelMulx.lean 2>&1 | tail -1
HW_MUTATE=1 HW_CASES="$W/bmi2.tsv" timeout 900 lake env lean test/hw/vex/ModelMulx.lean 2>&1 | tail -1
