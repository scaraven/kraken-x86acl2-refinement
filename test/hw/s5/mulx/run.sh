#!/usr/bin/env bash
# Stage S5 (S_mulxMem: mulx r64/r32 with a memory source) vectors on this machine's CPU.
# From the repository root, after `lake build KrakenRefinement.Ext.LayoutX Lockstep3.Core`:
#   test/hw/s5/mulx/run.sh WORKDIR > test/hw/s5/mulx/run.out
# EmitMulxM.lean writes the cases with the bytes `Enc.encodeAtX` emits and Kraken's executed result
# (data memory included); mulx_mem_hw.c runs the bytes on this CPU (BMI2 required) with the data
# page mapped; check_mulx_mem.py compares CPU, Kraken and the product restated in Python.
# ModelMulxM.lean executes the x86isa model on the same bytes, registers and data bytes and
# compares it with Kraken's result. Each check has a self-test (--mutate, HW_MUTATE=1).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -qw bmi2 /proc/cpuinfo || { echo "this CPU has no BMI2"; exit 1; }
gcc -O2 -Wall -Wextra -o "$W/mulx_mem_hw" test/hw/s5/mulx/mulx_mem_hw.c
timeout 600 lake env lean --run test/hw/s5/mulx/EmitMulxM.lean > "$W/cases.tsv"
"$W/mulx_mem_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/s5/mulx/check_mulx_mem.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the operand read from offset 0, not 8 (cases whose expectation changes must differ):"
python3 -I test/hw/s5/mulx/check_mulx_mem.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
echo "# the model on the same cases (ModelMulxM.lean), then its self-test (data byte 8 incremented):"
HW_CASES="$W/cases.tsv" timeout 900 lake env lean test/hw/s5/mulx/ModelMulxM.lean 2>&1 | tail -1
HW_MUTATE=1 HW_CASES="$W/cases.tsv" timeout 900 lake env lean test/hw/s5/mulx/ModelMulxM.lean 2>&1 | tail -1
