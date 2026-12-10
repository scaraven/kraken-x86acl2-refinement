#!/usr/bin/env bash
# Stage T2 (item 3): every `Enc.encX` memory form at address size 32 (S7's 20 cells, this stage's
# vmovaps/vmovdqa and BMI2 memory forms) at five address-size-32 operands with garbage in the
# address registers' upper halves, on this machine's CPU (AVX-512F, BMI2), Kraken and the x86isa
# model. From the repository root, after `lake build Lockstep3 KrakenRefinement.Ext.LayoutX`:
#   test/hw/t2/a32/run.sh WORKDIR > test/hw/t2/a32/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/t2/a32
gcc -O2 -mavx -Wall -Wextra -o "$W/a32_hw" $d/a32_hw.c
timeout 900 lake env lean $d/EmitA32.lean > "$W/cases.tsv"
"$W/a32_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I $d/check_a32.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: restated 4 bytes further on, every successful case must fail:"
python3 -I $d/check_a32.py "$W/cases.tsv" "$W/results.txt" --mutate | tail -1 || true
