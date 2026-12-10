#!/usr/bin/env bash
# Stage U2 hardware vectors (comparison (c)). From the repository root, after
# `lake build Lockstep3 KrakenRefinement.Manual.Statement`:
#   test/hw/u2/run_u2.sh WORKDIR > test/hw/u2/run_u2.out
# EmitU2.lean draws HW_PER (default 1000) cases per form and records Kraken's result and whether
# the model with manual semantics (xstepM) reaches it; u2_hw.c runs the same bytes from the same
# start state on this CPU; check_u2.py compares. Then the self-test: the CPU run with the bytes
# left out must differ from Kraken on (nearly) every case.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -mavx512f -Wall -Wextra -o "$W/u2_hw" test/hw/u2/u2_hw.c
HW_PER=${HW_PER:-1000} timeout 3600 lake env lean test/hw/u2/EmitU2.lean > "$W/cases.tsv"
"$W/u2_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/u2/check_u2.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the CPU without the instruction (U2_NOOP=1); cases that differ from Kraken:"
U2_NOOP=1 "$W/u2_hw" < "$W/cases.tsv" > "$W/results-noop.txt"
python3 -I test/hw/u2/check_u2.py "$W/cases.tsv" "$W/results-noop.txt" --noop | tail -1
