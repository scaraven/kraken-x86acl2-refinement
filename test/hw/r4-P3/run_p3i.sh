#!/usr/bin/env bash
# Round 4 stage P3 (pass 3) hardware vectors for the EVEX memory forms of vprord, vpsrld,
# vpternlogd.
# From the repository root, after `lake build Lockstep3 KrakenRefinement.Manual.Step`:
#   test/hw/r4-P3/run_p3i.sh WORKDIR > test/hw/r4-P3/run_p3i.out
# EmitP3I.lean draws HW_PER (default 1000) cases per form and records Kraken's result and whether
# xstepM (the model with manual semantics) reaches it; p3_hw.c runs the same bytes from the same
# start state on this CPU; check_p3.py compares. Then the self-test: the CPU run with the bytes
# left out must differ from Kraken on (nearly) every `in` case.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -mavx512f -Wall -Wextra -o "$W/p3_hw" test/hw/r4-P3/p3_hw.c
HW_PER=${HW_PER:-1000} timeout 3600 lake env lean test/hw/r4-P3/EmitP3I.lean > "$W/cases.tsv"
"$W/p3_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/r4-P3/check_p3.py "$W/cases.tsv" "$W/results.txt"
echo "# self-test: the CPU without the instruction (P3_NOOP=1); in-cases equal to Kraken:"
P3_NOOP=1 "$W/p3_hw" < "$W/cases.tsv" > "$W/results-noop.txt"
python3 -I test/hw/r4-P3/check_p3.py "$W/cases.tsv" "$W/results-noop.txt" --noop | tail -1
