#!/usr/bin/env bash
# Hardware vectors for the EVEX compressed displacement (disp8*N) on the 21 proved EVEX memory forms.
# From the repository root, after `lake build Lockstep3 KrakenRefinement.Manual.Step`:
#   test/hw/disp8n/run_d8n.sh WORKDIR > test/hw/disp8n/run_d8n.out
# EmitD8N.lean draws HW_PER (default 1000) cases per form and records Kraken's result and whether
# xstepM (the model with manual semantics) reaches it; test/hw/r4-P3/p3_hw.c runs the same bytes
# from the same start state on this CPU; test/hw/r4-P3/check_p3.py compares; coverage.py counts
# the ModRM.mod and displacement bytes the cases exercise. Then the self-test: the CPU run with
# the bytes left out must differ from Kraken on (nearly) every `in` case.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -mavx512f -Wall -Wextra -o "$W/p3_hw" test/hw/r4-P3/p3_hw.c
HW_PER=${HW_PER:-1000} timeout 3600 lake env lean test/hw/disp8n/EmitD8N.lean > "$W/cases.tsv"
"$W/p3_hw" < "$W/cases.tsv" > "$W/results.txt"
python3 -I test/hw/r4-P3/check_p3.py "$W/cases.tsv" "$W/results.txt"
python3 -I test/hw/disp8n/coverage.py "$W/cases.tsv"
echo "# self-test: the CPU without the instruction (P3_NOOP=1); in-cases equal to Kraken:"
P3_NOOP=1 "$W/p3_hw" < "$W/cases.tsv" > "$W/results-noop.txt"
python3 -I test/hw/r4-P3/check_p3.py "$W/cases.tsv" "$W/results-noop.txt" --noop | tail -1
