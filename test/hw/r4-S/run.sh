#!/usr/bin/env bash
# Round 4 stage S: the CR4/XCR0 pin. From the repository root, after `lake build Lockstep3`:
#   test/hw/r4-S/run.sh WORKDIR [HW_PER] > test/hw/r4-S/run.out
# 1. xgetbv.c: XCR0 and the OS-enabled CPUID bits of this host (the source of the pinned XCR0).
# 2. ctrs_census.py: every read of the control registers in the vendored model (ctrs_census.out).
# 3. PinCheck.lean + check.py: the model and xstepM under four CR4/XCR0 values, HW_PER random
#    states per form (default 200); then the checker's self-test (--mutate must report).
# 4. FaultGrid.lean + faults.py: `faultM` against the SDM fault table on a CR0/CR4/XCR0 grid;
#    then the self-test (--mutate must report).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
grep -m1 "model name" /proc/cpuinfo
uname -r
gcc -O2 -Wall -Wextra -o "$W/xgetbv" "$here/xgetbv.c"
"$W/xgetbv"
python3 -I "$here/ctrs_census.py" vendor/x86isa/Out > "$W/ctrs_census.out"
cmp "$W/ctrs_census.out" "$here/ctrs_census.out" && echo "# ctrs census: unchanged ($(wc -l < "$here/ctrs_census.out") lines)"
HW_PER=${2:-200} timeout 3600 lake env lean "$here/PinCheck.lean" > "$W/pin.tsv"
echo "# PinCheck: variants pin / r3 / noz / noy"
python3 -I "$here/check.py" "$W/pin.tsv"
echo "# self-test (manual-vex expected to run under r3): deviations reported"
python3 -I "$here/check.py" "$W/pin.tsv" --mutate | tail -1 || true
timeout 1800 lake env lean test/u2/ref/FaultGrid.lean > "$W/grid.tsv"
echo "# FaultGrid: faultM vs the SDM fault table"
python3 -I test/u2/ref/faults.py "$W/grid.tsv" | tail -4
echo "# self-test (EVEX XCR0 condition dropped): disagreements reported"
python3 -I test/u2/ref/faults.py "$W/grid.tsv" --mutate | tail -1 || true
