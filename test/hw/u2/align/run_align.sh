#!/usr/bin/env bash
# Stage U2: Kraken's alignment faults on the memory forms vs this CPU. From the repository root:
#   test/hw/u2/align/run_align.sh WORKDIR > test/hw/u2/align/run_align.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
gcc -O1 -mavx512f -mavx512vl -msha -msse4.1 -Wall -Wextra -o "$W/align_hw" test/hw/u2/align/align_hw.c
"$W/align_hw" > "$W/cpu.txt"
timeout 600 lake env lean test/hw/u2/align/AlignKraken.lean > "$W/kraken.txt"
echo "cases: $(wc -l < "$W/cpu.txt"); faults on the CPU: $(grep -c fault "$W/cpu.txt")"
if diff "$W/kraken.txt" "$W/cpu.txt"; then echo "Kraken = CPU on every case"; else echo "DIFFER"; fi
