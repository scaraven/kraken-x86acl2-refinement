#!/usr/bin/env bash
# Round 4 stage U1: raw-byte vectors for the instructions the regenerated model changed and that
# Kraken lacks or that only stage P5 will prove (MOVBE, ADCX, ADOX, (V)MOVMSKPS/PD).
# From the repository root:  test/hw/r4-U1/run.sh WORKDIR [N] [OLD_REPO] > test/hw/r4-U1/run.out
# N cases per form (default 500, seed 4). OLD_REPO (optional): a checkout with a built model
# whose ModelRaw run is compared with the same CPU results (the round-3 model at 6b9744c).
# Self-test: the CPU run with every instruction byte replaced by NOP must differ on (nearly)
# every completing case.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-500}
here=$(cd "$(dirname "$0")" && pwd)
grep -m1 "model name" /proc/cpuinfo
python3 -I "$here/gen.py" "$N" 4 "$W/cases.txt" "$W/runner-in.txt"
gcc -O2 -Wall -Wextra -o "$W/runner" "$here/../runner.c"
"$W/runner" < "$W/runner-in.txt" > "$W/hw.txt" 2> "$W/runner.log"
tail -1 "$W/runner.log"
U1_CASES=$W/cases.txt timeout 3600 lake env lean "$here/ModelRaw.lean" > "$W/model.txt"
echo "# this model vs CPU"
python3 -I "$here/compare.py" "$W/cases.txt" "$W/model.txt" "$W/hw.txt"
if [ -n "${3:-}" ]; then
  (cd "$3" && U1_CASES=$W/cases.txt timeout 3600 lake env lean "$here/ModelRaw.lean") > "$W/model-old.txt"
  echo "# model of $3 ($(git -C "$3" rev-parse --short HEAD)) vs CPU"
  python3 -I "$here/compare.py" "$W/cases.txt" "$W/model-old.txt" "$W/hw.txt" "old "
fi
echo "# self-test: CPU with the instruction bytes replaced by NOPs vs this model"
python3 -I - "$W/runner-in.txt" "$W/runner-in-nop.txt" <<'PY'
import sys
with open(sys.argv[2], "w") as o:
    for l in open(sys.argv[1]):
        p = l.split()
        o.write(f"C {p[1]} {'90' * (len(p[2]) // 2)}\n" if p[0] == "C" else l)
PY
"$W/runner" < "$W/runner-in-nop.txt" > "$W/hw-nop.txt" 2>> "$W/runner.log"
python3 -I "$here/compare.py" "$W/cases.txt" "$W/model.txt" "$W/hw-nop.txt" "nop " | tail -1
