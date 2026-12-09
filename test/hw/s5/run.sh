#!/usr/bin/env bash
# S5 (stage S5 of round 2) vectors (cases.tsv): model, Kraken and this machine's CPU through the ptrace runner
# (RunCases.lean, runner.c, hw.py), as repro/repro.sh does for the I-6 reproducers.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s5/run.sh WORKDIR > test/hw/s5/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/s5/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/s5/cases.tsv HW_OUT=$W/s5.jsonl timeout 900 lake env lean $d/RunCases.lean 2>&1
python3 -I $d/hw.py mkinput s5 "$W/s5.jsonl" 2>/dev/null | "$W/runner" > "$W/s5-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s5-cmp.jsonl" s5 "$W/s5.jsonl" "$W/s5-res.txt"
python3 -I - "$W/s5.jsonl" "$W/s5-cmp.jsonl" <<'PY'
import json, sys
V = {f"s5/{json.loads(l)['id']}": json.loads(l) for l in open(sys.argv[1])}
for l in open(sys.argv[2]):
    r = json.loads(l)
    v = V[r["id"]]
    print(f"{r['case']:10} {r['text']:30} bytes {v['code'][1]:26} hw: {r['hw']:36} model: {r['model']:5} "
          f"Kraken: {r['kraken']:5} class: {r['class']:11} model frameB false under: {r.get('model_frame_false', [])}")
PY
gzip -nc "$W/s5-cmp.jsonl" > "$W/cmp.jsonl.gz"
