#!/usr/bin/env bash
# ExtMisc (stage E4) vectors (cases.tsv): model, Kraken and this machine's CPU through the ptrace runner
# (RunCases.lean, runner.c, hw.py), as repro/repro.sh does for the I-6 reproducers.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/extmisc/run.sh WORKDIR > test/hw/extmisc/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/extmisc/cmp.jsonl.gz.
# The stored run.out/cmp.jsonl.gz are the lean-sail v6 run (I-8 evidence); the run after the
# lean-sail main bump (round 2, S3) is test/hw/s3/rerun-extmisc.out and rerun-extmisc-cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/extmisc/cases.tsv HW_OUT=$W/extmisc.jsonl timeout 900 lake env lean $d/RunCases.lean 2>&1
python3 -I $d/hw.py mkinput extmisc "$W/extmisc.jsonl" 2>/dev/null | "$W/runner" > "$W/extmisc-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/extmisc-cmp.jsonl" extmisc "$W/extmisc.jsonl" "$W/extmisc-res.txt"
python3 -I - "$W/extmisc.jsonl" "$W/extmisc-cmp.jsonl" <<'PY'
import json, sys
V = {f"extmisc/{json.loads(l)['id']}": json.loads(l) for l in open(sys.argv[1])}
for l in open(sys.argv[2]):
    r = json.loads(l)
    v = V[r["id"]]
    print(f"{r['case']:10} {r['text']:30} bytes {v['code'][1]:26} hw: {r['hw']:36} model: {r['model']:5} "
          f"Kraken: {r['kraken']:5} class: {r['class']:11} model frameB false under: {r.get('model_frame_false', [])}")
PY
gzip -nc "$W/extmisc-cmp.jsonl" > "$W/cmp.jsonl.gz"
