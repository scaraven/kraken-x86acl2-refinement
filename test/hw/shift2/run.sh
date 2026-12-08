#!/usr/bin/env bash
# E3 S_shift2 vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as movmi32/run.sh does.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/shift2/run.sh WORKDIR > test/hw/shift2/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/shift2/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/shift2/cases.tsv HW_OUT=$W/shift2.jsonl timeout 1800 lake env lean $d/RunCases.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput shift2 "$W/shift2.jsonl" 2>/dev/null | "$W/runner" > "$W/shift2-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/shift2-cmp.jsonl" shift2 "$W/shift2.jsonl" "$W/shift2-res.txt"
python3 -I - "$W/shift2-cmp.jsonl" <<'PY'
import json, sys
from collections import Counter, defaultdict
by = defaultdict(Counter)
bad = []
for l in open(sys.argv[1]):
    r = json.loads(l)
    by[r["case"].split("-")[0]][r["class"]] += 1
    if r["class"] != "agree":
        bad.append(f"  {r['case']:22} {r['text']:28} class: {r['class']}")
for k in sorted(by):
    print(f"{k:10} {dict(by[k])}")
print("non-agree vectors:", len(bad))
print("\n".join(bad))
PY
gzip -nc "$W/shift2-cmp.jsonl" > "$W/cmp.jsonl.gz"
