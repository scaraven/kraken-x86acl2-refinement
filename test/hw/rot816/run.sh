#!/usr/bin/env bash
# E7 S_rot816 vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as movmi32/run.sh does.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/rot816/run.sh WORKDIR > test/hw/rot816/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/rot816/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/rot816/cases.tsv HW_OUT=$W/rot816.jsonl timeout 1800 lake env lean $d/RunCases.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput rot816 "$W/rot816.jsonl" 2>/dev/null | "$W/runner" > "$W/rot816-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/rot816-cmp.jsonl" rot816 "$W/rot816.jsonl" "$W/rot816-res.txt"
python3 -I - "$W/rot816-cmp.jsonl" <<'PY'
import json, sys
from collections import Counter, defaultdict
# Key: form and whether the masked count is admitted by S_rot816 (`-in`) or above the width (`-out`:
# outside E7's S_rot816, in stage P4's S_rot816X since the I-6 fix, so all of them should agree).
by = defaultdict(Counter)
bad_in, agree_out = [], []
for l in open(sys.argv[1]):
    r = json.loads(l)
    parts = r["case"].split("-")
    by[(parts[0], parts[-1])][r["class"]] += 1
    if parts[-1] == "in" and r["class"] != "agree":
        bad_in.append(f"  {r['case']:24} {r['text']:22} class: {r['class']}")
    if parts[-1] == "out" and r["class"] == "agree":
        agree_out.append(f"  {r['case']:24} {r['text']:22}")
for k in sorted(by):
    print(f"{k[0]:6} {k[1]:4} {dict(by[k])}")
print("admitted (-in) vectors not agreeing:", len(bad_in))
print("\n".join(bad_in))
print("above-width (-out, in S_rot816X since the I-6 fix) vectors agreeing:", len(agree_out))
print("\n".join(agree_out))
PY
gzip -nc "$W/rot816-cmp.jsonl" > "$W/cmp.jsonl.gz"
