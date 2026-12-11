#!/usr/bin/env bash
# Stage P4 (round 4) rotates on memory at the other addressing modes (cases.tsv, from gen.py):
# model, Kraken and this machine's CPU through the ptrace runner (RunCases.lean, runner.c, hw.py),
# as t5/run.sh does. From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/r4-P4/rotmodes/run.sh WORKDIR > test/hw/r4-P4/rotmodes/run.out
# It also writes WORKDIR/cmp.jsonl.gz (stored as test/hw/r4-P4/rotmodes/cmp.jsonl.gz) and the
# mutation self-test WORKDIR/mutate.out.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/r4-P4/rotmodes/cases.tsv HW_OUT=$W/rm.jsonl timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput r4p4rm "$W/rm.jsonl" 2>/dev/null | "$W/runner" > "$W/rm-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/rm-cmp.jsonl" r4p4rm "$W/rm.jsonl" "$W/rm-res.txt"
python3 -I - "$d/r4-P4/rotmodes/cases.tsv" "$W/rm-cmp.jsonl" <<'PY'
import json, sys
from collections import Counter, defaultdict
# Key: (op+width, count kind, mode) and tag: `-in` = masked count 3, `-out` = above the width (I-6).
cases = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
by, tot, seen, bad, modes = defaultdict(Counter), Counter(), set(), [], defaultdict(set)
for l in open(sys.argv[2]):
    r = json.loads(l)
    seen.add(r["case"])
    p = r["case"].split("-")
    by[(f"{p[0]}-{p[1]}", p[-1])][r["class"]] += 1
    tot[(p[-1], r["class"])] += 1
    if r["class"] == "agree" and p[-1] == "out":
        modes[p[-2]].add((p[0], p[1]))
    if r["class"] != "agree":
        bad.append(f"  {r['case']:28} {r['text']:36} class: {r['class']}")
for k in sorted(by):
    print(f"{k[0]:12} {k[1]:4} {dict(by[k])}")
print("classes by tag:", {f"{t} {c}": n for (t, c), n in sorted(tot.items())})
print("cells (op+width, count kind) with an agreeing -out vector, per mode:",
      {m: len(s) for m, s in sorted(modes.items())})
missing = [c for c in cases if c not in seen]
print("cases without a vector:", len(missing), missing[:10])
print("vectors not agreeing:", len(bad))
print("\n".join(bad[:60]) + ("\n  ..." if len(bad) > 60 else ""))
PY
gzip -nc "$W/rm-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag} on this run (self-test: every mutated vector is caught)"
  for m in store flag; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" r4p4rm "$W/rm.jsonl" "$W/rm-res.txt"
  done; } > "$W/mutate.out"
