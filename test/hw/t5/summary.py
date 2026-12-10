#!/usr/bin/env python3
"""Per-cell, per-mode summary of the stage T5 comparison (run.sh): classes by family and mode,
cells (family, operation and width, kind) with a vector at each mode, cases without a vector, and
every `-in` vector that does not agree."""
import json
import sys
from collections import Counter, defaultdict

cases = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
fam_mode = defaultdict(Counter)
cells = defaultdict(set)
seen = set()
bad = []
for l in open(sys.argv[2]):
    r = json.loads(l)
    seen.add(r["case"])
    p = r["case"].split("-")
    fam, mode, tag = p[0], p[-2], p[-1]
    fam_mode[f"{fam} {mode} {tag}"][r["class"]] += 1
    kind = p[2] if fam in ("alu", "sh", "shd") else ""
    if fam == "alu":
        kind = kind.rstrip("01")
    if r["class"] == "agree":
        cells[mode].add((fam, p[1], kind))
    if tag == "in" and r["class"] != "agree":
        bad.append(f"  {r['case']:36} {r['text']:40} class: {r['class']}")
for k in sorted(fam_mode):
    print(f"{k:22} {dict(fam_mode[k])}")
tot = Counter()
for k, c in fam_mode.items():
    for a, n in c.items():
        tot[(k.split()[-1], a)] += n
print("classes by tag:", {f"{t} {a}": n for (t, a), n in sorted(tot.items())})
print("cells with an agreeing vector, per mode:",
      {m: len(s) for m, s in sorted(cells.items())})
missing = [c for c in cases if c not in seen]
print("cases without a vector:", len(missing), missing[:20])
print("-in vectors not agreeing:", len(bad))
print("\n".join(bad))
