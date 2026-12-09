#!/usr/bin/env python3
"""Per-cell summary of a stage S4 comparison (run.sh): counts by family/cell/tag and class, the
cells without a vector, and every `-in` vector that does not agree."""
import json
import sys
from collections import Counter, defaultdict

cases = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
by = defaultdict(Counter)
seen = set()
bad = []
for l in open(sys.argv[2]):
    r = json.loads(l)
    seen.add(r["case"])
    p = r["case"].split("-")
    key = "-".join(p[:3] if p[0] in ("alu", "sh", "shd") else p[:2]) + " " + p[-1]
    by[key][r["class"]] += 1
    if p[-1] == "in" and r["class"] != "agree":
        bad.append(f"  {r['case']:32} {r['text']:34} class: {r['class']}")
for k in sorted(by):
    print(f"{k:24} {dict(by[k])}")
tot = Counter()
for k, c in by.items():
    tot[k.split()[-1] + " " + k.split("-")[0]] += sum(c.values())
print("vectors per family/tag:", dict(sorted(tot.items())))
cls = Counter()
for k, c in by.items():
    for a, n in c.items():
        cls[(k.split()[-1], a)] += n
print("classes by tag:", {f"{t} {a}": n for (t, a), n in sorted(cls.items())})
missing = [c for c in cases if c not in seen]
print("cases without a vector:", len(missing), missing[:20])
print("-in vectors not agreeing:", len(bad))
print("\n".join(bad))
