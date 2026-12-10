#!/usr/bin/env python3
"""Summary of the stage P5 comparison (run.sh): classes by operation, width and kind, the flag
presets with an agreeing vector per cell, cases without a vector, and every `-in` vector that does
not agree."""
import json
import sys
from collections import Counter, defaultdict

cases = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
by = defaultdict(Counter)
presets = defaultdict(set)
seen = set()
bad = []
for l in open(sys.argv[2]):
    r = json.loads(l)
    seen.add(r["case"])
    opw, kind, fl, tag = r["case"].split("-")
    by[f"{opw} {kind} {tag}"][r["class"]] += 1
    if r["class"] == "agree":
        presets[(opw, "reg" if kind in ("rr", "same") else "mem", tag)].add(fl)
    if tag == "in" and r["class"] != "agree":
        bad.append(f"  {r['case']:28} {r['text']:40} class: {r['class']}")
for k in sorted(by):
    print(f"{k:22} {dict(by[k])}")
tot = Counter()
for k, c in by.items():
    for a, n in c.items():
        tot[(k.split()[-1], a)] += n
print("classes by tag:", {f"{t} {a}": n for (t, a), n in sorted(tot.items())})
print("cells (op width, reg/mem) with an agreeing vector at all 16 CZSO presets:",
      sorted(f"{a} {b}" for (a, b, t), s in presets.items() if t == "in" and len(s) == 16))
missing = [c for c in cases if c not in seen]
print("cases without a vector:", len(missing), missing[:20])
print("-in vectors not agreeing:", len(bad))
print("\n".join(bad))
