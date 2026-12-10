#!/usr/bin/env python3
"""Per-family summary of the stage T1 comparison (run.sh): counts by family and class, the cases
without a vector, every vector that does not agree, and the opcode bytes run per family (the
encodings the hints select: 86/87 both orders, 90+r)."""
import json
import sys
from collections import Counter, defaultdict

cases = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
code = {}
for l in open(sys.argv[3]):
    v = json.loads(l)
    code[v["case"]] = v["code"][1]
by = defaultdict(Counter)
seen = set()
bad = []
ops = defaultdict(Counter)
for l in open(sys.argv[2]):
    r = json.loads(l)
    seen.add(r["case"])
    fam = r["case"].split("_")[0]
    by[fam][r["class"]] += 1
    h = code.get(r["case"], "")
    bs = [h[i:i + 2] for i in range(0, len(h), 2)]
    # opcode: the first byte after the 66, 67 and REX prefixes
    op = next((b for b in bs if b not in ("66", "67") and b[0] != "4"), "?")
    ops[fam]["90+r" if op[0] == "9" else op] += 1
    if r["class"] != "agree":
        bad.append(f"  {r['case']:32} {r['text']:40} class: {r['class']}")
for k in sorted(by):
    print(f"{k:8} {dict(by[k])}  opcodes: {dict(ops[k])}")
print("total:", sum(sum(c.values()) for c in by.values()),
      dict(sum((c for c in by.values()), Counter())))
missing = [c for c in cases if c not in seen]
print(f"cases without a vector: {len(missing)}", missing[:20])
print(f"not agree: {len(bad)}")
print("\n".join(bad))
