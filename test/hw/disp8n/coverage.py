#!/usr/bin/env python3
"""Coverage of the disp8*N hardware cases (EmitD8N.lean): decodes each case's EVEX bytes (column 3)
and counts, per form and vector length, the cases with ModRM.mod = 00, 01 and 10, and among
mod = 01 those whose displacement byte is nonzero, negative, -128 and 127, and those in class `in`
whose CPU/Kraken/manual triple can be checked. The gate counts the four byte kinds again within
class `in` (columns `in-*`) and fails if any form and vector length lacks one there. N is the
vector length in bytes (16 << EVEX.L'L).

  python3 -I test/hw/disp8n/coverage.py cases.tsv"""
import sys
from collections import Counter, OrderedDict

rows = OrderedDict()
for l in open(sys.argv[1]):
    f = l.rstrip("\n").split("\t")
    if len(f) < 4:
        continue
    name, bs, cls = f[0], bytes.fromhex(f[2]), f[3]
    form = name.rsplit("-", 1)[0]
    assert bs[0] == 0x62, name
    N = 16 << ((bs[3] >> 5) & 3)
    m = bs[5]
    mod, rm = m >> 6, m & 7
    c = rows.setdefault((form, N), Counter())
    c["cases"] += 1
    c[f"mod{mod}"] += 1
    if mod == 1:
        d = bs[6 + (rm == 4)]
        d = d - 256 if d >= 128 else d
        c["mod1-in"] += cls == "in"
        c["mod1-nonzero"] += d != 0
        c["mod1-neg"] += d < 0
        c["mod1--128"] += d == -128
        c["mod1-127"] += d == 127
        c["mod1-sib"] += rm == 4
        if cls == "in":
            c["in-nonzero"] += d != 0
            c["in-neg"] += d < 0
            c["in--128"] += d == -128
            c["in-127"] += d == 127
cols = ["cases", "mod0", "mod1", "mod2", "mod1-in", "mod1-nonzero", "mod1-neg", "mod1--128",
        "mod1-127", "mod1-sib", "in-nonzero", "in-neg", "in--128", "in-127"]
print("# coverage: form N " + " ".join(cols))
tot = Counter()
for (form, N), c in rows.items():
    print(f"{form:22} {N:3} " + " ".join(f"{c[k]:6}" for k in cols))
    tot += c
print(f"{'TOTAL':22} {'':3} " + " ".join(f"{tot[k]:6}" for k in cols))
short = [(f, N) for (f, N), c in rows.items()
         if min(c[k] for k in ["mod1-in", "in-nonzero", "in-neg", "in--128", "in-127"]) == 0]
print(f"forms missing a mod=01 kind in class `in`: {short}")
sys.exit(1 if short else 0)
