#!/usr/bin/env python3
"""Round 4 stage S: compare the CR4/XCR0 variants of PinCheck.lean.

  python3 -I test/hw/r4-S/check.py pin.tsv [--mutate]

Expected, per class (the SDM's #UD conditions: Vol. 2A section 2.5, Tables 2-21, 2-22, 2-24
(exception Types 4, 5, 7) for VEX; section 2.8, classes E1/E4/E9NF, with Table 2-39 of
section 2.7.11.1 for EVEX; the model's behaviour is issue I-160):
* model-vex, model-vex-gpr, model-legacy: the model step succeeds under `pin`, and the model's outcome and the
  xstepM outcome are identical in all four variants (the model reads neither CR4.OSXSAVE nor
  XCR0 on these paths);
* manual-*: the model step fails in all four variants; xstepM succeeds under `pin`;
  manual-legacy: xstepM gives the same outcome in all variants (no OSXSAVE/XCR0 condition);
  manual-vex: xstepM is `none` under `r3` (OSXSAVE = 0) and `noy` (XCR0[2] = 0), and equals
  `pin` under `noz`; manual-evex: xstepM is `none` under `r3`, `noz` and `noy`.
model-vex-gpr (BMI1/BMI2, Type 13) has no OSXSAVE/XCR0 #UD in the SDM, so the model is right there;
model-vex (vector forms) is the counterexample of I-160. For the manual classes the cell of a form
is its name up to `/`; the cell count is printed.
`--mutate` flips the expectation for manual-vex under `r3` (every such case must then be
reported), the self-test of the checker. Exit status 1 on any deviation."""
import sys
from collections import Counter, defaultdict

rows = defaultdict(dict)
cls = {}
for line in open(sys.argv[1]):
    f = line.rstrip("\n").split("\t")
    if len(f) != 6:
        continue
    name, c, j, v, model, man = f
    rows[(name, j)][v] = (model, man)
    cls[name] = c
mutate = "--mutate" in sys.argv
bad = Counter()
total = Counter()
shown = 0
for (name, j), r in sorted(rows.items()):
    c = cls[name]
    total[c] += 1
    errs = []
    if set(r) != {"pin", "r3", "noz", "noy"}:
        errs.append("missing variants")
    else:
        pm, px = r["pin"]
        if c.startswith("model"):
            if pm == "none":
                errs.append("model fails under pin")
            for v in r:
                if r[v] != (pm, px):
                    errs.append(f"{v} differs from pin")
            if px != pm:
                errs.append("xstepM differs from xstep")
        else:
            for v in r:
                if r[v][0] != "none":
                    errs.append(f"model runs under {v}")
            if px == "none":
                errs.append("xstepM none under pin")
            want = {"manual-legacy": {"r3": px, "noz": px, "noy": px},
                    "manual-vex": {"r3": "none", "noz": px, "noy": "none"},
                    "manual-evex": {"r3": "none", "noz": "none", "noy": "none"}}[c]
            if mutate and c == "manual-vex":
                want = dict(want, r3=px)
            for v, w in want.items():
                if r[v][1] != w:
                    errs.append(f"xstepM under {v}: {r[v][1]} (expected {w})")
    if errs:
        bad[c] += 1
        if shown < 20:
            shown += 1
            print(f"DEVIATION {name} case {j}: {'; '.join(errs)}")
per = Counter(name for (name, j) in rows)
for c in sorted(total):
    names = sorted(n for n in per if cls[n] == c)
    cells = f"\t{len({n.split('/')[0] for n in names})} cells" if c.startswith("manual") else ""
    print(f"{c}\t{len(names)} forms{cells}\t{total[c]} cases\t{bad[c]} deviations")
mcells = {n.split('/')[0] for n in per if cls[n].startswith("manual")}
print(f"manual cells\t{len(mcells)}")
print(f"TOTAL\t{len(per)} forms\t{sum(total.values())} cases\t{sum(bad.values())} deviations")
sys.exit(1 if sum(bad.values()) else 0)
