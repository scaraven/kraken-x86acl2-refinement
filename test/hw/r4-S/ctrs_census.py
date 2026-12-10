#!/usr/bin/env python3
"""Round 4 stage S: every read of the control registers in the vendored model.

  python3 -I test/hw/r4-S/ctrs_census.py vendor/x86isa/Out > test/hw/r4-S/ctrs_census.out

For each `readReg ctrs` it prints the file, the enclosing `def`, the entry read (`[0]` = CR0,
`[3]` = CR3, `[4]` = CR4, `[16]` = XCR0, `[var]` for a computed index) and the named CR bits the
same definition extracts (`_get_cr0bits_*`, `_get_cr4bits_*`), then totals per entry and per bit.
The question it answers: which functions consult CR4.OSXSAVE (bit 18) or XCR0 (entry 16)."""
import os
import re
import sys
from collections import Counter, defaultdict

root = sys.argv[1]
reads = Counter()
bits = Counter()
per_def = defaultdict(lambda: [Counter(), Counter()])
for fn in sorted(os.listdir(root)):
    if not fn.endswith(".lean"):
        continue
    text = open(os.path.join(root, fn)).read()
    # split into top-level definitions
    parts = re.split(r"\n(?=(?:partial )?def |theorem |abbrev )", text)
    for p in parts:
        m = re.match(r"(?:partial )?(?:def|abbrev|theorem) (\S+)", p)
        name = m.group(1) if m else "(header)"
        flat = re.sub(r"\s+", " ", p)
        for r in re.finditer(r"readReg ctrs\)(?: \)?)? ?(\d+)?", flat):
            idx = r.group(1)
            # a read applied to a literal index: GetElem?.getElem! (← readReg ctrs) N
            key = f"[{idx}]" if idx else "[var]"
            reads[key] += 1
            per_def[(fn, name)][0][key] += 1
        for b in re.findall(r"_get_(cr[04])bits_(\w+)", flat):
            if fn == "Structures.lean":
                continue
            bits[f"{b[0]}.{b[1]}"] += 1
            per_def[(fn, name)][1][f"{b[0]}.{b[1]}"] += 1
for (fn, name), (r, b) in sorted(per_def.items()):
    if not r:
        continue
    rs = " ".join(f"{k}x{v}" for k, v in sorted(r.items()))
    bs = " ".join(f"{k}x{v}" for k, v in sorted(b.items()))
    print(f"{fn}\t{name}\treads {rs}\tbits {bs or '-'}")
print("# totals: reads per entry:", dict(sorted(reads.items())))
print("# totals: named CR bits extracted (outside Structures.lean):", dict(sorted(bits.items())))
print("# entry [16] (XCR0) read with a literal index:", reads.get("[16]", 0))
print("# definitions extracting cr4.osxsave:",
      sorted(n for (f, n), (r, b) in per_def.items() if b.get("cr4.osxsave")))
