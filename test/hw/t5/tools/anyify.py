#!/usr/bin/env python3
"""Stage T5: copy named declarations of the S4/S4b read-modify-write files with the memory
operand `<some (.reg b), ix, e>` generalised to any `mA : AddrExpr` (S7's recipe, step 1).
Usage (from KrakenRefinement/): anyify.py FILE NAME... ; prints the renamed copies (`_all` ->
`_any`, other names get `Any` appended), to be pasted and finished by hand."""
import re
import sys

src = open(sys.argv[1]).read()
names = sys.argv[2:]
SUBS = [
    (r"\(b : Reg64\)\s*\(ix : Option AddrIndex\)\s*\(e : ConstExpr\)", "(mA : AddrExpr)"),
    (r"\(b : Reg64\)\s*\(ix : Option AddrIndex\)\s*\(e c : ConstExpr\)",
     "(mA : AddrExpr) (c : ConstExpr)"),
    (r"⟨some \(\.reg b\), ix, e⟩", "mA"),
    (r"kA k (\S+) b ix e", r"kAny k \1 mA"),
    (r"∃ b ix e r c,", "∃ mA r c,"), (r"∃ b ix e (\w+),", r"∃ mA \1,"),
    (r"∃ (\w+) b ix e,", r"∃ \1 mA,"), (r"∃ b ix e,", "∃ mA,"),
    (r"\[b \+ ix \+ e\]", "[mA]"),
]
for n in names:
    m = re.search(rf"^((?:/--(?:(?!-/)(?:.|\n))*-/\n)?(?:theorem|def) {re.escape(n)}\b(?:.|\n)*?)(?=\n\n|\nend )", src, re.M)
    if not m:
        sys.exit(f"not found: {n}")
    t = m.group(1)
    for a, b in SUBS:
        t = re.sub(a, b, t)
    new = n[:-4] + "_any" if n.endswith("_all") else n + "Any"
    t = re.sub(rf"\b{re.escape(n)}\b", new, t)
    print(t + "\n")
