#!/usr/bin/env python3
"""Gate G-parse self-test: which rows a planted mutation changed, and which of them the gate does
not flag.

  escapes.py BASE MUT enc|imm

BASE and MUT are run directories of the same seed and size, without and with `GPARSE_MUTATE`.
A row is changed when the mutation changed what the gate compares:
  enc: Enc's bytes for the parse of the line or of the canon (rows.tsv `encD`, `encC`), or the
       hint that matched (`mT`, `mC`);
  imm: Kraken's parse of the line (`tshow`) when Kraken accepts it; when it rejects it, the parse
       of the canon (`encC`, `mC` changed, or the canon holds a `$<digit>`: Enc may refuse both
       readings, and the CPU run then decides).
A changed row is flagged when MUT classifies it `DISAGREE`, `SEM-DIFF` or `UNMAPPED`. Prints the
counts and, per class, the changed rows that are not flagged, with up to 3 examples.
"""
import os
import re
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import classify as C  # noqa: E402


def changed(kind, b, r, canon):
    if kind == "enc":
        return any(b[k] != r[k] for k in ("encD", "encC", "mT", "mC"))
    if r["tst"] == "ok":
        return b["tshow"] != r["tshow"]
    return b["encC"] != r["encC"] or b["mC"] != r["mC"] or bool(re.search(r"\$\d", canon or ""))


def classes(out):
    m = {}
    for l in open(os.path.join(out, "classes.tsv")):
        f = l.rstrip("\n").split("\t")
        m[(int(f[0]), f[1])] = f[2]
    return m


def main():
    base, mut, kind = sys.argv[1:4]
    rb, rm = C.load_rows(base), C.load_rows(mut)
    cases = C.load_cases(mut)
    cm = classes(mut)
    n = flagged = 0
    esc, ex = Counter(), defaultdict(list)
    for i in sorted(rm):
        for a in C.ASMS:
            b, r = rb[i][a], rm[i][a]
            if not changed(kind, b, r, cases[i]["canon"]):
                continue
            n += 1
            cl = cm.get((i, a), "agree")
            if cl in ("DISAGREE", "UNMAPPED") or cl.startswith("SEM-DIFF"):
                flagged += 1
                continue
            esc[cl] += 1
            if len(ex[cl]) < 3:
                ex[cl].append(f"{i} {a} `{cases[i]['text']}` bytes {r['abytes']} Enc {r['encD']} Enc(canon) {r['encC']}")
    print(f"changed rows: {n}; flagged (DISAGREE, SEM-DIFF, UNMAPPED): {flagged}; not flagged: {n - flagged}")
    for k, v in esc.most_common():
        print(f"{v}\t{k}")
        for e in ex[k]:
            print(f"\t{e}")


if __name__ == "__main__":
    main()
