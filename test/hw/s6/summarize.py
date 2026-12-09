#!/usr/bin/env python3
"""Per-cell classes of the S6 sweep (`hw.py compare` rows, gzipped or not).

A row is `agree`, or one of hw.py's classes. One refinement: a row of `shld`/`shrd` W16 whose
Kraken tree has a word-valued `undefined` (`kraken_word_undef`) and whose masked count is above 16
is listed as `kraken-undefined`, whether hw.py called it `KRAKEN WRONG` or `agree`. There Kraken's
result is `undefined` (Sem: `if count > w.bits then undefined setv`), so every value is one of its
leaves, but hw.py compares against a finite sample of leaves only: such a row is not a
disagreement, and an `agree` there only means that a sampled leaf matched the CPU, not defined
agreement. The number of those rows that hw.py had called `KRAKEN WRONG` is printed at the end.
"""
import gzip
import json
import re
import sys
from collections import Counter, defaultdict

path = sys.argv[1]
op = gzip.open if path.endswith(".gz") else open
by = defaultdict(Counter)
bad = []
wrong = 0
for l in op(path, "rt"):
    r = json.loads(l)
    cell = r["case"].split("-")[0]
    cls = r["class"]
    if cls in ("KRAKEN WRONG", "agree") and cell.startswith(("shld16", "shrd16")) and r.get("kraken_word_undef"):
        m = re.search(r"-c(\d+)$", r["case"])
        cnt = int(m.group(1)) if m else None
        if cnt is None:
            # the -rex/-same/-cnt rows: the count is in the text or rcx; recompute from the text
            m2 = re.search(r"\$(\d+)", r["text"])
            cnt = int(m2.group(1)) if m2 else None
        if cnt is not None and (cnt & 31) > 16:
            wrong += cls == "KRAKEN WRONG"
            cls = "kraken-undefined"
    by[cell][cls] += 1
    if cls not in ("agree", "kraken-undefined"):
        bad.append(f"  {r['case']:32} {r['text']:30} {cls}: model {r.get('model_diff')} kraken {r.get('kraken_diff')}")
tot = Counter()
for k in sorted(by):
    print(f"{k:12} {sum(by[k].values()):5}  {dict(by[k])}")
    tot.update(by[k])
print("total", sum(tot.values()), dict(tot))
print("kraken-undefined rows that hw.py classed KRAKEN WRONG (the rest matched a sampled leaf):", wrong)
print("rows neither agree nor kraken-undefined:", len(bad))
print("\n".join(bad))
