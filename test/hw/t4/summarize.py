#!/usr/bin/env python3
"""Per-family classes of the T4 run (`hw.py compare` rows, gzipped or not).

A row is `agree` or one of hw.py's classes, with one refinement taken from s6/summarize.py: a
`shld`/`shrd` W16 row whose masked count is above 16 and whose Kraken tree has a word-valued
`undefined` (`kraken_word_undef`) is `kraken-undefined` if hw.py called it `agree` or `KRAKEN WRONG`,
the model agrees with the CPU (`model_diff` empty) and Kraken differs from the CPU only in the
destination (`dest_only`); otherwise hw.py's class stands. There Kraken's
result is `undefined`, every value is one of its leaves, and hw.py compares against a finite
sample of them. For those rows the script also reports whether the model's result is undefined
too (the destination among the model's undefined registers, or undefined memory bytes), and
whether the four model choice sources disagree on the CPU's flags only where the model leaves
them undefined (hw.py's `model_diff` is empty).
Rows named `-probe` (address size 32, expected faults) are listed one by one.
"""
import gzip
import json
import re
import sys
from collections import Counter, defaultdict

R16 = {"ax": "rax", "cx": "rcx", "dx": "rdx", "bx": "rbx", "sp": "rsp", "bp": "rbp", "si": "rsi",
       "di": "rdi"}


def dest_only(fam, r):
    """Kraken's difference is confined to the destination: the 64-bit register holding the AT&T
    destination (register forms), or one 2-byte memory word (memory forms)."""
    kd = r.get("kraken_diff") or []
    if fam.endswith("m"):
        return len(kd) <= 1 and all(e.startswith("mem(2)@") for e in kd)
    d = r["text"].split()[-1].lstrip("%")
    d = R16.get(d, d[:-1] if d.endswith("w") else d)
    return all(e == d for e in kd)


path = sys.argv[1]
op = gzip.open if path.endswith(".gz") else open
by = defaultdict(Counter)
bad, probes = [], []
und_total = und_model = und_mdiff = 0
for l in op(path, "rt"):
    r = json.loads(l)
    name = r["case"]
    fam = name.split("-")[0]
    cls = r["class"]
    if fam in ("shld16r", "shrd16r", "shld16m", "shrd16m"):
        m = re.search(r"-c(m?)(\d+)(-|$)", name)
        cnt = (-int(m.group(2)) if m.group(1) else int(m.group(2))) if m else None
        if cnt is not None and (cnt & 31) > 16:
            und_total += 1
            u = r.get("undef_regs_mem") or [[], 0]
            if ("rax" in u[0] or "rcx" in u[0] or "r9" in u[0]) or u[1] > 0:
                und_model += 1
            if not r.get("model_diff"):
                und_mdiff += 1
            if (r.get("kraken_word_undef") and cls in ("agree", "KRAKEN WRONG")
                    and not r.get("model_diff") and dest_only(fam, r)):
                cls = "kraken-undefined"
    key = fam + (" probe" if name.endswith("-probe") else "")
    by[key][cls] += 1
    if name.endswith("-probe"):
        probes.append(f"  {name:34} {r['text']:34} {cls}: hw {r['hw']}, model {r['model']} "
                      f"{r.get('model_diff')}, kraken {r.get('kraken')} {r.get('kraken_diff')}")
    elif cls not in ("agree", "kraken-undefined"):
        bad.append(f"  {name:34} {r['text']:34} {cls}: model {r.get('model_diff')} "
                   f"kraken {r.get('kraken_diff')}")
tot = Counter()
for k in sorted(by):
    print(f"{k:16} {sum(by[k].values()):5}  {dict(by[k])}")
    tot.update(by[k])
print("total", sum(tot.values()), dict(tot))
print(f"shld/shrd W16 rows at a masked count above 16: {und_total}; the model's result undefined "
      f"(differs between choice sources) in {und_model}; model = CPU off the undefined bits in "
      f"{und_mdiff}")
print("-in rows neither agree nor kraken-undefined:", len(bad))
print("\n".join(bad))
print("probe rows:", len(probes))
print("\n".join(probes))
