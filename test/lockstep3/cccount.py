#!/usr/bin/env python3
"""Steps per condition code of the flag readers (jcc, cmovcc, setcc), with taken / not taken.

  cccount.py DIR      (forms.*.jsonl rows: random, directed and ext rows together)

A reader program holds only instances of its form (`jcc` skips one `nop` per instance), so the
flags are the same at every instance: the run's single flag class (the model's CF/ZF/SF/OF). The
condition of each instance is read from the stored source text; taken / not taken is evaluated
from the class. `p`/`np` read PF, which the class does not record, so they are counted as
`pf?`. Only runs that reached the program's end and have a single class are counted; the others
are reported.
"""
import json, sys, glob, re
from collections import defaultdict

SYN = {"z": "e", "nz": "ne", "c": "b", "nae": "b", "nb": "ae", "nc": "ae", "na": "be", "nbe": "a",
       "nge": "l", "nl": "ge", "ng": "le", "nle": "g", "pe": "p", "po": "np"}


def taken(cc, C, Z, S, O):
    return {"o": O, "no": not O, "b": C, "ae": not C, "e": Z, "ne": not Z, "be": C or Z,
            "a": not C and not Z, "s": S, "ns": not S, "l": S != O, "ge": S == O,
            "le": Z or S != O, "g": not Z and S == O}.get(cc)


PAT = {"jcc": re.compile(r"^\s*j([a-z]+)\s"), "cmovcc": re.compile(r"^\s*cmov([a-z]+?)q?\s"),
       "setcc": re.compile(r"^\s*set([a-z]+)\s")}


def main():
    agg = defaultdict(lambda: [0, set(), 0, 0, 0])  # steps, states, taken, not taken, pf?
    skipped = defaultdict(int)
    for f in sorted(glob.glob(sys.argv[1] + "/forms.*.jsonl")):
        for l in open(f):
            r = json.loads(l)
            mn = r["form"].split()[0]
            st = r.get("result", {}).get("stats")
            if mn not in PAT or not st:
                continue
            cls = st["forms"].get(r["form"], {}).get("classes", {})
            if r["result"]["stop"] != "stop pc reached" or len(cls) != 1:
                skipped[r["form"]] += 1
                continue
            c = next(iter(cls))
            C, Z, S, O = (c[i] == "1" for i in (1, 3, 5, 7))
            ccs = [m.group(1) for m in map(PAT[mn].match, r["src"].split("\n")) if m]
            if sum(cls.values()) != len(ccs):
                skipped[r["form"]] += 1
                continue
            for cc in ccs:
                cc = SYN.get(cc, cc)
                a = agg[(r["form"], cc)]
                a[0] += 1
                a[1].add(r["seed"])
                t = taken(cc, C, Z, S, O)
                a[2 if t is True else 3 if t is False else 4] += 1
    print("| form | cc | steps | start states | taken | not taken | depends on PF |\n|---|---|---|---|---|---|---|")
    for (form, cc), a in sorted(agg.items()):
        print(f"| `{form}` | {cc} | {a[0]} | {len(a[1])} | {a[2]} | {a[3]} | {a[4]} |")
    if skipped:
        print("\nRuns not counted (stopped early or more than one class): "
              + ", ".join(f"`{k}` {v}" for k, v in sorted(skipped.items())))


if __name__ == "__main__":
    main()
