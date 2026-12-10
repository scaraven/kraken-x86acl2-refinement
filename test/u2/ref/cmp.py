#!/usr/bin/env python3
"""Stage U2 comparison (b): evaluate the independent SDM reference (ref.py) on every case
RefCmp.lean printed and compare with the Lean manual semantics.

  python3 -I test/u2/ref/cmp.py PATH/TO/sdm-ref/ref.py cases.tsv

Prints per-operation counts and every disagreement; exit status 1 on any disagreement, any
case whose other registers were not kept (side != ok) or any ERROR line."""
import importlib.util
import sys
from collections import Counter


def main():
    spec = importlib.util.spec_from_file_location("ref", sys.argv[1])
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    total, bad = Counter(), Counter()
    shown = 0
    for line in open(sys.argv[2]):
        f = line.rstrip("\n").split("\t")
        if len(f) != 5:
            continue
        name, fn, args, got, side = f
        op = name.rsplit("-", 1)[0]
        total[op] += 1
        if fn == "ERROR":
            bad[op] += 1
            print("ERROR", name, args)
            continue
        func, _, width = ref.INSTRS[fn]
        want = func(*[int(a, 16) for a in args.split(",")])
        if want != int(got, 16) or side != "ok":
            bad[op] += 1
            if shown < 40:
                shown += 1
                print(f"MISMATCH {name} {fn} args={args} lean={got} ref={ref.fmt(want, width)} side={side}")
    for op in sorted(total):
        print(f"{op}\t{total[op]}\t{bad[op]} disagreements")
    print(f"TOTAL\t{sum(total.values())}\t{sum(bad.values())} disagreements")
    sys.exit(1 if sum(bad.values()) else 0)


main()
