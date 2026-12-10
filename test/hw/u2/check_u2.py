#!/usr/bin/env python3
"""Stage U2 hardware check: compare the CPU (u2_hw.c) with Kraken and with the manual semantics.

  python3 -I test/hw/u2/check_u2.py cases.tsv results.txt

Per form: cases; CPU = Kraken (destination register and the hash of all 32 zmm and 16 general
registers); manual = Kraken (EmitU2.lean's `manual` column: xstepM reached Kraken's registers,
rip and rflags); CPU flags kept (u2_hw.c's last column: the six status flags, preset, unchanged
on the CPU); model fails (`xstep` gives none). Prints every disagreement (up to 40) and exits
1 on any. With --noop (results of `U2_NOOP=1 u2_hw`), prints how many cases differ from the start
state instead (the self-test: every case whose Kraken result changes a register must differ)."""
import sys
from collections import Counter, OrderedDict


def main():
    cases = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
    res = {}
    for l in open(sys.argv[2]):
        f = l.rstrip("\n").split("\t")
        res[f[0]] = f
    noop = "--noop" in sys.argv
    stats = OrderedDict()
    bad = 0
    shown = 0
    for c in cases:
        name = c[0]
        form = name.rsplit("-", 1)[0]
        st = stats.setdefault(form, Counter())
        st["cases"] += 1
        if len(c) != 9:
            bad += 1
            print("BAD-LINE", "\t".join(c))
            continue
        r = res.get(name)
        if r is None:
            bad += 1
            print("NO-RESULT", name)
            continue
        cpu_ok = r[1] == c[5] and r[2] == c[6]
        if noop:
            st["differ"] += not cpu_ok
            continue
        st["cpu=kraken"] += cpu_ok
        flags_ok = len(r) > 3 and r[3] == "flags-kept"
        st["cpu-flags-kept"] += flags_ok
        st["manual=kraken"] += c[7] == "ok"
        st["model-fails"] += c[8] == "model-fails"
        if not cpu_ok or not flags_ok or c[7] != "ok" or c[8] != "model-fails":
            bad += 1
            if shown < 40:
                shown += 1
                print(f"DISAGREE {name} bytes={c[2]} dst={c[3]}{c[4]} kraken={c[5]} {c[6]} "
                      f"cpu={r[1]} {r[2]} {r[3] if len(r) > 3 else '-'} manual={c[7]} model={c[8]}")
    cols = ["cases", "differ"] if noop else ["cases", "cpu=kraken", "cpu-flags-kept", "manual=kraken",
                                             "model-fails"]
    print("form\t" + "\t".join(cols))
    tot = Counter()
    for form, st in stats.items():
        print(form + "\t" + "\t".join(str(st[k]) for k in cols))
        tot.update(st)
    print("TOTAL\t" + "\t".join(str(tot[k]) for k in cols))
    if not noop:
        sys.exit(1 if bad else 0)


main()
