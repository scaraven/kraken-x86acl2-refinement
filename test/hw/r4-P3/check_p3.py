#!/usr/bin/env python3
"""Round 4 stage P3 hardware check: the CPU (p3_hw.c) against Kraken and the manual semantics
(EmitP3.lean) on the memory forms.

  python3 -I test/hw/r4-P3/check_p3.py cases.tsv results.txt [--noop]

Per form and class (`in`: an access inside the region, aligned where the SDM requires it;
`mis`: a misaligned access of a form the SDM requires aligned; `end`: an access straddling the
region's end into the unmapped page) it counts the outcome triple CPU / Kraken / manual, each
`ok` (completes; for the CPU and Kraken with equal register-and-region hashes, for the manual
semantics with exactly Kraken's registers, region, rip and rflags) or `fault`, and whether the
model alone fails. Expected, and the only triples accepted:
  in              ok/ok/ok, CPU flags kept, model fails;
  mis             fault/fault/fault, except SHA256* where this CPU completes: ok/fault/fault
                  (issue I-130; Kraken and the SDM fault);
  end, a load     fault/fault/fault;
  end, a store    fault/fault/manual-completes (the model's app view has no page faults: the
                  bytes outside the region are written; DESIGN process-environment idealisation).
Any other triple is printed and the script exits 1. With --noop (results of P3_NOOP=1 p3_hw)
it counts the `in` cases whose CPU hash equals Kraken's (the self-test: only cases whose effect
is a no-op on their inputs may match)."""
import sys
from collections import Counter, OrderedDict


def expected(form, cls):
    if cls == "in":
        return ("ok", "ok", "ok")
    if cls == "mis":
        return ("ok", "fault", "fault") if form.startswith("sha") else ("fault", "fault", "fault")
    if form.endswith("-store"):
        return ("fault", "fault", "MANUAL-RUNS")
    return ("fault", "fault", "fault")


def main():
    cases = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
    res = {}
    for l in open(sys.argv[2]):
        f = l.rstrip("\n").split("\t")
        res[f[0]] = f
    noop = "--noop" in sys.argv
    stats = OrderedDict()
    bad = shown = 0
    for c in cases:
        name = c[0]
        form = name.rsplit("-", 1)[0]
        if len(c) != 8:
            bad += 1
            print("BAD-LINE", "\t".join(c))
            continue
        cls = c[3]
        st = stats.setdefault((form, cls), Counter())
        st["cases"] += 1
        r = res.get(name)
        if r is None:
            bad += 1
            print("NO-RESULT", name)
            continue
        if noop:
            st["same"] += r[1] == c[4]
            continue
        cpu = "fault" if r[1] == "fault" else ("ok" if r[1] == c[4] else
                                                ("ok" if c[4] == "fault" else "DIFF"))
        kr = "fault" if c[4] == "fault" else "ok"
        man = c[5]
        trip = (cpu, kr, man)
        st["/".join(trip)] += 1
        st["model-fails"] += c[6] == "model-fails"
        flags_ok = cpu != "ok" or kr != "ok" or (len(r) > 2 and r[2] == "flags-kept")
        if trip != expected(form, cls) or c[6] != "model-fails" or not flags_ok:
            bad += 1
            if shown < 40:
                shown += 1
                print(f"DISAGREE {name} {cls} bytes={c[2]} kraken={c[4]} cpu={r[1]} "
                      f"{r[2] if len(r) > 2 else '-'} manual={man} model={c[6]}")
    print("form\tclass\tcases\toutcomes CPU/Kraken/manual\tmodel-fails" if not noop else
          "form\tclass\tcases\tCPU-without-the-bytes = Kraken")
    tot = Counter()
    for (form, cls), st in stats.items():
        if noop:
            print(f"{form}\t{cls}\t{st['cases']}\t{st['same']}")
        else:
            outs = ", ".join(f"{k} {v}" for k, v in sorted(st.items())
                             if k not in ("cases", "model-fails"))
            print(f"{form}\t{cls}\t{st['cases']}\t{outs}\t{st['model-fails']}")
        tot.update(st)
    if noop:
        print(f"TOTAL\t\t{tot['cases']}\t{tot['same']}")
    else:
        outs = ", ".join(f"{k} {v}" for k, v in sorted(tot.items())
                         if k not in ("cases", "model-fails"))
        print(f"TOTAL\t\t{tot['cases']}\t{outs}\t{tot['model-fails']}")
        print(f"unexpected: {bad}")
        sys.exit(1 if bad else 0)


main()
