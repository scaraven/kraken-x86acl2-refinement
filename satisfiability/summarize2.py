#!/usr/bin/env python3
"""Aggregate round-2 run outputs into a compact JSON + table.

Usage: summarize2.py <work dir> <out dir> [--name summary2.json]
"""
import glob, json, os, sys
from collections import Counter


def main(work, outdir, name="summary2.json"):
    progs, tot = {}, Counter()
    for f in sorted(glob.glob(os.path.join(work, "*.summary.json"))):
        j = json.load(open(f))
        runs = j["runs"]
        rs = [r["result"] for r in runs]
        stops = Counter(r["stop"] for r in rs)
        e = {
            "expect": j["expect"], "runs": len(runs),
            "choices": dict(Counter(r["choice"] for r in runs)),
            "random_states": sum(r["random_state"] for r in runs),
            "R0_all": all(r["R0"] for r in rs),
            "neg_total": sum(r["neg_total"] for r in rs), "neg_failed": sum(len(r["neg_failed"]) for r in rs),
            "kraken_steps": sum(r["kraken_steps"] for r in rs), "x86_steps": sum(r["x86_steps"] for r in rs),
            "base_steps": [rs[0]["kraken_steps"], rs[0]["x86_steps"]],
            "violating_runs": sum(bool(r["violations"]) for r in rs),
            "kraken_errors": sum(r["kraken_error"] is not None for r in rs),
            "x86_errors": sum(r["x86_error"] is not None for r in rs),
            "i1_runs": sum(bool(r["i1"]) for r in rs),
            "undef_steps": sum(r["undef_steps"] for r in rs),
            "stops": dict(stops), "CodeFits_violations": len(j["CodeFits"]), "gots": j["gots"],
            "patch": j["patch"], "kmut": j["kmut"],
            "first_violation": next((r["violations"][0] for r in rs if r["violations"]), None),
            "first_x86_error": next((r["x86_error"] for r in rs if r["x86_error"] is not None), None),
        }
        progs[j["prog"]] = e
        for k in ("runs", "kraken_steps", "x86_steps", "neg_total", "neg_failed", "violating_runs",
                  "kraken_errors", "x86_errors", "i1_runs", "random_states", "undef_steps"):
            tot[k] += e[k]
    res = Counter()
    for f in glob.glob(os.path.join(work, "*.trace.jsonl")):
        ch = f.split(".")[-3].split("-")[-1]
        for line in open(f):
            try:
                t = json.loads(line)
            except Exception:
                continue
            for v in t.get("resolved", []) or []:
                res[(ch, "no-match" if v == "NO-MATCH" else "nonzero" if v not in ("0", "0x0", "flags0") else "zero")] += 1
    out = {"totals": dict(tot), "programs": progs,
           "undefined_resolutions_in_traces": {f"{c}/{z}": n for (c, z), n in sorted(res.items())}}
    os.makedirs(outdir, exist_ok=True)
    json.dump(out, open(os.path.join(outdir, name), "w"), indent=1)
    print(f"{'program':30s} runs R0 neg(fail) ksteps x86steps viol kerr xerr i1 undef")
    for p, e in progs.items():
        print(f"{p:30s} {e['runs']:4d} {str(e['R0_all'])[0]} {e['neg_total']:4d}({e['neg_failed']}) "
              f"{e['kraken_steps']:7d} {e['x86_steps']:7d} {e['violating_runs']:3d} {e['kraken_errors']:3d} "
              f"{e['x86_errors']:3d} {e['i1_runs']:3d} {e['undef_steps']:6d}")
    print("totals", dict(tot))
    print("resolutions", out["undefined_resolutions_in_traces"])


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("--name=")]
    n = [x[7:] for x in sys.argv[1:] if x.startswith("--name=")]
    main(a[0], a[1], *(n[:1]))
