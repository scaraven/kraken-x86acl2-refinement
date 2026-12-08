#!/usr/bin/env python3
"""Aggregate lockstep3 JSON lines (from run.py) into the tables of doc/evidence/lockstep3.md.

  summarize.py forms DIR [--min-steps 100 --min-states 10]
  summarize.py xmss DIR
  summarize.py mutations DIR            (every *.jsonl below DIR, rows of runs with L3_KMUT)
  summarize.py cells DIR --tsv FILE [--tag ext|cnt0] [--counts FILE]
  summarize.py clseeds DIR              (input lines for ClCount.lean)

DIR holds the JSON lines: forms.*.jsonl (forms, cells) or xmss.*.jsonl (xmss). The stored rows
are test/lockstep3/results/*.jsonl.gz; unpack them first, e.g.
  zcat results/forms.jsonl.gz > W/forms.r.jsonl; zcat results/directed.jsonl.gz > W/forms.d.jsonl
  zcat results/cells.jsonl.gz > W/forms.x.jsonl; zcat results/xmss.jsonl.gz > W/xmss.all.jsonl

Prints Markdown. Totals count every executed Kraken step: (a) eval / runner leaf membership,
(b) R-related leaf found, (c) eval's own leaf not R-related although another is (demonic), and
failures (no R-related leaf, or (a) failing, or a mirror / block-eval mismatch).
"""
import json, sys, glob, os, argparse
from collections import defaultdict


def load(d, pat):
    rows = []
    for f in sorted(glob.glob(os.path.join(d, pat))):
        with open(f) as h:
            for l in h:
                l = l.strip()
                if l:
                    rows.append(json.loads(l))
    return rows


def add(tot, st):
    tot["kraken_steps"] += st["kraken_steps"]
    tot["model_steps"] += st["model_steps"]
    tot["undef_steps"] += st["undef_steps"]
    tot["leaves"] += st["leaves_enumerated"]
    for k in ("pass", "fail"):
        tot["a_eval_" + k] += st["a_eval"][k]
        tot["a_runner_" + k] += st["a_runner"][k]
        tot["b_" + k] += st["b"][k]
    tot["a_eval_error"] += st["a_eval"]["eval_error"]
    tot["a_runner_none"] += st["a_runner"]["none"]
    tot["c_demonic"] += st["c_demonic"]
    tot["canonsucc_fail"] += st["canonsucc_fail"]
    tot["mirror_handle_differ"] += st["mirror_handleEffects"]["differ"]
    tot["mirror_eval_differ"] += st["mirror_evalEffects"]["differ"]
    tot["mirror_handle_equal"] += st["mirror_handleEffects"]["equal"]
    tot["mirror_eval_equal"] += st["mirror_evalEffects"]["equal"]
    tot["block_equal"] += st["block_eval"]["equal"]
    tot["block_differ"] += st["block_eval"]["differ"]
    tot["block_skipped"] += st["block_eval"]["skipped"]
    tot["failures"] += len(st["failures"])


# Stop reasons that are not a finding: the end of the program or the step bound, and a reachable
# Kraken failure leaf (step1C false, so the step carries no obligation). Every other stop (a model
# error where Kraken steps, Frame failing, no R-related leaf, leaving the program, a model error
# where CanonSucc fails) makes the run bad, whatever the counters say.
BENIGN_STOPS = {"stop pc reached", "max_steps", "kraken step1 false (a failure leaf is reachable)"}


def bad(st):
    return (st["a_eval"]["fail"] + st["a_runner"]["fail"] + st["b"]["fail"] + st["canonsucc_fail"]
            + st["mirror_handleEffects"]["differ"] + st["mirror_evalEffects"]["differ"]
            + st["block_eval"]["differ"] + len(st["failures"])) > 0


def bad_row(r):
    """A run row is bad if a counter or failure says so, R fails at the start, the stop reason is
    not benign, or the Host-level Encodable check (`encodableB`) is not true."""
    res = r["result"]
    return (bad(res["stats"]) or not res.get("R0", False) or res.get("stop") not in BENIGN_STOPS
            or r.get("encodable") is not True)


def totals_table(tot):
    print("| quantity | count |\n|---|---|")
    for k, v in tot.items():
        print(f"| {k} | {v} |")


def forms(a):
    rows = load(a.dir, "forms.*.jsonl")
    tot = defaultdict(int)
    per = defaultdict(lambda: {"steps": 0, "states": set(), "choices": set(), "classes": set(),
                               "runs": 0, "bad": 0, "stops": defaultdict(int), "ms": 0})
    failing = []
    errors = defaultdict(int)
    cells = defaultdict(lambda: {"steps": 0, "states": set(), "choices": set()})
    # directed runs (RunDirected.lean): steps of the form landing in the run's target class
    aim = defaultdict(lambda: [0, 0])
    for r in rows:
        if "target" in r and "stats" in r.get("result", {}):
            fs = r["result"]["stats"]["forms"].get(r["form"])
            if fs:
                aim[r["form"]][0] += fs["classes"].get(r["target"], 0)
                aim[r["form"]][1] += fs["steps"]
    for r in rows:
        if "result" in r and "stats" not in r["result"]:
            errors[(r["form"], "start state not R-related: " + ",".join(r["result"].get("R0_violations", [])))] += 1
            continue
        if "result" not in r:
            errors[(r["form"], r["error"].split(":")[0] + ": " + r["error"].split("is ")[-1])] += 1
            continue
        st = r["result"]["stats"]
        add(tot, st)
        f = r["form"]
        p = per[f]
        p["runs"] += 1
        p["ms"] += r["ms"]
        p["stops"][r["result"]["stop"]] += 1
        fs = st["forms"].get(f)
        if fs:
            for c, n in fs["classes"].items():
                cell = cells[(f, c)]
                cell["steps"] += n
                cell["states"].add(r["seed"])
                cell["choices"].add(r["choice"])
            p["steps"] += fs["steps"]
            p["classes"].update(fs["classes"].keys())
            p["states"].add(r["seed"])
            p["choices"].add(r["choice"])
        if bad_row(r):
            p["bad"] += 1
            failing.append(r)
    tot["runs"] = len(rows) - sum(errors.values())
    tot["bad_runs"] = len(failing)
    tot["encodable_not_true"] = sum(1 for r in rows if "stats" in r.get("result", {}) and r.get("encodable") is not True)
    tot["programs_not_run"] = sum(errors.values())
    tot["forms"] = len(per)
    met = [f for f, p in per.items() if p["steps"] >= a.min_steps and len(p["states"]) >= a.min_states and len(p["choices"]) == 3]
    print(f"## Forms: {len(rows)} runs, {len(per)} forms\n")
    totals_table(tot)
    print(f"\nForms meeting >= {a.min_steps} steps of the form, >= {a.min_states} start states, all 3 choice sources: "
          f"{len(met)} / {len(per)}\n")
    cmet = [k for k, c in cells.items() if c["steps"] >= a.min_steps and len(c["states"]) >= a.min_states and len(c["choices"]) == 3]
    print(f"(form x flag class) cells meeting the same target: {len(cmet)} / {len(cells)} "
          f"(class `-` = form neither writes nor reads flags; a form's operand size is part of its key)\n")
    stops = defaultdict(int)
    for p in per.values():
        for k, v in p["stops"].items():
            stops[k] += v
    print("Stop reasons: " + ", ".join(f"{k}: {v}" for k, v in sorted(stops.items())) + "\n")
    print("| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |\n|---|---|---|---|---|---|---|---|")
    for f in sorted(per):
        p = per[f]
        print(f"| `{f}` | {p['runs']} | {p['steps']} | {len(p['states'])} | {len(p['choices'])} | "
              f"{len(p['classes'] - {'-'})} | {p['bad']} | {p['ms']} |")
    if errors:
        print("\n### Generated programs not run\n")
        for (f, e), n in sorted(errors.items()):
            print(f"- `{f}`: {n} x {e}")
    if failing:
        print("\n### Failing runs\n")
        for r in failing[:50]:
            print("```\n" + json.dumps({k: r[k] for k in ("form", "choice", "seed", "src")}) + "\n"
                  + json.dumps(r["result"]["stats"]["failures"])[:4000] + "\n" + str(r["result"].get("detail")) + "\n```")
    # cells that meet the step and state counts but are seen under fewer choice sources: the
    # class differs in a bit x86isa leaves undefined, which the trivial source sets to 0 and the
    # all-ones source to 1 (so one of them can never produce the cell)
    conly = [k for k, c in cells.items() if k not in cmet and c["steps"] >= a.min_steps
             and len(c["states"]) >= a.min_states]
    print(f"Cells below the target only by the number of choice sources: {len(conly)}; "
          f"of these, missing exactly `trivial` or exactly `ones`: "
          f"{sum(1 for k in conly if sorted(cells[k]['choices']) in (['ones', 'random'], ['random', 'trivial']))}\n")
    print("\n### (form x flag class) cells below the target\n")
    print("| form | class | steps | start states | choices |\n|---|---|---|---|---|")
    for k in sorted(cells):
        c = cells[k]
        if k not in cmet:
            print(f"| `{k[0]}` | {k[1]} | {c['steps']} | {len(c['states'])} | {','.join(sorted(c['choices']))} |")
    if aim:
        print("\n### Directed runs: steps of the form in the run's target class\n")
        print("| form | in target | steps | % |\n|---|---|---|---|")
        for f in sorted(aim):
            h, n = aim[f]
            print(f"| `{f}` | {h} | {n} | {100 * h // max(n, 1)} |")
    not_met = [f for f in per if f not in met]
    if not_met:
        print("\n### Forms below the coverage target\n")
        for f in sorted(not_met):
            p = per[f]
            print(f"- `{f}`: {p['steps']} steps, {len(p['states'])} states, stops {dict(p['stops'])}")


def xmss(a):
    rows = load(a.dir, "xmss.*.jsonl")
    tot = defaultdict(int)
    per = defaultdict(lambda: defaultdict(int))
    print(f"## leanXMSS: {len(rows)} runs\n")
    print("| spec | layout | start state | choice | Kraken steps | model steps | undef steps | (a) eval pass/fail | (b) pass/fail | (c) demonic | block eval eq/diff | stop | ms |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    failing = []
    for r in rows:
        st = r["result"]["stats"]
        add(tot, st)
        print(f"| {r['spec']} | {r['layout']} | {r['start_state']} | {r['choice']} | {st['kraken_steps']} | {st['model_steps']} | "
              f"{st['undef_steps']} | {st['a_eval']['pass']}/{st['a_eval']['fail']} | {st['b']['pass']}/{st['b']['fail']} | "
              f"{st['c_demonic']} | {st['block_eval']['equal']}/{st['block_eval']['differ']} | {r['result']['stop']} | {r['ms']} |")
        if bad_row(r):
            failing.append(r)
    tot["runs"] = len(rows)
    tot["bad_runs"] = len(failing)
    tot["encodable_not_true"] = sum(1 for r in rows if r.get("encodable") is not True)
    print()
    totals_table(tot)
    infos = {(r["spec"], json.dumps(r["layout_info"], sort_keys=True)) for r in rows}
    print("\nLayouts:\n")
    for s, i in sorted(infos):
        print(f"- {s}: `{i}`")
    if failing:
        print("\n### Failing runs\n")
        for r in failing[:50]:
            print("```\n" + json.dumps({k: r[k] for k in ("spec", "start_state", "choice", "seed")}) + "\n"
                  + json.dumps(r["result"]["stats"]["failures"])[:4000] + "\n" + str(r["result"].get("detail")) + "\n```")


def mutations(a):
    """Rows of mutation runs (field `kmut`): runs, caught (a (b) failure or a non-benign stop),
    and the clauses the closest leaf violates (or the failure kind when there is no clause)."""
    rows = []
    for f in sorted(glob.glob(os.path.join(a.dir, "**", "*.jsonl"), recursive=True)):
        rows += [json.loads(l) for l in open(f) if l.strip()]
    grp = defaultdict(lambda: {"runs": 0, "caught": 0, "why": defaultdict(int)})
    for r in rows:
        if "kmut" not in r:
            continue
        suite = "xmss" if "spec" in r else "forms"
        g = grp[(suite, r["kmut"], r.get("spec", r.get("form")))]
        g["runs"] += 1
        st = r["result"]["stats"]
        if st["b"]["fail"] > 0 or r["result"]["stop"] not in BENIGN_STOPS:
            g["caught"] += 1
            for fl in st["failures"]:
                vs = fl.get("best_leaf_violations")
                for v in (vs if vs else [fl["kind"]]):
                    g["why"][v.split(":")[0]] += 1
    print("| suite | mutation | program / form | runs | caught | violated clause of the closest leaf, or failure kind |")
    print("|---|---|---|---|---|---|")
    for (suite, m, prog), g in sorted(grp.items()):
        why = ", ".join(f"{k} x{v}" for k, v in sorted(g["why"].items()))
        print(f"| {suite} | `{m}` | `{prog}` | {g['runs']} | {g['caught']} | {why} |")


def cells_mode(a):
    """Per listed cell: steps / start states / sources before (rows without `ext`) and in the new
    rows (`--tag ext`: ext rows without `cnt0`; `--tag cnt0`: cnt0 rows). With --counts (output of
    ClCount.lean), the new rows of `cl` forms split by count = 0 mod 64 or not."""
    rows = load(a.dir, "forms.*.jsonl")
    want = []
    for l in open(a.tsv):
        if l.strip():
            k, c = l.rstrip("\n").split("\t")[:2]
            if (k, c) not in want:
                want.append((k, c))
    def new(r):
        return bool(r.get("cnt0")) if a.tag == "cnt0" else bool(r.get("ext")) and not r.get("cnt0")
    agg = defaultdict(lambda: [0, set(), set()])
    cnt = {}
    if a.counts:
        for l in open(a.counts):
            p = l.rstrip("\n").split("\t")
            if len(p) >= 3:
                cnt[(p[0], p[1])] = int(p[2])
    split = defaultdict(lambda: [0, set(), 0, set()])
    for r in rows:
        st = r.get("result", {}).get("stats")
        if not st:
            continue
        fs = st["forms"].get(r["form"])
        if not fs:
            continue
        side = "new" if new(r) else ("before" if not r.get("ext") else None)
        if side is None:
            continue
        for c, n in fs["classes"].items():
            if (r["form"], c) in want:
                x = agg[(side, r["form"], c)]
                x[0] += n; x[1].add(r["seed"]); x[2].add(r["choice"])
                if side == "new" and (r["form"], r["seed"]) in cnt:
                    y = split[(r["form"], c)]
                    if cnt[(r["form"], r["seed"])] % 64 == 0:
                        y[0] += n; y[1].add(r["seed"])
                    else:
                        y[2] += n; y[3].add(r["seed"])
    print("| form | class | before: steps / states / sources | new rows: steps / states / sources |\n|---|---|---|---|")
    def f(x):
        return f"{x[0]} / {len(x[1])} / {','.join(sorted(x[2]))}"
    for k, c in want:
        print(f"| `{k}` | {c} | {f(agg[('before', k, c)])} | {f(agg[('new', k, c)])} |")
    if a.counts:
        print("\n| form | class | count = 0 mod 64 (flags kept): steps / states | count != 0 mod 64: steps / states |\n|---|---|---|---|")
        for k, c in want:
            if (k, c) in split:
                y = split[(k, c)]
                print(f"| `{k}` | {c} | {y[0]} / {len(y[1])} | {y[2]} / {len(y[3])} |")


def clseeds(a):
    seen = set()
    for r in load(a.dir, "forms.*.jsonl"):
        if r.get("ext") and not r.get("cnt0") and r["form"].endswith(",cl") and (r["form"], r["seed"]) not in seen:
            seen.add((r["form"], r["seed"]))
            print(f"{r['form']}\t{r['target']}\t{r['seed']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["forms", "xmss", "mutations", "cells", "clseeds"])
    ap.add_argument("dir")
    ap.add_argument("--min-steps", type=int, default=100)
    ap.add_argument("--min-states", type=int, default=10)
    ap.add_argument("--tsv")
    ap.add_argument("--tag", default="ext", choices=["ext", "cnt0"])
    ap.add_argument("--counts")
    a = ap.parse_args()
    {"forms": forms, "xmss": xmss, "mutations": mutations, "cells": cells_mode, "clseeds": clseeds}[a.mode](a)


if __name__ == "__main__":
    main()
