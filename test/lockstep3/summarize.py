#!/usr/bin/env python3
"""Aggregate lockstep3 JSON lines (from run.py) into the tables of doc/evidence/lockstep3.md.

  summarize.py forms DIR [--min-steps 100 --min-states 10]
  summarize.py xmss DIR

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


def bad(st):
    return (st["a_eval"]["fail"] + st["a_runner"]["fail"] + st["b"]["fail"] + st["canonsucc_fail"]
            + st["mirror_handleEffects"]["differ"] + st["mirror_evalEffects"]["differ"]
            + st["block_eval"]["differ"] + len(st["failures"])) > 0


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
        if bad(st) or not r["result"].get("R0", False):
            p["bad"] += 1
            failing.append(r)
    tot["runs"] = len(rows) - sum(errors.values())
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
        if bad(st) or not r["result"].get("R0", False):
            failing.append(r)
    tot["runs"] = len(rows)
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["forms", "xmss"])
    ap.add_argument("dir")
    ap.add_argument("--min-steps", type=int, default=100)
    ap.add_argument("--min-states", type=int, default=10)
    a = ap.parse_args()
    (forms if a.mode == "forms" else xmss)(a)


if __name__ == "__main__":
    main()
