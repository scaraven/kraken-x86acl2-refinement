#!/usr/bin/env python3
"""Tables for doc/evidence/hw-model.md from hw.py's comparison rows.

  summarize.py CMP.jsonl.gz CENSUS.tsv [MUT-flag.json MUT-store.json MUT-rip.json] > results.md
"""
import gzip
import json
import sys
from collections import Counter, defaultdict

CLASSES = ["agree", "MODEL WRONG", "KRAKEN WRONG", "COMMON-MODE", "other", "setup-failure"]


def main():
    rows = [json.loads(l) for l in gzip.open(sys.argv[1], "rt")]
    census = [l.split("\t")[0] for l in open(sys.argv[2]).read().splitlines()[1:] if l.strip()]
    muts = sys.argv[3:]
    p = print

    p("## Totals per suite\n")
    p("| suite | vectors | " + " | ".join(CLASSES) + " |")
    p("|---|---|" + "---|" * len(CLASSES))
    by = defaultdict(Counter)
    for r in rows:
        by[r.get("suite", "?")][r["class"]] += 1
    for s in sorted(by) + ["all"]:
        c = by[s] if s != "all" else sum(by.values(), Counter())
        p(f"| {s} | {sum(c.values())} | " + " | ".join(str(c[k]) for k in CLASSES) + " |")

    p("\n## Census forms (90 keys of test/census/results/forms-llvm.tsv)\n")
    p("Vectors whose instruction has the form key, over all suites (`nop` and `ret` helpers of the")
    p("generated programs included under their own keys).\n")
    p("| form | vectors | forms suite | directed | sweep | xmss | non-agree |")
    p("|---|---|---|---|---|---|---|")
    perf = defaultdict(Counter)
    bad = Counter()
    for r in rows:
        perf[r["form"]][r.get("suite", "?")] += 1
        if r["class"] != "agree":
            bad[r["form"]] += 1
    missing = []
    for f in census:
        c = perf.get(f, Counter())
        n = sum(c.values())
        if n == 0:
            missing.append(f)
        p(f"| `{f}` | {n} | {c['forms']} | {c['directed']} | {c['sweep']} | {c['xmss']} | {bad[f]} |")
    p(f"\nCensus forms with no vector: {len(missing)} {missing}")
    extra = sorted(set(perf) - set(census))
    p(f"\nForms outside the census that have vectors ({len(extra)}): " + ", ".join(f"`{f}` ({sum(perf[f].values())})" for f in extra))

    p("\n## Operand sizes\n")
    sz = Counter(r["form"].split()[2] if len(r["form"].split()) > 2 else "?" for r in rows)
    p("| size | vectors |\n|---|---|")
    for k in sorted(sz):
        p(f"| {k} | {sz[k]} |")

    p("\n## Shift and rotate count sweep\n")
    p("| mnemonic | width | count by | counts | vectors | non-agree |")
    p("|---|---|---|---|---|---|")
    sw = defaultdict(lambda: [set(), 0, 0])
    for r in rows:
        if r.get("sweep") == "count":
            k = (r["mn"], r["w"], r["kind"])
            sw[k][0].add(r["count"])
            sw[k][1] += 1
            sw[k][2] += r["class"] != "agree"
    for k in sorted(sw):
        cs, n, b = sw[k]
        p(f"| {k[0]} | {k[1]} | {k[2]} | {', '.join(str(c) for c in sorted(cs))} | {n} | {b} |")

    p("\n## Zero-count immediate shifts (the 28 cells lockstep3 did not observe)\n")
    p("Each vector's start flags are the target class; the count is 0 modulo the count mask, so the")
    p("CPU keeps the flags. 'classes' counts the distinct CF/ZF/SF/OF classes the CPU produced.\n")
    p("| form | immediates | vectors | classes on the CPU | CPU class = start class | non-agree |")
    p("|---|---|---|---|---|---|")
    zc = defaultdict(lambda: [set(), 0, set(), 0, 0])
    for r in rows:
        if r.get("sweep") == "zerocount":
            k = f"{r['mn']} a64 w{r['w']} r{r['w']},imm8:int"
            z = zc[k]
            z[0].add(r["count"])
            z[1] += 1
            if "hw_class" in r:
                z[2].add(r["hw_class"])
                z[3] += r["hw_class"] == r.get("target")
            z[4] += r["class"] != "agree"
    for k in sorted(zc):
        z = zc[k]
        p(f"| `{k}` | {sorted(z[0])} | {z[1]} | {len(z[2])} | {z[3]} | {z[4]} |")

    p("\n## leanXMSS vectors (lockstep3's states, sampled by stride)\n")
    p("| spec | start states | vectors | non-agree |\n|---|---|---|---|")
    xs = defaultdict(lambda: [set(), 0, 0])
    for r in rows:
        if r.get("suite") == "xmss":
            x = xs[r["spec"]]
            x[0].add(r["start_state"])
            x[1] += 1
            x[2] += r["class"] != "agree"
    for k in sorted(xs):
        p(f"| {k} | {len(xs[k][0])} | {xs[k][1]} | {xs[k][2]} |")

    p("\n## Non-agree vectors, grouped\n")
    p("| class | form | model differs on | Kraken differs on | vectors | example (tag/id: text) |")
    p("|---|---|---|---|---|---|")
    gprs = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"} | {f"r{i}" for i in range(8, 16)}

    def sig(ds):
        return ",".join(sorted({"dest GPR" if x in gprs else x.split("(")[0] for x in ds}))

    g = defaultdict(list)
    for r in rows:
        if r["class"] != "agree":
            g[(r["class"], r["form"], sig(r.get("model_diff", [])), sig(r.get("kraken_diff", [])))].append(r)
    for k in sorted(g):
        ex = g[k][0]
        p(f"| {k[0]} | `{k[1]}` | {k[2] or '-'} | {k[3] or '-'} | {len(g[k])} | {ex['id']}: `{ex['text']}` |")

    p("\n## Annotations\n")
    ann = Counter()
    for r in rows:
        for k in ("hw_writes_outside_L", "rflags_other_changed", "kraken_word_undef", "undef_regs_mem",
                  "model_frame_false"):
            if k in r:
                ann[k] += 1
        if r.get("model") == "fault":
            ann["model fault (every source)"] += 1
        if r.get("model") == "choice-dependent fault":
            ann["model choice-dependent fault"] += 1
        if r.get("hw", "").startswith("fault"):
            ann["hardware fault"] += 1
        if r.get("kraken") == "fails":
            ann["Kraken failure leaf reachable"] += 1
        if "undef_flags" in r:
            ann["model leaves a flag undefined"] += 1
            ann["  every undefined bit's CPU value given by some source"] += r["undef_each_bit_reproduced"]
            ann["  the CPU's undefined bits jointly given by one source"] += bool(r["undef_joint_reproduced_by"])
    p("| annotation | vectors |\n|---|---|")
    for k, v in ann.items():
        p(f"| {k} | {v} |")

    if muts:
        p("\n## Mutation self-test\n")
        p("| mutation of every model result | vectors it applies to | caught (not agree) | classes |")
        p("|---|---|---|---|")
        for m in muts:
            j = json.load(open(m))
            c = Counter(j["classes"])
            app = sum(v for k, v in c.items() if k != "mutation-not-applicable")
            p(f"| {j['mutation']} | {app} | {app - c['agree']} | {dict(c)} |")
        p("\nThe counts above include the vectors that already differ without mutation (the 436 "
          "MODEL WRONG ones), and a catch on those is no evidence; the table below counts only vectors that agree without mutation.")
        p("\nAmong the vectors that agree without mutation (the informative count), per mutated item:\n")
        p("| mutation | mutated item | baseline-agree vectors | caught |")
        p("|---|---|---|---|")
        for m in muts:
            j = json.load(open(m))
            for item, n in sorted(j.get("baseline_agree", {}).items()):
                p(f"| {j['mutation']} | {item} | {n} | {j['caught_among_baseline_agree'].get(item, 0)} |")


if __name__ == "__main__":
    main()
