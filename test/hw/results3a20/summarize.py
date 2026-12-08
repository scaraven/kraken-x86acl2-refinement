"""summary.txt from a jobs.sh work directory: python3 -I test/hw/results3a20/summarize.py WORKDIR"""
import json, sys, gzip, collections
W = sys.argv[1]
print("leanVM 3a2085219b on verifyHost, `small` start states (test/hw/RunXmss3a20.lean); test/hw/results3a20/jobs.sh")
print()
print("lockstep3, xmss_verify:")
for c in ["trivial", "ones", "random"]:
    r = json.loads(open(f"{W}/ls-xv-{c}.jsonl").readline()); st = r["result"]["stats"]
    print(f"  {c:7} stop={r['result']['stop']!r} R0={r['result']['R0']} kraken_steps={st['kraken_steps']} model_steps={st['model_steps']} "
          f"failures={len(st['failures'])} a_eval={st['a_eval']} b={st['b']} block_eval_differ={st['block_eval']['differ']} "
          f"mirror_differ={st['mirror_evalEffects']['differ']}+{st['mirror_handleEffects']['differ']} canonsucc_fail={st['canonsucc_fail']} "
          f"forms={len(st['forms'])} movMI32_steps={st['forms'].get('mov a64 w32 m[reg+int],imm:int', {}).get('steps', 0)} final_pc={r['result'].get('final_pc')} ms={r['ms']}")
print()
print("hardware vectors (model, Kraken, CPU), classes per suite:")
cls = collections.defaultdict(collections.Counter)
for l in gzip.open(f"{W}/cmp.jsonl.gz", "rt"):
    r = json.loads(l); cls[r["tag"]][r["class"]] += 1
for t, c in cls.items(): print(f"  {t}: {dict(c)}")
print()
print("xmss_verify prefix by function (function, vectors, first step):")
runs = []
for l in open(f"{W}/vec-xmss_verify.jsonl"):
    v = json.loads(l); pc = int(v["code"][0], 16)
    f = "memcpy" if pc < 0x201540 else "memset" if pc < 0x204990 else "xmss_verify" if pc < 0x205b40 else \
        "keccak_f" if pc < 0x206460 else "update" if pc < 0x206640 else "finalize"
    if "w32 m[" in v["form"] and "imm" in v["form"]: print(f"  MovMI32 at step {v['run_step']}: {v['code'][0]} {v['text']}")
    if not runs or runs[-1][0] != f: runs.append([f, 0, v["run_step"]])
    runs[-1][1] += 1
tot = collections.Counter()
for f, n, s in runs: tot[f] += n
print("  totals:", dict(tot))
print("  sequence:", " ".join(f"{f}:{n}@{s}" for f, n, s in runs))
