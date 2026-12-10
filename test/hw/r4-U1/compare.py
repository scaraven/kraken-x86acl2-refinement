#!/usr/bin/env python3
"""compare.py MODEL_CASES MODEL_OUT RUNNER_OUT [LABEL]: model (ModelRaw.lean) vs CPU (runner.c).

Per case: `agree` when both complete and the 16 GPRs, rip, rflags (CF PF AF ZF SF DF OF; every
flag these instructions define or leave unchanged) and the 64-byte data block are equal;
`agree-#UD` when the model raises `Fault: (:UD)` and the CPU faults with SIGILL; otherwise
`DIFFER` (or `model-error` / `setup`). Prints per-form class counts and the first differing
cases."""
import collections, sys

MASK = 0xCD5
cases = {}
for l in open(sys.argv[1]):
    w = l.split()
    cases[w[0]] = {"regs": [int(x, 16) for x in w[3:19]], "data": bytes.fromhex(w[21]),
                   "daddr": int(w[20], 16)}


def records(path):
    cur = None
    for l in open(path):
        p = l.split()
        if not p:
            continue
        if p[0] == "R":
            cur = {"id": p[1], "status": p[2], "rest": p[3:], "w": {}}
        elif p[0] == "G":
            cur["g"] = p[1:]
        elif p[0] == "M":
            cur["mem"] = bytes.fromhex(p[2])
        elif p[0] == "W":
            cur["w"][int(p[1], 16)] = int(p[3], 16)
        elif p[0] == "E":
            yield cur


model = {r["id"]: r for r in records(sys.argv[2])}
hw = {r["id"]: r for r in records(sys.argv[3])}
counts = collections.defaultdict(collections.Counter)
shown = 0
for cid, c in cases.items():
    form = cid.split("/")[0]
    m, h = model.get(cid), hw.get(cid)
    why = ""
    if m is None or h is None:
        cls = "missing"
    elif h["status"] == "setup":
        cls = "setup"
    elif m["status"] == "error":
        msg = " ".join(m["rest"])
        if "Fault: (:UD)" in msg and h["status"] == "fault" and h["rest"][0] == "4":
            cls = "agree-#UD"
        else:
            cls, why = "model-error", f"model: {msg}; cpu: {h['status']} {h['rest'][:1]}"
    elif h["status"] != "ok":
        cls, why = "DIFFER", f"cpu {h['status']} signo {h['rest'][0]}, model completes"
    else:
        mg = [int(x, 16) for x in m["g"][:18]]
        hg = [int(x, 16) for x in h["g"]]
        hdata = bytearray(c["data"])
        for a, v in h["w"].items():
            if c["daddr"] <= a < c["daddr"] + len(hdata):
                hdata[a - c["daddr"]] = v
        diffs = [i for i in range(17) if mg[i] != hg[i]]
        if (mg[17] ^ hg[17]) & MASK:
            diffs.append("rflags")
        if bytes(hdata) != m["mem"]:
            diffs.append("data")
        if m["g"][18] != "false" or m["g"][19] != "false":
            diffs.append("fault_reg/ms_reg")
        cls = "agree" if not diffs else "DIFFER"
        if diffs:
            why = f"differs in {diffs}: model {[hex(mg[i]) for i in diffs if isinstance(i, int)]} " \
                  f"cpu {[hex(hg[i]) for i in diffs if isinstance(i, int)]}"
    counts[form][cls] += 1
    if why and shown < 12:
        print(f"  {cid}: {cls}: {why}")
        shown += 1
label = sys.argv[4] if len(sys.argv) > 4 else ""
tot = collections.Counter()
for form, cnt in counts.items():
    tot.update(cnt)
    print(f"{label}{form:18} " + " ".join(f"{k} {v}" for k, v in sorted(cnt.items())))
print(f"{label}TOTAL {sum(tot.values())}: " + " ".join(f"{k} {v}" for k, v in sorted(tot.items())))
