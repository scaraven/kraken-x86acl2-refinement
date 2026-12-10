#!/usr/bin/env python3
"""Hardware vectors: runner input, comparison, classification (test/hw, doc/evidence/hw-model.md).

  hw.py mkinput TAG VECTORS.jsonl[.gz] > in.txt          runner input; ids are TAG/<id>
  hw.py compare [--mutate flag|store|rip|reg] OUT.jsonl (TAG VECTORS RESULTS)...
                                                         one row per vector, summary on stdout
  hw.py undef (TAG VECTORS RESULTS)...                   the CPU's values of model-undefined flags

Comparison of one vector (pre-state s, instruction at rip, n instructions):
* hardware (runner.c): fault (a signal) or the GPRs, rip, rflags and every changed byte of the
  mapped pages after n single steps;
* model: the result under each of four choice sources. A bit is model-undefined on this input
  if two sources give different values for it (rflags bits, GPRs, rip, bytes). The defined part
  is compared exactly: the 16 GPRs, rip, the rflags bits CF PF AF ZF SF DF OF that are not
  undefined, and every byte of L (the bytes R names) that is not undefined. rflags bits outside
  those seven are not part of the model/Kraken state R relates; TF (bit 8) and RF (bit 16) are
  set by the single-step mechanism and the fault frame, and are masked.
* Kraken: step1's leaves (all of them unless the tree has a word-valued undefined) or a
  reachable failure. Kraken == hardware iff some leaf equals the hardware result on the 16 GPRs,
  rip, the seven flags and L (or both fail).
* Marks, not part of the class: `model_frame_false` (lockstep3's frameB of a source's result is
  false: the model wrote a byte outside L; a model result without the field is an error),
  `hw_writes_outside_L`, `rflags_other_changed`. A
  vector with an unreadable page (runner `X` line) is a setup failure.
Classes: agree; MODEL WRONG (model != hw, Kraken == hw); KRAKEN WRONG (Kraken != hw,
model == hw); COMMON-MODE (model != hw, Kraken != hw, model == Kraken for some choice and
leaf); other.
"""
import gzip
import json
import sys
from collections import Counter, defaultdict

GPR_ORDER = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
             "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
FLAGS = {"CF": 0, "PF": 2, "AF": 4, "ZF": 6, "SF": 7, "DF": 10, "OF": 11}
MASK7 = sum(1 << b for b in FLAGS.values())  # 0xcd5
TF, RF = 1 << 8, 1 << 16
SOURCES = ["trivial", "ones", "random1", "random2"]


def opener(p):
    return gzip.open(p, "rt") if p.endswith(".gz") else open(p)


def hx(s):
    return int(s, 16) if isinstance(s, str) else s


def flagnames(m):
    return [n for n, b in sorted(FLAGS.items(), key=lambda x: x[1]) if m >> b & 1]


# ---------------------------------------------------------------- runner input

def mkinput(tag, path, out=sys.stdout):
    n = 0
    for line in opener(path):
        v = json.loads(line)
        pre = v["pre"]
        g = [hx(pre["regs"][r]) for r in GPR_ORDER] + [hx(pre["rip"]), hx(pre["rflags"])]
        # a negative count: single-step until rip leaves the instruction, at most |n| steps
        # (the rep string vectors of RunRep.lean, which set `until_leave`)
        nn = -v["n"] if v.get("until_leave") else v["n"]
        out.write(f"V {tag}/{v['id']} {nn}\n")
        out.write("G " + " ".join(f"{x:x}" for x in g) + "\n")
        for a, h in pre["mem"]:
            out.write(f"M {hx(a):x} {h}\n")
        a, h = v["code"]
        out.write(f"C {hx(a):x} {h}\n")
        out.write("E\n")
        n += 1
    print(f"mkinput: {n} vectors", file=sys.stderr)


# ---------------------------------------------------------------- runner output

def read_results(path):
    res = {}
    cur = None
    for line in opener(path):
        p = line.split()
        if not p:
            continue
        if p[0] == "R":
            cur = {"id": p[1], "status": p[2], "signo": int(p[3]), "si_code": int(p[4]),
                   "si_addr": int(p[5], 16), "steps": int(p[6]), "rflags_set": int(p[7], 16),
                   "detail": p[8] if len(p) > 8 else "", "w": {}, "unreadable": []}
        elif p[0] == "G":
            vals = [int(x, 16) for x in p[1:]]
            cur["regs"] = dict(zip(GPR_ORDER, vals[:16]))
            cur["rip"], cur["rflags"] = vals[16], vals[17]
        elif p[0] == "W":
            cur["w"][int(p[1], 16)] = (int(p[2], 16), int(p[3], 16))
        elif p[0] == "X":
            cur["unreadable"].append(int(p[1], 16))
        elif p[0] == "E":
            res[cur["id"]] = cur
            cur = None
    return res


# ---------------------------------------------------------------- states

def pre_state(v):
    pre = v["pre"]
    mem = {}
    for a, h in pre["mem"]:
        a = hx(a)
        for i in range(len(h) // 2):
            mem[a + i] = int(h[2 * i:2 * i + 2], 16)
    return {"regs": {r: hx(x) for r, x in pre["regs"].items()}, "rip": hx(pre["rip"]),
            "rflags": hx(pre["rflags"]), "mem": mem}


def apply_diff(pre, d):
    """A post-state from a difference (model result or Kraken leaf)."""
    regs = dict(pre["regs"])
    for r, x in d["regs"].items():
        regs[r] = None if x is None else hx(x)
    mem = dict(pre["mem"])
    for a, b in d["mem"]:
        mem[hx(a)] = b  # None: the byte is absent
    rip = d.get("rip")
    fl = d.get("rflags")
    return {"regs": regs, "rip": None if rip is None else hx(rip),
            "rflags": None if fl is None else hx(fl), "mem": mem}


def hw_state(pre, r):
    mem = dict(pre["mem"])
    for a, (_, after) in r["w"].items():
        if a in mem:
            mem[a] = after
    return {"regs": r["regs"], "rip": r["rip"], "rflags": r["rflags"], "mem": mem}


def diffs(x, y, L, skip_regs=(), skip_flags=0, skip_mem=()):
    """Names of the differences between states x and y over GPRs, rip, the seven flags, L."""
    out = []
    for r in GPR_ORDER:
        if r not in skip_regs and x["regs"].get(r) != y["regs"].get(r):
            out.append(r)
    if "rip" not in skip_regs and x["rip"] != y["rip"]:
        out.append("rip")
    fm = MASK7 & ~skip_flags
    if x["rflags"] is None or y["rflags"] is None:
        out.append("rflags-absent")
    else:
        out += ["flag." + n for n in flagnames((x["rflags"] ^ y["rflags"]) & fm)]
    bad = [a for a in L if a not in skip_mem and x["mem"].get(a) != y["mem"].get(a)]
    if bad:
        out.append(f"mem({len(bad)})@{bad[0]:#x}")
    return out


# ---------------------------------------------------------------- mutation self-test

def mutate(kind, v, pre, posts, und_flags, und_mem, k=0):
    """Perturb every model post-state; returns the perturbed item's name, or None if the
    mutation does not apply. `k` (the vector's index) picks which defined flag is flipped, so
    that every one of the seven flags is flipped on some vectors."""
    oks = [p for p in posts.values() if p is not None]
    if not oks:
        return None
    if kind == "flag":
        defined = [b for b in sorted(FLAGS.values()) if not (und_flags >> b & 1)]
        if not defined:
            return None
        b = defined[k % len(defined)]
        for p in oks:
            p["rflags"] ^= 1 << b
        return flagnames(1 << b)[0]
    elif kind == "rip":
        for p in oks:
            p["rip"] = (p["rip"] + 1) % 2 ** 64
        return "rip"
    elif kind == "reg":
        # stage T1: flip bit 8 of the first register the model's diff writes (the k-th one, when
        # it writes several, so that both registers of an exchange are flipped on some vectors)
        written = sorted(v["model"]["trivial"].get("regs", {}))
        if not written:
            return None
        r = written[k % len(written)]
        for p in oks:
            if p["regs"].get(r) is not None:
                p["regs"][r] ^= 1 << 8
        return "reg:" + r
    elif kind == "store":
        written = [hx(a) for a, _ in v["model"]["trivial"].get("mem", []) if hx(a) not in und_mem]
        if not written:
            return None
        a = written[0]
        for p in oks:
            if p["mem"].get(a) is not None:
                p["mem"][a] ^= 1
        return "store"
    return None


# ---------------------------------------------------------------- comparison

def compare_one(v, r, mut=None, idx=0):
    pre = pre_state(v)
    L = sorted(pre["mem"])
    Lset = set(L)
    und = v["model_undef"]
    und_flags = hx(und["flags_mask"]) & MASK7
    und_regs = set(und["regs"])
    und_mem = {hx(a.strip('"')) for a in und["mem"]}  # HwVec.undefOf writes JSON-quoted addresses
    posts = {}
    for c in SOURCES:
        m = v["model"][c]
        posts[c] = apply_diff(pre, m) if m["ok"] else None
    row = {"id": r["id"], "form": v["form"], "text": v["text"], "n": v["n"]}
    for k in ("suite", "spec", "start_state", "sweep", "target", "census_form", "case", "mn", "w",
              "kind", "count", "value", "flags_in"):
        if k in v:
            row[k] = v[k]
    # lockstep3's frameB of each source's result: False means the model wrote outside L
    for c in SOURCES:
        if v["model"][c].get("ok") and not isinstance(v["model"][c].get("frame"), bool):
            raise ValueError(f"{r['id']}: model result under {c} has no boolean frame field")
    frame_false = [c for c in SOURCES if v["model"][c].get("ok") and v["model"][c]["frame"] is False]
    if frame_false:
        row["model_frame_false"] = frame_false
    if mut is not None:
        what = mutate(mut, v, pre, posts, und_flags, und_mem, idx)
        if what is None:
            row["class"] = "mutation-not-applicable"
            return row
        row["mutated"] = what
    model_faults = [c for c in SOURCES if posts[c] is None]
    hw_fault = r["status"] == "fault"
    row["hw"] = r["status"] if r["status"] != "fault" else f"fault sig{r['signo']} code{r['si_code']} addr{r['si_addr']:#x}"
    if r["status"] == "setup" or r["unreadable"]:
        # an unreadable page would otherwise compare as unchanged
        row["class"] = "setup-failure"
        row["detail"] = r["detail"] if r["status"] == "setup" else f"unreadable pages {[hex(a) for a in r['unreadable']]}"
        return row
    hw = None if hw_fault else hw_state(pre, r)
    if hw is not None:
        f = hw["rflags"]
        row["hw_class"] = "C%dZ%dS%dO%d" % (f & 1, f >> 6 & 1, f >> 7 & 1, f >> 11 & 1)
    # hardware writes outside L (bytes of the mapped pages that R does not name)
    outside = [a for a in r["w"] if a not in Lset]
    if outside:
        row["hw_writes_outside_L"] = [f"{a:#x}" for a in outside[:8]]
    if hw is not None:
        other = ~(MASK7 | TF | RF) & 0xffffffff
        if (hw["rflags"] ^ pre["rflags"]) & other:
            row["rflags_other_changed"] = f"{pre['rflags']:#x}->{hw['rflags']:#x}"
    # model vs hardware
    if len(model_faults) == len(SOURCES):
        model_eq = hw_fault
        row["model"] = "fault"
        mdiff = [] if hw_fault else ["model faults, hardware does not"]
    elif model_faults:
        model_eq = False
        row["model"] = "choice-dependent fault"
        mdiff = [f"model faults under {model_faults} only"]
    elif hw_fault:
        model_eq = False
        row["model"] = "ok"
        mdiff = ["hardware faults, model does not"]
    else:
        row["model"] = "ok"
        mdiff = diffs(posts["trivial"], hw, L, und_regs, und_flags, und_mem)
        model_eq = not mdiff
        if und_flags:
            hbits = hw["rflags"] & und_flags
            row["undef_flags"] = flagnames(und_flags)
            row["hw_undef_bits"] = {n: (hw["rflags"] >> FLAGS[n]) & 1 for n in flagnames(und_flags)}
            row["undef_joint_reproduced_by"] = [c for c in SOURCES if posts[c]["rflags"] & und_flags == hbits]
            row["undef_each_bit_reproduced"] = all(
                any((posts[c]["rflags"] >> FLAGS[n] & 1) == row["hw_undef_bits"][n] for c in SOURCES)
                for n in row["undef_flags"])
        if und_regs or und_mem:
            row["undef_regs_mem"] = [sorted(und_regs), len(und_mem)]
    row["model_diff"] = mdiff
    # Kraken vs hardware, and Kraken vs model
    k = v["kraken"]
    leaves = [apply_diff(pre, l) for l in k["leaves"]]
    row["kraken_leaves"] = len(leaves)
    if k["word_undef"]:
        row["kraken_word_undef"] = True
    if k["fails"]:
        kr_eq = hw_fault
        row["kraken"] = "fails"
        kdiff = [] if hw_fault else ["Kraken failure leaf reachable, hardware steps"]
        mk_eq = len(model_faults) == len(SOURCES)
    else:
        row["kraken"] = "ok"
        if hw_fault:
            kr_eq, kdiff = False, ["hardware faults, Kraken steps"]
        else:
            best = None
            for l in leaves:
                d = diffs(l, hw, L)
                if best is None or len(d) < len(best):
                    best = d
                if not d:
                    break
            kr_eq = best == []
            kdiff = best or []
        mk_eq = any(posts[c] is not None and not diffs(posts[c], l, L) for c in SOURCES for l in leaves)
    row["kraken_diff"] = kdiff
    row["model_eq_kraken"] = mk_eq
    if model_eq and kr_eq:
        cls = "agree"
    elif not model_eq and kr_eq:
        cls = "MODEL WRONG"
    elif model_eq and not kr_eq:
        cls = "KRAKEN WRONG"
    elif mk_eq:
        cls = "COMMON-MODE"
    else:
        cls = "other"
    row["class"] = cls
    return row


def compare(argv):
    mut = None
    if argv and argv[0] == "--mutate":
        mut = argv[1]
        argv = argv[2:]
    outp = argv[0]
    triples = [argv[i:i + 3] for i in range(1, len(argv), 3)]
    out = gzip.open(outp, "wt") if outp.endswith(".gz") else open(outp, "w")
    classes = Counter()
    missing = 0
    frame_false = 0
    # mutation passes: how many of the vectors that agree without mutation the mutation turns
    # into a non-agree class, per mutated item
    base_agree, caught = Counter(), Counter()
    idx = 0
    for tag, vpath, rpath in triples:
        res = read_results(rpath)
        for line in opener(vpath):
            v = json.loads(line)
            rid = f"{tag}/{v['id']}"
            r = res.get(rid)
            if r is None:
                missing += 1
                continue
            row = compare_one(v, r, mut, idx)
            idx += 1
            row["tag"] = tag
            classes[row["class"]] += 1
            frame_false += "model_frame_false" in row
            if mut is not None and "mutated" in row and compare_one(v, r)["class"] == "agree":
                base_agree[row["mutated"]] += 1
                caught[row["mutated"]] += row["class"] != "agree"
            out.write(json.dumps(row) + "\n")
    out.close()
    summary = {"mutation": mut, "classes": classes, "missing_results": missing,
               "model_frame_false": frame_false}
    if mut is not None:
        summary["baseline_agree"] = base_agree
        summary["caught_among_baseline_agree"] = caught
    print(json.dumps(summary))


# ---------------------------------------------------------------- AMD values of undefined flags

def _regnames():
    legacy = {"rax": ("eax", "ax", "al"), "rbx": ("ebx", "bx", "bl"), "rcx": ("ecx", "cx", "cl"),
              "rdx": ("edx", "dx", "dl"), "rsi": ("esi", "si", "sil"), "rdi": ("edi", "di", "dil"),
              "rbp": ("ebp", "bp", "bpl"), "rsp": ("esp", "sp", "spl")}
    t = {}
    for r in GPR_ORDER:
        e, x, l = legacy.get(r, (r + "d", r + "w", r + "b"))
        t[r], t[e], t[x], t[l] = (r, 64), (r, 32), (r, 16), (r, 8)
    return t


REGNAMES = _regnames()


def parity(b):
    return 1 - bin(b & 0xff).count("1") % 2


def undef_values(argv):
    """For every vector whose model result leaves a flag undefined and where the CPU steps:
    group by (mnemonic, width, masked count class, flag) and list the rules that hold for the
    CPU's value in every case of the group."""
    groups = defaultdict(lambda: {"n": 0, "ones": 0, "rules": None})
    for tag, vpath, rpath in [argv[i:i + 3] for i in range(0, len(argv), 3)]:
        res = read_results(rpath)
        for line in opener(vpath):
            v = json.loads(line)
            r = res.get(f"{tag}/{v['id']}")
            if r is None or r["status"] != "ok":
                continue
            und = hx(v["model_undef"]["flags_mask"]) & MASK7
            if not und:
                continue
            parts = v["text"].split(None, 1)
            ops = [o.strip() for o in parts[1].split(",")] if len(parts) > 1 else []
            dest = REGNAMES.get(ops[-1].lstrip("%")) if ops and ops[-1].startswith("%") else None
            if dest is None:
                continue
            reg, w = dest
            pre = pre_state(v)
            m = (1 << w) - 1
            a, res_ = pre["regs"][reg] & m, r["regs"][reg] & m
            mn = v["form"].split()[0]
            cnt = "-"
            if mn in ("shl", "shr", "sar", "rol", "ror", "shrd", "shld"):
                c = pre["regs"]["rcx"] & 0xff if ops[0] == "%cl" else int(ops[0].lstrip("$"), 0)
                c &= 0x3f if w == 64 else 0x1f
                if mn in ("rol", "ror") and c and w < 32:
                    cnt = "rot>w" if c >= w else ("1" if c == 1 else "2..w-1")
                    c %= w
                else:
                    cnt = "0" if c == 0 else "1" if c == 1 else ">1"
            fl = r["rflags"]
            msb = lambda x: x >> (w - 1) & 1
            cf = fl & 1
            hyp = {
                "0": lambda: 0, "1": lambda: 1,
                "unchanged": lambda n: pre["rflags"] >> FLAGS[n] & 1,
                "msb(result)": lambda: msb(res_), "result==0": lambda: int(res_ == 0),
                "parity(result)": lambda: parity(res_),
                "msb(result)^CF": lambda: msb(res_) ^ cf,
                "msb(result)^msb-1(result)": lambda: msb(res_) ^ (res_ >> (w - 2) & 1),
                "msb(input)": lambda: msb(a),
                "msb(input)^msb(result)": lambda: msb(a) ^ msb(res_),
            }
            for n in flagnames(und):
                bit = fl >> FLAGS[n] & 1
                g = groups[(mn, w, cnt, n)]
                g["n"] += 1
                g["ones"] += bit
                ok = {k for k, f in hyp.items() if (f(n) if k == "unchanged" else f()) == bit}
                g["rules"] = ok if g["rules"] is None else g["rules"] & ok
    order = ["0", "1", "unchanged", "msb(result)", "result==0", "parity(result)", "msb(result)^CF",
             "msb(result)^msb-1(result)", "msb(input)", "msb(input)^msb(result)"]
    print("| mnemonic | width | masked count | flag | cases | CPU value 1 | rules that hold in every case |")
    print("|---|---|---|---|---|---|---|")
    for (mn, w, cnt, n), g in sorted(groups.items()):
        rules = [k for k in order if k in g["rules"]]
        print(f"| {mn} | {w} | {cnt} | {n} | {g['n']} | {g['ones']} | {', '.join(rules) or '(none of the listed)'} |")


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "mkinput":
        mkinput(sys.argv[2], sys.argv[3])
    elif cmd == "compare":
        compare(sys.argv[2:])
    elif cmd == "undef":
        undef_values(sys.argv[2:])
    else:
        sys.exit(__doc__)
