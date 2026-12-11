#!/usr/bin/env python3
"""Sweep K: compare the CPU (sweep_hw.c) with Kraken (SweepEmit.lean), case by case.

  python3 -I check.py CASES.tsv RESULTS.txt [--jsonl OUT.jsonl] [--mutate KIND] [--noop]

For every runner result (`name`, `name~gl`, `name~g`, `name~l`) the Kraken result is the case's
`kraken0`, and `kraken1` (or `kraken0` again, `=`) its run with every `undefined` choice flipped:
whatever differs between the two (rip, single flag bits, whole general registers, whole zmm
registers, single memory bytes) is Kraken-undefined and masked. Verdicts:

  agree          both complete, equal on everything
  agree-masked   both complete, equal outside the Kraken-undefined parts (masked nonempty)
  agree-fault    both fault (Kraken: gp_unaligned / nonmem_load / nonmem_store / unimplemented
                 for an AVX access outside data memory; the CPU: a signal at the instruction)
  SOUND-fault    Kraken completes, the CPU faults at the instruction
  SOUND-diff     both complete and differ outside the masked parts (`diff` lists where)
  COMPL-*        Kraken faults or refuses (`unimplemented`), the CPU completes

`--mutate flag|reg|zmm|mem|rip` changes Kraken's expectation on every case where both complete
(flip CF, unless masked; flip bit 3 of an unmasked general register; flip bit 0 of zmm0's
expected value; flip one expected byte of a changed or unchanged data byte; rip + 1) and reports
how many of them the comparison then catches. `--noop` (results of SK_NOOP=1) counts the cases
where Kraken completes and the CPU, which ran a 2-byte nop instead, still matches."""
import json
import sys
from collections import Counter, OrderedDict

DATA, W4G = 0x10000000, 0xfffff000


def parse_k(s):
    f = s.split("|")
    if f[0] == "fault":
        return {"st": "fault", "why": "|".join(f[1:])}
    zm = {} if f[4] == "-" else dict((int(a), b) for a, b in (x.split("=") for x in f[4].split(",")))
    mm = {} if f[5] == "-" else dict((int(a, 16), int(b, 16)) for a, b in (x.split("=") for x in f[5].split(",")))
    return {"st": "ok", "rip": int(f[1], 16), "fl": int(f[2], 16),
            "g": [int(x, 16) for x in f[3].split(",")], "z": zm, "m": mm}


def parse_cpu(f):
    if f[1] == "fault":
        return {"st": "fault", "sig": f[2], "code": f[3], "addr": f[4], "rip": f[5]}
    zm = {} if f[5] == "-" else dict((int(a), b) for a, b in (x.split("=") for x in f[5].split(",")))
    mm = {} if f[6] == "-" else dict((int(a, 16), int(b, 16)) for a, b in (x.split("=") for x in f[6].split(",")))
    return {"st": "ok", "rip": int(f[2], 16), "fl": int(f[3], 16),
            "g": [int(x, 16) for x in f[4].split(",")], "z": zm, "m": mm, "mx": f[7]}


def masks(k0, k1):
    if k1 is None or k1["st"] != "ok":
        return None
    m = {"rip": k0["rip"] != k1["rip"], "fl": k0["fl"] ^ k1["fl"],
         "g": {i for i in range(16) if k0["g"][i] != k1["g"][i]},
         "z": {k for k in set(k0["z"]) | set(k1["z"]) if k0["z"].get(k) != k1["z"].get(k)},
         "m": {a for a in set(k0["m"]) | set(k1["m"]) if k0["m"].get(a) != k1["m"].get(a)}}
    return m


def empty_mask(m):
    return not (m["rip"] or m["fl"] or m["g"] or m["z"] or m["m"])


def compare(k, c, m, start_g):
    """Differences between Kraken's `k` and the CPU's `c` outside mask `m`."""
    d = []
    if not m["rip"] and k["rip"] != c["rip"]:
        d.append(f"rip k={k['rip']:x} c={c['rip']:x}")
    if (k["fl"] ^ c["fl"]) & ~m["fl"] & 0xcd5:
        d.append(f"flags k={k['fl']:x} c={c['fl']:x} mask={m['fl']:x}")
    for i in range(16):
        if i not in m["g"] and k["g"][i] != c["g"][i]:
            d.append(f"gpr{i} k={k['g'][i]:x} c={c['g'][i]:x}")
    for z in sorted(set(k["z"]) | set(c["z"])):
        if z not in m["z"] and k["z"].get(z) != c["z"].get(z):
            d.append(f"zmm{z}")
    for a in sorted(set(k["m"]) | set(c["m"])):
        if a not in m["m"] and k["m"].get(a) != c["m"].get(a):
            d.append(f"mem{a:x}")
    return d


def mutate(k, m, kind):
    k = json.loads(json.dumps(k))
    k["z"] = {int(a): b for a, b in k["z"].items()}
    k["m"] = {int(a): b for a, b in k["m"].items()}
    if kind == "flag":
        if m["fl"] & 1:
            return None
        k["fl"] ^= 1
    elif kind == "rip":
        if m["rip"]:
            return None
        k["rip"] += 1
    elif kind == "reg":
        i = next((i for i in range(16) if i not in m["g"]), None)
        if i is None:
            return None
        k["g"][i] ^= 8
    elif kind == "zmm":
        if 0 in m["z"]:
            return None
        if 0 in k["z"]:
            v = int(k["z"][0], 16) ^ 1
            k["z"][0] = f"{v:0128x}"
        else:
            k["z"][0] = "5a" * 64  # expect zmm0 changed (to a value no case produces)
    elif kind == "mem":
        a = next(iter(k["m"]), DATA + 0x1001)
        if a in m["m"]:
            return None
        # a changed byte expected one higher, or an unchanged byte expected written with its
        # complement's low bit flipped... simply: expected to hold a different value than the CPU's
        k["m"][a] = (k["m"][a] + 1) & 0xff if a in k["m"] else 0xa5
    return k


def known(shape, v, cls):
    """The triaged class of a disagreement (SUMMARY.md), by shape."""
    fam = shape.split(".")[0]
    w = shape.split(".")[1]
    if fam in ("vmovIn8", "vmovIn16", "vmovOut8", "vmovOut16") or (fam == "setcc" and w != "W8"):
        return "PRINTER (shape outside the parser's image; the printer drops the width)"
    if fam.startswith("sha256") and v == "COMPL-align":
        return "AMD-vs-Intel I-130 (misaligned SHA operand completes on AMD)"
    if fam in ("vmovdqu32", "vmovups") and w == "W512" and ".mr.a32" in shape and v == "SOUND-fault" \
            and cls == "w4g":
        return "I-300 (512-bit store at address size 32 crossing 2^32: this CPU wraps the upper half)"
    return "UNTRIAGED"


def main():
    args = sys.argv[1:]
    cases_f, res_f = args[0], args[1]
    jout = args[args.index("--jsonl") + 1] if "--jsonl" in args else None
    mkind = args[args.index("--mutate") + 1] if "--mutate" in args else None
    noop = "--noop" in args
    cases = {}
    for line in open(cases_f):
        f = line.rstrip("\n").split("\t")
        if len(f) >= 12:
            cases[f[0]] = f
    stats = OrderedDict()
    tot = Counter()
    mut = Counter()
    tags = Counter()
    jf = open(jout, "w") if jout else None
    for line in open(res_f):
        r = line.rstrip("\n").split("\t")
        name = r[0]
        base = name.split("~")[0]
        src = name.split("~")[1] if "~" in name else "enc"
        cf = cases.get(base)
        if cf is None:
            tot["no-case"] += 1
            continue
        shape, cls = cf[1], cf[2]
        k0 = parse_k(cf[10])
        k1 = k0 if cf[11] == "=" else parse_k(cf[11])
        c = parse_cpu(r)
        undef = cf[11] != "="
        diff = []
        if k0["st"] == "ok" and k1["st"] != "ok" or k0["st"] != "ok" and k1["st"] == "ok":
            # an undefined choice decides between completing and faulting: compare with the
            # completing run, every part masked but rip
            ko = k0 if k0["st"] == "ok" else k1
            v = ("agree-masked" if c["st"] == "ok" and c["rip"] == ko["rip"] else
                 "agree-fault" if c["st"] == "fault" else "SOUND-diff")
        elif k0["st"] == "fault":
            why = k0["why"]
            if c["st"] == "fault":
                v = "agree-fault"
            elif why.startswith("unimplemented") and "nonmem" not in why:
                v = "COMPL-unimpl"
            elif why.startswith("gp_unaligned"):
                v = "COMPL-align"
            else:
                v = "COMPL-nonmem"
        else:
            if c["st"] == "fault":
                v = "SOUND-fault"
            else:
                m = masks(k0, k1)
                diff = compare(k0, c, m, None)
                v = ("agree" if empty_mask(m) else "agree-masked") if not diff else "SOUND-diff"
                if mkind and not diff:
                    km = mutate(k0, m, mkind)
                    if km is None:
                        mut["n/a"] += 1
                    else:
                        caught = bool(compare(km, c, m, None))
                        mut["caught" if caught else "MISSED"] += 1
                if noop:
                    mut["noop-match" if not diff else "noop-differ"] += 1
        if not v.startswith("agree"):
            tags[known(shape, v, cls) + " / " + v] += 1
        st = stats.setdefault(shape, Counter())
        st[v] += 1
        tot[v] += 1
        if jf:
            row = {"name": name, "shape": shape, "cls": cls, "src": src, "verdict": v,
                   "undef": undef}
            if not v.startswith("agree"):
                row.update({"bytes": cf[3], "kraken": cf[10], "kraken1": cf[11],
                            "cpu": "\t".join(r[1:]), "diff": diff})
            jf.write(json.dumps(row) + "\n")
        if v.startswith("SOUND") or v.startswith("COMPL"):
            if tot[v] <= 30 and not mkind and not noop:
                print(f"{v}\t{name}\t{cls}\t{'; '.join(diff[:6])}\tK={cf[10][:200]}\tC={' '.join(r[1:7])[:200]}")
    if mkind or noop:
        print(f"# mutate={mkind} noop={noop}: " + ", ".join(f"{a} {b}" for a, b in sorted(mut.items())))
        return
    print("# per shape: verdict counts")
    for sh, st in stats.items():
        print(sh + "\t" + ", ".join(f"{a} {b}" for a, b in sorted(st.items())))
    print("TOTAL\t" + ", ".join(f"{a} {b}" for a, b in sorted(tot.items())))
    print("# disagreements by triaged class")
    for t, n in sorted(tags.items()):
        print(f"CLASS\t{n}\t{t}")


if __name__ == "__main__":
    main()
