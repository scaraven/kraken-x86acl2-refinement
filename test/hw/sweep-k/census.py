#!/usr/bin/env python3
"""Sweep K census helpers.

  python3 -I census.py skip CENSUS.tsv CENSUS.asm > skip.txt
      shapes none of whose representatives has bytes (no encoder bytes, and neither GNU as nor
      LLVM MC accepts the printer's text)
"""
import sys
from collections import OrderedDict


def is_apx(h):
    """EVEX map 4 (APX), as in mkinput.py: not run on this CPU."""
    b = bytes.fromhex(h)
    i = 0
    while i < len(b) and b[i] in (0x66, 0x67, 0xf2, 0xf3):
        i += 1
    return i + 1 < len(b) and b[i] == 0x62 and (b[i + 1] & 7) == 4


def load(census, asmf):
    asm = {}
    for l in open(asmf):
        t, g, ll, v = l.rstrip("\n").split("\t")
        hx = [h for h in (g, ll) if h != "-"]
        asm[t] = "apx" if hx and all(is_apx(h) for h in hx) else v
    sh = OrderedDict()
    for l in open(census):
        f = l.rstrip("\n").split("\t")
        src = "enc" if f[6] == "enc" else "att-" + asm.get(f[7], "none")
        sh.setdefault(f[0], {"f": f, "src": []})["src"].append(src)
    return sh


# Shapes whose only bytes come from the printer and are not the shape's instruction (outside the
# parser's image; triaged in SUMMARY.md): the printer drops the width.
PRINTER_ARTEFACT = {
    "setcc": lambda w, k: w != "W8" and "m" in k,
    "vmovIn8": lambda w, k: True, "vmovIn16": lambda w, k: True,
    "vmovOut8": lambda w, k: True, "vmovOut16": lambda w, k: True,
}


def md(census, asmf, checkout):
    sh = load(census, asmf)
    res = {}
    for l in open(checkout):
        f = l.rstrip("\n").split("\t")
        if len(f) == 2 and not l.startswith(("#", "TOTAL", "SOUND", "COMPL")):
            c = {}
            for x in f[1].split(", "):
                a, b = x.rsplit(" ", 1)
                c[a] = int(b)
            res[f[0]] = c
    rows = []
    tot = {"shapes": 0, "prev": 0, "new": 0, "nobytes": 0, "printer": 0, "kraken-refuses": 0,
           "prev-reswept": 0, "vectors": 0}
    for n, v in sh.items():
        f = v["f"]
        fam, w, kinds, aw, bank = f[1], f[2], f[3], f[4], f[5]
        srcs = sorted(set(v["src"]))
        src = "/".join(x.replace("att-", "as:") for x in srcs)
        p = prev(fam, w, kinds, aw, bank)
        r = res.get(n, {})
        nv = sum(r.values())
        tot["shapes"] += 1
        tot["vectors"] += nv
        verd = ", ".join(f"{a} {b}" for a, b in sorted(r.items())) if r else ""
        art = fam in PRINTER_ARTEFACT and PRINTER_ARTEFACT[fam](w, kinds)
        if all(x == "att-none" for x in v["src"]):
            status = "no bytes (no x86 form: encoder none, GNU as and LLVM MC reject)"
            tot["nobytes"] += 1
        elif all(x in ("att-none", "att-apx") for x in v["src"]):
            status = "APX-only bytes (EVEX map 4; this CPU has no APX): not run"
            tot["apx"] = tot.get("apx", 0) + 1
        elif art:
            status = "PRINTER artefact (outside the parser's image; the printer drops the width)"
            tot["printer"] += 1
        elif r and set(r) <= {"agree-fault"} and False:
            status = ""
        elif fam in ("bt", "bts") and w == "W8":
            status = "Kraken refuses (unimplemented)"
            tot["kraken-refuses"] += 1
        elif p:
            status = "checked before; reswept"
            tot["prev"] += 1
            if nv:
                tot["prev-reswept"] += 1
        else:
            status = "NEW: swept here" if nv else "unchecked, no vectors"
            if nv:
                tot["new"] += 1
        rows.append((n, fam, w, kinds, aw, bank, src, p, status, nv, verd))
    out = []
    out.append("| shape | width | kinds | aw | bank | bytes | previously checked | status | vectors | verdicts |")
    out.append("|---|---|---|---|---|---|---|---|---|---|")
    for (n, fam, w, kinds, aw, bank, src, p, status, nv, verd) in rows:
        out.append(f"| `{n}` | {w} | {kinds} | {aw} | {bank} | {src} | {p} | {status} | {nv} | {verd} |")
    return tot, out


def main():
    if sys.argv[1] == "md":
        tot, out = md(sys.argv[2], sys.argv[3], sys.argv[4])
        print("TOTALS " + " ".join(f"{a}={b}" for a, b in tot.items()))
        print("\n".join(out))
        return
    if sys.argv[1] == "skip":
        sh = load(sys.argv[2], sys.argv[3])
        for n, v in sh.items():
            if all(x == "att-none" for x in v["src"]):
                print(n)



# ---------------------------------------------------------------------------------------------
# Previous hardware coverage (test/hw/README.md, README.md "Round 1-4"): a shape counts as
# checked when one of these directories ran vectors for its constructor, width, operand kinds,
# address size and register bank (the counts are the directory's whole vector count, as its
# README row gives it). Address size 32 is listed only where a stage ran it.

PREV_GPR = {
    # family: list of (widths, kinds, address sizes, citation)
    "alu": [("W32 W64", "rr ri", "-", "results/ (lockstep, 42,525), e1/ (151)"),
            ("W8 W16", "rr", "-", "narrow/ (44)"), ("W8 W16", "ri", "-", "narrowri/ (43), s6/hint (1,014)"),
            ("W8 W16 W32 W64", "rm mr mi", "a64 a32", "s4/ (1,532), t5/ (2,700)")],
    "mov": [("W32 W64", "rr ri rm mr mi", "a64", "results/ (42,525), s2/ (35), s7/ (468)"),
            ("W32 W64", "rm mr mi", "a32", "addr32/ (37), s7/ (468)"),
            ("W8 W16", "rr ri rm", "a64 a32", "t3/ (1,070), t3/p2 (72)"),
            ("W8 W16", "mr mi", "a64 a32", "s2/ (35), t3/p3 (51), s7/ (468)")],
    "unary": [("W32 W64", "r", "-", "unary2/ (29), results/"), ("W8 W16", "r", "-", "narrow/ (44)"),
              ("W8 W16 W32 W64", "m", "a64 a32", "s4/ (1,532), t5/ (2,700)")],
    "mul": [("W32 W64", "r", "-", "unary2/ (29)"), ("W8 W16", "r", "-", "s6/ (6,779)"),
            ("W32 W64", "m", "a64 a32", "s5/ (58), s7/ (468)"), ("W8 W16", "m", "a64", "t4/ (914)")],
    "imul": [("W32 W64", "rr ri rri", "-", "results/ (42,525), e1/"), ("W16", "rr ri rri", "-", "s6/ (6,779)"),
             ("W32 W64", "rm rmi", "a64 a32", "s5/ (58), s7/ (468)"), ("W16", "rm rmi", "a64", "t4/ (914)")],
    "shift": [("W32 W64", "rc ri", "-", "shift2/ (1,110), results/ sweep"),
              ("W8 W16", "rc ri", "-", "rot816/ (728), s6/ (6,779), r4-P4/"),
              ("W8 W16 W32 W64", "mc mi", "a64 a32", "s4/ (1,532), t5/ (2,700)")],
    "shxd": [("W32 W64", "rc ri", "-", "shift2/ (1,110)"), ("W16", "rc ri", "-", "s6/, t4/ (914)"),
             ("W32 W64", "mc mi", "a64 a32", "s4b/ (432), t5/ (2,700)"), ("W16", "mc mi", "a64 a32", "t4/ (914), t5/")],
    "movx": [("W16 W32 W64", "rr rm", "a64 a32", "extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/")],
    "push": [("W64", "r", "-", "results/ (42,525)"), ("W16", "r", "-", "s6/, t3/"),
             ("W64 W16", "m i", "a64 a32", "r4-P1/ (127)")],
    "pop": [("W64", "r", "-", "results/"), ("W16", "r", "-", "s6/, t3/"), ("W64 W16", "m", "a64 a32", "r4-P1/ (127)")],
    "setcc": [("W8", "r", "-", "results/, t3/"), ("W8", "m", "a64 a32", "t3/p3 (51)")],
    "cmovcc": [("W32 W64", "rr", "-", "e1/ (151)"), ("W16", "rr rm", "a64 a32", "t3/ (1,070), t3/p2"),
               ("W32 W64", "rm", "a64 a32", "s5/ (58), s7/ (468)")],
    "lea": [("W32 W64", "rm", "a64 a32", "results/, addr32/ (37)"), ("W16", "rm", "a64 a32", "s6/, t3/p3")],
    "adcx": [("W32 W64", "rr rm", "a64 a32", "r4-P5/ (768; address size 32 as probes)")],
    "mulx": [("W32 W64", "rrr", "-", "vex/ run_mulx (140)"), ("W32 W64", "rrm", "a64 a32", "s5/mulx (216), s7/vec (200), t2/a32 (800)")],
    "bswap": [("W32 W64", "r", "-", "extmisc/ (54)")],
    "bitcount": [("W16 W32 W64", "rr rm", "a64 a32", "s1/ (359), t5/ (2,700)")],
    "btc": [("W16 W32 W64", "rr ri", "-", "s3/ (58)"), ("W16 W32 W64", "mi", "a64", "t4/ (914)"),
            ("W16 W32 W64", "mr", "a64", "r4-P2/")],
    "xchg": [("W8 W16 W32 W64", "rr mr", "a64 a32", "t1/ (3,697)")],
    "bmi2": [("W32 W64", "rr", "-", "s1/ run_bmi2 (1,040)"), ("W32 W64", "rm", "a64 a32", "t2/vec (640), t2/a32 (800)")],
    "bt": [("W32 W64", "rr ri", "-", "bt/ (19), extmisc/"), ("W16", "rr ri", "-", "t3/ (1,070)")],
    "bts": [("W16 W32 W64", "rr ri", "-", "s3/ (58), extmisc/")],
    "flag": [("W8 W16 W32 W64", "-", "-", "extmisc/ (54)")],
    "jcc": [("W8 W16 W32 W64", "l", "-", "results/ (lockstep programs)")],
    "branch": [("W8 W16 W32 W64", "l", "-", "results/ (lockstep programs)"),
               ("W8 W16 W32 W64", "r m", "a64 a32", "extmisc/ (54), s7/ (468)")],
    "ret": [("W8 W16 W32 W64", "-", "-", "results/ (lockstep programs)")],
    "nop": [("W64", "n1 n2 n3 n9 n12 n15", "-", "extmisc/ (54)")],
    "string": [("W8 W16 W32 W64", "s rep", "a64 a32", "rep/ (181)")],
}
FAM_GPR = {"mov": "mov", "add": "alu", "adc": "alu", "sub": "alu", "sbb": "alu", "and": "alu",
           "or": "alu", "xor": "alu", "cmp": "alu", "test": "alu", "inc": "unary", "dec": "unary",
           "neg": "unary", "not": "unary", "mul": "mul", "imul1": "mul", "imul": "imul",
           "shl": "shift", "shr": "shift", "sar": "shift", "rol": "shift", "ror": "shift",
           "rcl": "shift", "rcr": "shift", "shld": "shxd", "shrd": "shxd", "push": "push",
           "pop": "pop", "setcc": "setcc", "cmovcc": "cmovcc", "lea": "lea", "adcx": "adcx",
           "adox": "adcx", "mulx": "mulx", "bswap": "bswap", "tzcnt": "bitcount",
           "lzcnt": "bitcount", "popcnt": "bitcount", "bsr": "bitcount", "btc": "btc",
           "xchg": "xchg", "rorx": "bmi2", "shlx": "bmi2", "shrx": "bmi2", "sarx": "bmi2",
           "bt": "bt", "bts": "bts", "cld": "flag", "std": "flag", "jcc": "jcc", "jmp": "branch",
           "call": "branch", "ret": "ret", "nop": "nop", "movs": "string", "stos": "string"}

PREV_AVX = {
    # family: list of (widths, kinds, address sizes, banks, citation)
    "legmov": [("W128", "rr", "-", "lo", "sse/ (48)"),
               ("W128", "rm mr", "a64", "lo", "sse/mem (384), s7/vec (200)"), ("W128", "rm mr", "a32", "lo", "t2/a32 (800)")],
    "vexmov": [("W128 W256", "rr", "-", "lo", "vex/ (82)"), ("W128 W256", "rm mr", "a64", "lo", "vex/mem (432), s7/vec (200), r4-P4/ymm"),
               ("W128 W256", "rm mr", "a32", "lo", "t2/a32 (800)")],
    "vexmova": [("W128 W256", "rr rm mr", "a64", "lo", "t2/vec (640)"), ("W128 W256", "rm mr", "a32", "lo", "t2/a32 (800)")],
    "sse2": [("W128", "rr rri", "-", "lo", "sse/arith (104)"), ("W128", "rm rmi", "a64", "lo", "sse/arith mem (144), s7/vec"),
             ("W128", "rm rmi", "a32", "lo", "t2/a32 (800)")],
    "u2leg": [("W128", "rr rri", "-", "lo", "u2/ (26,000)"), ("W128", "rm rmi", "a64", "lo", "r4-P3/ (10,000), u2/align (154)")],
    "vpaddd": [("W128 W256", "rrr", "-", "lo", "vex/ run_padd (56)"), ("W128 W256", "rrm", "a64", "lo", "s5/vpaddd (324), s7/vec"),
               ("W128 W256", "rrm", "a32", "lo", "t2/a32 (800)")],
    "vmovgp": [("W128", "rr", "-", "lo", "u2/ (26,000)"), ("W128", "rm mr", "a64", "lo", "r4-P3/ (10,000)")],
    "vmovq": [("W128", "rr", "-", "lo", "u2/ (26,000)")],
    "vpsrld": [("W128 W256", "rri", "-", "lo", "u2/ (26,000)"), ("W512", "rri", "-", "lo hi", "u2/ (26,000)"),
               ("W128 W256 W512", "rmi", "a64", "lo hi", "r4-P3/ EmitP3I (9,000)")],
    "evex": [("W128 W256 W512", "rr rri rrri", "-", "lo hi", "u2/ (26,000)")],
    "evexmovm": [("W128 W256 W512", "rm mr", "a64", "lo hi", "r4-P3/ EmitP3E (12,000)")],
    "evexim": [("W128 W256 W512", "rmi rrmi", "a64", "lo hi", "r4-P3/ EmitP3I (9,000)")],
    "vzeroupper": [("W128", "-", "-", "-", "vex/ (82)")],
}
FAM_AVX = {"movups": ["legmov"], "movaps": ["legmov"], "movdqu": ["legmov"], "movdqa": ["legmov"],
           "vmovups": ["vexmov"], "vmovdqu": ["vexmov"], "vmovaps": ["vexmova"], "vmovdqa": ["vexmova"],
           "paddd": ["sse2"], "pshufd": ["sse2"], "pshufb": ["u2leg"], "palignr": ["u2leg"],
           "pblendw": ["u2leg"], "sha256rnds2": ["u2leg"], "sha256msg1": ["u2leg"], "sha256msg2": ["u2leg"],
           "vpaddd": ["vpaddd"], "vmovIn32": ["vmovgp"], "vmovIn64": ["vmovgp"], "vmovOut32": ["vmovgp"],
           "vmovOut64": ["vmovgp"], "vmovq": ["vmovq"], "vpsrld": ["vpsrld"],
           "vmovdqu32": ["evex", "evexmovm"], "vmovdqa32": ["evex", "evexmovm"],
           "vprord": ["evex", "evexim"], "vpternlogd": ["evex", "evexim"], "vzeroupper": ["vzeroupper"]}


def prev(fam, w, kinds, aw, bank):
    base = fam
    if fam.startswith("movsx") or fam.startswith("movzx"):
        base = "movx"
        rules = PREV_GPR["movx"]
        return next((c for (ws, ks, ass, c) in rules
                     if w in ws.split() and kinds in ks.split() and (aw == "-" or aw in ass.split())), "")
    if fam in FAM_GPR:
        for (ws, ks, ass, c) in PREV_GPR[FAM_GPR[fam]]:
            if w in ws.split() and kinds in ks.split() and (aw == "-" or aw in ass.split()):
                return c
        return ""
    for f in FAM_AVX.get(fam, []):
        for (ws, ks, ass, bs, c) in PREV_AVX[f]:
            if w in ws.split() and kinds in ks.split() and (aw == "-" or aw in ass.split()) \
                    and (bank == "-" or bank in bs.split()):
                return c
    return ""


if __name__ == "__main__":
    main()
