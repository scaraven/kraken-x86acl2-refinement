#!/usr/bin/env python3
"""Map every G-enc case that neither agrees nor is rejected by both sides to a cause.

Usage: causes.py WORKDIR/out      (reads out/classes.tsv and out/cases.json, written by
                                   `genc check` and `genc gen`; WORKDIR/outx for mode x)

Each row of classes.tsv is (variant, case id, class [tags], detail). The rules below look at
the class, the tags, the variant, the case's texts and the assembler message, and name one
cause. A row no rule matches is reported as UNMAPPED (the run prints them; there should be
none). There is no "encoder bug" cause: where a rule could otherwise hide one, it checks the
bytes or the text (F4: enc = 67 ++ asm; aw32rip: a (%rip) operand; data #290: a printed `.` and
a value off by a non-zero multiple of the width), so a wrong encoding is left UNMAPPED.
Output: one table of counts per (cause, variant), then the unmapped rows.
"""
import collections, json, re, sys

OUT = sys.argv[1]
cases = {c["id"]: c for c in json.load(open(f"{OUT}/cases.json"))}

# Short names; doc/evidence/genc.md explains each.
CAUSES = {
    "P290": "printer bug #290 (`after` printed as `.`)",
    "P291": "printer bug #291 (nested right operand, AT&T)",
    "P55": "printer bug §5.5 (AT&T `nop n`)",
    "F1": "printer bug F1 (Intel drops 16-bit width of push imm)",
    "F3rip": "printer bug F3 (rip disp outside the parser's shape)",
    "F3rel": "printer bug F3 (`rel` target that is not a label)",
    "F4": "printer bug F4 (aw32 lost: no register, or rip)",
    "F5": "printer bug F5 (Intel symbolic shift count without OFFSET)",
    "slot": "printer: GOT slot outside @GOTPCREL has no spelling",
    "width": "printer: `.Nbyte` for N not in {1,2,4,8} (GNU/LLVM have no such directive)",
    "spell": "printer spelling not assemblable (meaning kept): a prefix sums two labels",
    "llvmIntel": "LLVM Intel parser rejects Kraken's expression spelling (label differences, `.`)",
    "negimm8": "assembler difference: GNU rejects a negative 8-bit count/offset",
    "nops0": "assembler difference: LLVM rejects `.nops 0`",
    "reloc32": "linker: R_X86_64_32 (unsigned) for a signed imm32/data value",
    "relocAw32": "assembler/linker: aw32 disp outside 32 bits refused (Kraken: modulo 2^32)",
    "asmForm": "assembler fixes imm32 for a symbolic `movq $e, %r` and rejects the 64-bit value",
    "trunc": "out of scope: oversized value, assembler truncates (F2)",
    "truncTag": "out of scope: oversized value the AST tag misses (labels cancel), F2",
    "dataBig": "data value too large for its width: assembler rejects",
    "isaWidth": "out of scope: width the ISA lacks",
    "aw32rip": "out of scope: aw32 rip-relative not covered by encode",
    "evex": "out of scope (mode x): vector register 16-31, the assembler emits EVEX (62 ...)",
}


def byte_pair(detail, second):
    """(assembler bytes, encoder/expected bytes) from a detail `asm [..] enc [..]`, else None."""
    m = re.match(r"^asm \[([0-9a-f ]*)\] " + second + r" \[([0-9a-f ]*)\]", detail)
    return (m.group(1).split(), m.group(2).split()) if m else None


def only_prefix_lost(detail):
    """F4's fact: `enc` is the assembler's bytes with the 0x67 address-size prefix in front."""
    p = byte_pair(detail, "enc")
    return p is not None and p[1] == ["67"] + p[0]


DOT = re.compile(r"(?<![\w.$])\.(?![\w.])")


def dot_shift(text, detail):
    """#290's fact for a data word of n bytes: the printed text uses `.`, and the assembled value
    differs from the expected one by a non-zero multiple of n (`.` is the word's start, `after`
    its end, under the convention that the word spans [addr, addr+n))."""
    p = byte_pair(detail, "expected")
    if p is None or not DOT.search(text) or len(p[0]) != len(p[1]):
        return False
    n = len(p[0])
    le = lambda bs: int("".join(reversed(bs)), 16)
    d = (le(p[0]) - le(p[1])) % (1 << (8 * n))
    return d != 0 and d % n == 0


def cause(variant, cid, key, detail):
    data = variant.startswith("data ")
    v = variant.split()[-1]
    asm, printer = v.split("_")
    m = re.match(r"^(\S+) \[(.*)\]$", key)
    cat, tags = (m.group(1), [t for t in m.group(2).split(", ") if t]) if m else (key, [])
    t = set(tags)
    msg = detail
    if data:
        if cat.startswith("printer") or cat == "disagree":
            text = cases[cid]["att" if printer == "att" else "intel"]
            if "after(#290)" in t and (cat == "printer(rejected)" or dot_shift(text, msg)):
                return "P290"
            if "nested(#291)" in t and printer == "att":
                return "P291"
            if cat == "printer(rejected)" and ("invalid operands" in msg or
                    "relocatable expression" in msg or "too complex" in msg):
                return "spell"
            return None
        if cat == "asm-rejects":
            if "width" in t:
                return "width"
            if "slot" in t:
                return "slot"
            if "value-oversize" in t:
                return "dataBig"
            if "invalid operands" in msg or "relocatable expression" in msg:
                return "spell"
            if "relocation overflows" in msg:
                return "reloc32"
            if "R_X86_64_32 against" in msg:
                return "reloc32"
        return None
    # instructions
    shift = re.match(r"^(shl|shr|sar|rol|ror|rcl|rcr|shld|shrd) ", cases[cid]["intel"])
    if printer == "intel" and shift and asm == "gnu" and cat == "printer(rejected)" and (
            "operand size mismatch" in msg):
        return "F5"
    llvm_intel = asm == "llvm" and printer == "intel" and (
        "unexpected token" in msg or "more than one symbol" in msg or "unknown token" in msg)
    if cat in ("printer", "printer(rejected)"):
        if "after(#290)" in t:
            return "P290"
        if "nested(#291)" in t and printer == "att":
            return "P291"
        if "nop-n(§5.5)" in t:
            return "P55"
        if llvm_intel:
            return "llvmIntel"
        if "rel-noncanonical" in t:
            return "F3rel"
        if "rip-noncanonical" in t:
            return "F3rip"
        if "aw32" in t:
            return "F4"
        if printer == "intel" and cat == "printer" and cases[cid]["att"].startswith("pushw"):
            return "F1"
        if cat == "printer(rejected)" and (
                "invalid operands" in msg or "relocatable expression" in msg):
            return "spell"
        return None
    if cat == "disagree":
        if "rip-noncanonical" in t:
            return "F3rip"
        if "aw32" in t and only_prefix_lost(msg):
            return "F4"
        return None
    if cat == "asm-rejects":
        if llvm_intel:
            return "llvmIntel"
        if "relocation truncated" in msg or "relocation overflows" in msg:
            return "relocAw32" if "aw32" in t else "reloc32"
        if {"aw32", "disp-oversize"} <= t and asm == "gnu" and "operand type mismatch" in msg:
            return "relocAw32"
        if "too large for field of 4 bytes" in msg:
            if "aw32" in t:
                return "relocAw32"
            if cases[cid]["att"].startswith("movq $"):
                return "asmForm"
        if "nop-n(§5.5)" in t and "ambiguous" in msg:
            return "P55"
        if "invalid operands" in msg or "relocatable expression" in msg:
            return "spell"
        if "rip-noncanonical" in t:
            return "F3rip"
        if "slot-noncanonical" in t:
            return "slot"
        if "non-positive size" in msg:
            return "nops0"
        if asm == "gnu" and "operand type mismatch" in msg and re.search(
                r"\$-|\$\(?-", cases[cid]["att"]):
            return "negimm8"
        return None
    if cat == "enc-none,asm-accepts":
        if t & {"setcc-width", "movx-width", "push-width"}:
            return "isaWidth"
        if t & {"imm-oversize", "disp-oversize", "pad>255"}:
            return "trunc"
        if "aw32" in t and "(%rip)" in cases[cid]["att"]:
            return "aw32rip"
        if re.search(r"%[xyz]mm(1[6-9]|2[0-9]|3[01])\b", cases[cid]["att"]) and (
                re.match(r"^asm \[(67 )?62 ", msg)):
            return "evex"
        if printer == "intel" and shift:
            return "F5"
        return "truncTag" if t <= {"after(#290)", "nested(#291)"} else None
    return None


counts = collections.Counter()
variants = []
unmapped = []
for line in open(f"{OUT}/classes.tsv"):
    if not line.strip():
        continue
    variant, cid, key, detail = (line.rstrip("\n").split("\t") + [""])[:4]
    if variant not in variants:
        variants.append(variant)
    c = cause(variant, int(cid), key, detail)
    if c is None:
        unmapped.append(line.rstrip("\n")[:400])
        c = "UNMAPPED"
    counts[(c, variant)] += 1

names = list(CAUSES) + ["UNMAPPED"]
print("cause | " + " | ".join(variants))
for n in names:
    row = [counts[(n, v)] for v in variants]
    if any(row):
        print(f"{n} | " + " | ".join(str(x) for x in row))
print(f"unmapped rows: {len(unmapped)}")
for u in unmapped:
    print("  " + u)
print()
for n in names[:-1]:
    print(f"{n}: {CAUSES[n]}")
