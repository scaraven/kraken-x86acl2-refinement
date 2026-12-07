#!/usr/bin/env python3
"""Aggregate the per-directive census (Census.lean output) into a forms table.

Usage: census.py RAW.tsv OUTDIR
Writes OUTDIR/forms.tsv (one row per Kraken instruction form) and OUTDIR/summary.txt.

An encoding is described from the chosen candidate's shape (literal bytes and n-byte fields):
legacy prefixes, REX (W/R/X/B shown as present bits), opcode, ModRM mod/reg-or-digit, SIB,
displacement and immediate sizes, branch offset size. The ModRM rm/reg register numbers are
dropped, so `48 8b 44 24 N1` and `4c 8b 4d N1` are both `REX.W 8b /r mod01 [sib] disp8` (the
SIB is shown only where it is present).
"""
import collections
import sys

PREFIXES = {"66", "67", "f2", "f3", "f0"}
# One-byte opcodes without a ModRM byte (in the forms the encoder emits).
NO_MODRM_1 = (
    {f"{x:02x}" for x in range(0x50, 0x60)} | {f"{x:02x}" for x in range(0x70, 0x80)}
    | {f"{x:02x}" for x in range(0xb0, 0xc0)}
    | {"c3", "e8", "e9", "eb", "90", "a4", "a5", "aa", "ab", "fc", "fd", "68", "6a",
       "04", "05", "0c", "0d", "14", "15", "1c", "1d", "24", "25", "2c", "2d", "34", "35",
       "3c", "3d", "a8", "a9"})
NO_MODRM_0F = {f"{x:02x}" for x in range(0x80, 0x90)} | {f"{x:02x}" for x in range(0xc8, 0xd0)}
# Opcodes whose ModRM reg field is an opcode extension (/digit).
DIGIT_1 = {"80", "81", "83", "c0", "c1", "d0", "d1", "d2", "d3", "f6", "f7", "fe", "ff",
           "c6", "c7", "8f"}
DIGIT_0F = {"ba"} | {f"{x:02x}" for x in range(0x90, 0xa0)}  # setcc uses /0


def rex_desc(b):
    v = int(b, 16)
    bits = "".join(c for c, m in (("W", 8), ("R", 4), ("X", 2), ("B", 1)) if v & m)
    return "REX" + ("." + bits if bits else "")


def describe(shape):
    """Encoding descriptor of one candidate shape (a space-separated token list)."""
    if not shape:
        return ""
    t = shape.split()
    out = []
    i = 0
    while i < len(t) and t[i] in PREFIXES:
        out.append(t[i]); i += 1
    if i < len(t) and t[i][0] == "4" and not t[i].startswith("N"):
        out.append(rex_desc(t[i])); i += 1
    if i >= len(t):
        return " ".join(out)
    op = t[i]; i += 1
    if op == "0f":
        op2 = t[i]; i += 1
        if op2 in ("38", "3a"):
            op3 = t[i]; i += 1
            opc = f"0f {op2} {op3}"; modrm = True; digit = False
        else:
            opc = f"0f {op2}"
            modrm = op2 not in NO_MODRM_0F
            digit = op2 in DIGIT_0F
            if op2 in NO_MODRM_0F and 0xc8 <= int(op2, 16) <= 0xcf:
                opc = "0f c8+r"
            if op2 in NO_MODRM_0F and 0x80 <= int(op2, 16) <= 0x8f:
                opc = "0f 8x"
            if 0x90 <= int(op2, 16) <= 0x9f:
                opc = "0f 9x"
            if 0x40 <= int(op2, 16) <= 0x4f:
                opc = "0f 4x"
    else:
        opc = op
        modrm = op not in NO_MODRM_1
        digit = op in DIGIT_1
        v = int(op, 16)
        if 0x50 <= v < 0x58: opc = "50+r"
        elif 0x58 <= v < 0x60: opc = "58+r"
        elif 0xb8 <= v < 0xc0: opc = "b8+r"
        elif 0xb0 <= v < 0xb8: opc = "b0+r"
        elif 0x70 <= v < 0x80: opc = "7x"
    out.append(opc)
    nums = []
    if modrm:
        m = int(t[i], 16); i += 1
        md, reg, rm = m >> 6, (m >> 3) & 7, m & 7
        out.append(f"/{reg}" if digit else "/r")
        out.append(f"mod{md:02b}")
        disp = 0
        if md != 3 and rm == 4:
            sib = int(t[i], 16); i += 1
            out.append("sib" if (sib >> 3) & 7 != 4 else "sib(noidx)")
            if md == 0 and sib & 7 == 5:
                disp = 4; out.append("(nobase)")
        if md == 0 and rm == 5:
            disp = 4; out.append("rip")
        if md == 1: disp = 1
        if md == 2: disp = 4
        rest = t[i:]
        # zero-width fields are checks (disp = 0 under mod 00, shift count = 1)
        rest = [x for x in rest if x != "N0"]
        if disp:
            assert rest and rest[0] == f"N{disp}", (shape, rest)
            out.append(f"disp{8 * disp}"); rest = rest[1:]
        for x in rest:
            out.append(f"imm{8 * int(x[1:])}")
    else:
        rest = [x for x in t[i:] if x != "N0"]
        for x in rest:
            n = int(x[1:])
            if opc in ("7x", "eb", "e8", "e9", "0f 8x"):
                out.append(f"rel{8 * n}")
            else:
                out.append(f"imm{8 * n}")
    return " ".join(out)


# Families: (name, model-lemma pattern) chosen by operation name and operand kinds.
def family(form):
    if form == "label":
        return "label"
    op, rest = form.split(" a", 1)
    parts = form.split(" ")
    opnds = parts[3].split(",") if len(parts) > 3 and parts[0] not in ("rep",) else []
    if form.startswith("rep "):
        return "string"
    kinds = ["mem" if o.startswith("m[") else "imm" if o.startswith("imm") else "reg"
             for o in opnds]
    if op in ("add", "sub", "and", "or", "xor", "cmp", "test", "adc", "sbb"):
        return f"alu {','.join(kinds)}"
    if op == "mov":
        return f"mov {','.join(kinds)}"
    if op.startswith("movzx") or op.startswith("movsx"):
        return f"movx {','.join(kinds)}"
    if op in ("shl", "shr", "sar", "rol", "ror", "rcl", "rcr"):
        cnt = opnds[1]
        return f"shift {'mem' if opnds[0].startswith('m[') else 'reg'},{cnt}"
    if op in ("shld", "shrd"):
        return "shxd"
    if op in ("not", "neg", "inc", "dec"):
        return f"unary {kinds[0]}"
    if op in ("push", "pop"):
        return f"stack {op} {kinds[0]}"
    if op in ("call", "jmp"):
        k = opnds[0]
        return f"branch {op} " + ("rel" if k.startswith("rel") else "reg" if k == "r64" else
                                  "rip-mem" if k.startswith("m[rip") else "mem")
    if op == "jcc":
        return "branch jcc"
    if op == "ret":
        return "branch ret"
    return op


def main():
    raw, outdir = sys.argv[1], sys.argv[2]
    rows = []
    with open(raw) as f:
        hdr = f.readline().rstrip("\n").split("\t")
        for line in f:
            rows.append(dict(zip(hdr, line.rstrip("\n").split("\t"))))
    forms = collections.OrderedDict()
    kinds = collections.Counter(r["kind"] for r in rows)
    nopal = [r for r in rows if r["kind"] == "nopalign"]
    for r in rows:
        if r["kind"] not in ("instr", "nopalign", "nop"):
            continue
        k = r["form"]
        e = forms.setdefault(k, dict(count=0, pilot=0, lib=0, enc=collections.Counter(),
                                     hints=collections.Counter(), all=set(), funcs=set(),
                                     example=r["att"], kind=r["kind"]))
        e["count"] += 1
        e["pilot"] += r["pilot"] == "yes"
        e["lib"] += r.get("lib") == "yes"
        e["hints"][r["hint"]] += 1
        e["funcs"].add(r["func"])
        if r["kind"] == "instr":
            e["enc"][describe(r["shape"])] += 1
            for s in r["allshapes"].split("|"):
                e["all"].add(describe(s))
        else:
            e["enc"][f"{r['size']} pad bytes"] += 1
    fams = collections.Counter()
    with open(f"{outdir}/forms.tsv", "w") as o:
        o.write("form\tfamily\tcount\tin_S_pilot\tin_S_lib7\temitted_encodings\tall_hint_encodings\t"
                "hints_matched\tfunctions\texample\n")
        for k, e in sorted(forms.items(), key=lambda kv: (family(kv[0]), -kv[1]["count"])):
            fam = family(k)
            fams[fam] += e["count"]
            emitted = "; ".join(f"{d} x{n}" for d, n in e["enc"].most_common())
            allenc = "; ".join(sorted(e["all"]))
            hints = ",".join(f"{h}:{n}" for h, n in e["hints"].items())
            pil = "all" if e["pilot"] == e["count"] else "none" if e["pilot"] == 0 else \
                f"{e['pilot']}/{e['count']}"
            lib = "all" if e["lib"] == e["count"] else "none" if e["lib"] == 0 else \
                f"{e['lib']}/{e['count']}"
            o.write(f"{k}\t{fam}\t{e['count']}\t{pil}\t{lib}\t{emitted}\t{allenc}\t{hints}\t"
                    f"{len(e['funcs'])}\t{e['example']}\n")
    ninstr = sum(e["count"] for e in forms.values())
    npilot = sum(e["pilot"] for e in forms.values())
    nlib = sum(e["lib"] for e in forms.values())
    with open(f"{outdir}/summary.txt", "w") as o:
        o.write(f"directives: {len(rows)}; by kind: {dict(kinds)}\n")
        o.write(f".instr directives (incl. nopalign): {ninstr}; in S_pilot: {npilot}; "
                f"in S_lib7: {nlib}\n")
        o.write(f"distinct forms: {len(forms)} (instruction forms "
                f"{sum(1 for e in forms.values() if e['kind'] == 'instr')})\n")
        o.write(f"nopalign: {len(nopal)}; non-empty: {sum(1 for r in nopal if r['size'] != '0')}"
                f"; sizes: {sorted(int(r['size']) for r in nopal)}\n")
        o.write("hints matched: " + str(dict(collections.Counter(r["hint"] for r in rows
                                                               if r["hint"]))) + "\n")
        o.write("families (instructions):\n")
        for fam, n in sorted(fams.items(), key=lambda kv: -kv[1]):
            nf = sum(1 for k in forms if family(k) == fam)
            o.write(f"  {fam}\t{n}\t({nf} forms)\n")


if __name__ == "__main__":
    main()
