#!/usr/bin/env python3
"""Gate G-parse classifier.

  classify.py select OUT     writes OUT/sem.in: the rows that need a semantic run
  classify.py report OUT     reads OUT/rows.tsv, OUT/kinds.tsv, OUT/rules.tsv, OUT/cases.jsonl and
                             (if present) OUT/sem.jsonl; prints the report and writes
                             OUT/classes.tsv (one line per row that is not `agree`)

Every (case, assembler) row gets exactly one class by the fixed rules of `classify` below. A row
no rule explains is `UNMAPPED`, and a row whose bytes contradict the parse is `DISAGREE` (the
known ones are named after their issue: `DISAGREE:P1`). Where Enc produces bytes for the parse of
the line or of its canon and they differ from the assembler's, only the byte-checked named
differences (`evex_vs_vex`, `moffs_same`, the `nop N` form) let a row out of `DISAGREE`. The
classes without a check on bytes or on execution are listed by `UNCHECKED` (the report's
`checked` column and group table say which rows they cover).
"""
import json
import os
import re
import sys
from collections import Counter, OrderedDict, defaultdict

F = ["id", "asm", "tst", "aok", "abytes", "mT", "encD", "anyT", "word", "cst", "mC", "encC",
     "kst", "keq", "ceq", "encK", "addr", "msg", "warn", "tshow"]
ASMS = ("gnu", "llvm")


def load_rows(out):
    rows = defaultdict(dict)
    for l in open(os.path.join(out, "rows.tsv")):
        f = l.rstrip("\n").split("\t")
        r = dict(zip(F, f))
        rows[int(r["id"])][r["asm"]] = r
    return rows


def load_cases(out):
    cs = {}
    for l in open(os.path.join(out, "cases.jsonl")):
        if l.strip():
            d = json.loads(l)
            cs[d["id"]] = d
    return cs


def tagged(c, *prefixes):
    return any(t.startswith(p) for t in c.get("tags", []) for p in prefixes)


def leading_zero(c):
    return tagged(c, "num:octal(", "num:bad-octal")


NOP_RE = re.compile(r"Operation\.nop (\d+)\)")


def nop_n(r):
    m = NOP_RE.search(r["tshow"])
    return int(m.group(1)) if m and "Directive.instr" in r["tshow"] and r["tshow"].count("Directive.") == 1 else None


def le32(v):
    return (v & 0xffffffff).to_bytes(4, "little").hex()


ALIGN_RE = re.compile(r"^\s*\.(b?align|p2align)\s+([^,]+),\s*([^,#]+?)\s*(?:#.*)?$")
PUSH_RE = re.compile(r"^\s*pushq?\s+\$(\S+)\s*$")
ALIGN_AST = re.compile(r"Operation\.nopalign (\d+) (?:none|\(some (\d+)\))")
PUSH_AST = re.compile(r"Operation\.push \(Operand\.imm \(ConstExpr\.int64 \(?(-?\d+)\)?\)\)")


def align_nf(text):
    """(N, F) of a `.align N, F` text (None otherwise)."""
    m = ALIGN_RE.match(text or "")
    return (int(m.group(2), 0), int(m.group(3), 0)) if m else None


def align_bytes(text):
    """The alignment in bytes of a `.align N, F` text (`.p2align`: 2^N)."""
    m = ALIGN_RE.match(text or "")
    n = int(m.group(2), 0)
    return 1 << n if m.group(1) == "p2align" else n


def align_fill(c):
    """The fill byte value of a `.align N, F` line, read from the canon (None otherwise)."""
    nf = align_nf(c["canon"])
    return nf[1] if nf else None


def apx_map4(b):
    """EVEX prefix whose map field is 4 (the APX promoted-legacy map, absent on the test CPU)."""
    while b[:2] in ("66", "67"):
        b = b[2:]
    return len(b) >= 4 and b[:2] == "62" and int(b[2:4], 16) & 7 == 4


def truncated(c, r):
    """A line whose canon Enc refuses and whose bytes are the assembler's truncation of the canon's
    value: (class, check, the canon's values), or None."""
    nf = align_nf(c["canon"])
    if nf is not None and nf[1] > 0xff and r["addr"].isdigit():
        # the fill: (F & 0xff) repeated up to the next multiple of N from the line's address
        pad = -int(r["addr"]) % align_bytes(c["canon"])
        if r["abytes"] == ("empty" if pad == 0 else f"{nf[1] & 0xff:02x}" * pad):
            return "`.align N, F` with F > 255: the assembler keeps F's low byte; Enc refuses", \
                "bytes = (F & 0xff) * (-addr mod N); Enc(default hint) = none", ("align", nf)
    m = PUSH_RE.match(c["canon"] or "")
    if m and r["asm"] == "llvm":
        v = int(m.group(1), 0)
        if not -2**31 <= v < 2**31 and r["abytes"] == "6668" + (v & 0xffff).to_bytes(2, "little").hex():
            return "LLVM MC encodes `push $imm` beyond imm32 as `pushw` (truncated); Enc refuses", \
                "bytes = 66 68 le16(imm)", ("push", v)
    return None


def ast_vals(ast, kind):
    """The values of Kraken's AST that `truncated` compares: (N, F) of `nopalign`, or push's imm."""
    if kind == "align":
        m = ALIGN_AST.search(ast)
        return (int(m.group(1)), int(m.group(2)) if m.group(2) else None) if m else None
    m = PUSH_AST.search(ast)
    return int(m.group(1)) if m else None


def refused_named(c, r, ast=None):
    """The truncation classes, for a row whose canon Enc refuses. `ast`: Kraken's AST of the line
    (when Kraken accepts it), which must hold the canon's values; None when Kraken rejects the
    line (the canon itself is then what was parsed)."""
    t = truncated(c, r)
    if t is None:
        return None
    cl, chk, (kind, vals) = t
    if ast is None:
        return cl, chk + "; Kraken rejects the line, its parse of the canon is not compared"
    if ast_vals(ast, kind) == vals:
        return cl, chk + "; Kraken's AST holds the canon's values"
    return None


def msg_kind(msg):
    """An assembler or linker message with its numbers, names and paths blanked: the reason."""
    m = re.sub(r"`[^']*'|'[^']*'", "X", msg.split(";")[0].replace("can't", "cannot"))
    m = re.sub(r"0x[0-9a-fA-F]+|\d+", "N", m)
    m = re.sub(r" in \S+$| at \S+$", "", m)
    return m[:90]


def moffs_same(abytes, enc):
    """The assembler's bytes are `mov` moffs (A0-A3, 8-byte address) and Enc's (default hint) the
    ModRM form of the same move (88-8B, ModRM mod 00 rm 100 reg 000, SIB 25, disp32) at the same
    address, with the same 66 and REX.W prefixes; the bytes after the move (a second statement
    of the line) are equal."""
    def split(b):
        pre = ""
        while b[:2] == "66" or (b[:1] == "4" and len(b) > 2):
            pre += b[:2]
            b = b[2:]
        return pre, b
    pa, a = split(abytes)
    pe, e = split(enc)
    if pa != pe or len(a) < 18 or len(e) < 14 or a[:2] not in ("a0", "a1", "a2", "a3") or a[18:] != e[14:]:
        return False
    op = {"a0": "8a", "a1": "8b", "a2": "88", "a3": "89"}[a[:2]]
    addr = int.from_bytes(bytes.fromhex(a[2:18]), "little")
    disp = int.from_bytes(bytes.fromhex(e[6:14]), "little", signed=True) % 2**64
    return e[:6] == op + "0425" and addr == disp


def evex_vs_vex(abytes, enc):
    """The assembler's bytes are EVEX and Enc's (default hint) are VEX, after legacy prefixes."""
    def lead(b):
        while b[:2] in ("66", "67", "f2", "f3"):
            b = b[2:]
        return b[:2]
    return lead(abytes) == "62" and lead(enc) in ("c4", "c5")


NOP_CANON = re.compile(r"^\s*nop\s+(\d+)\s*(?:;|$)")


def canon_named(c, r):
    """For a row whose canon Enc encodes to bytes other than the assembler's (Kraken rejects the
    line): the byte-checked named difference, as (class, check), ("cpu", why) when only a CPU run
    may decide it (an EVEX-only mnemonic read as VEX), or None (then the row is DISAGREE)."""
    ab, ec = r["abytes"], ("" if r["encC"] == "empty" else r["encC"])
    if moffs_same(ab, ec):
        return "kraken-rejects, canon: `movabs` with an address: the assembler uses the moffs form " \
            "(A0-A3), Enc the ModRM form", "bytes: same prefixes, register and address; " \
            "Enc(canon) = 88-8B /r with SIB 25, disp32"
    m = NOP_CANON.match(c["canon"] or "")
    if m and r["asm"] == "gnu":
        n = int(m.group(1))
        if ab == "0f1f0425" + le32(n) + ec[2 * n:]:
            return "kraken-rejects, canon: P3: GNU as reads `nop N` as `nopl N` (DESIGN §5.5)", \
                "bytes = 0f 1f 04 25 le32(N) ++ Enc(rest of the canon)"
    why = reason(c, r, "C")
    if why.startswith("EVEX mnemonic") and evex_vs_vex(ab, ec):
        return "cpu", why
    return None


def needs_sem(c, r):
    """The parsed texts ("T" = the line, "C" = its canon) whose run on the CPU decides the row:
    rows whose bytes Enc does not produce, other than the byte-checked named classes."""
    if r["aok"] != "1":
        return []
    if r["tst"] == "ok":
        if r["mT"] != "-":
            return []
        if leading_zero(c) and c.get("kcanon") and r["keq"] == "1" and r["mC"] != "-":
            return []
        if nop_n(r) is not None and r["asm"] == "gnu":
            return []
        if align_fill(c) is not None:
            return []
        if leading_zero(c) and r["cst"] == "ok":
            # Enc refuses both readings: run the line and the assembler's reading
            return ["T", "C"]
        return ["T"]
    if r["cst"] == "ok" and r["mC"] == "-":
        if r["encC"] == "none" and not refused_named(c, r):
            return ["C"]
        if r["encC"] != "none" and (canon_named(c, r) or ("",))[0] == "cpu":
            return ["C"]
    return []


def reason(c, r, src):
    """The named reason why Enc does not produce the assembler's bytes."""
    text = (c["text"] if src == "T" else c["canon"]).lower()
    ast = r["tshow"]
    if re.search(r"\b(addps|subps)\b", text):
        return "addps/subps (no Enc arm)"
    if tagged(c, "imm:oversize"):
        return "imm-oversize (F2)"
    if re.search(r"%[xyz]mm(1[6-9]|2\d|3[01])\b", text):
        return "vector register 16-31"
    if "%zmm" in text:
        return "zmm"
    if re.search(r"\bvmov(dqu(8|16|64)|dqa64)\b", text):
        return "EVEX mnemonic (vmovdqu8/16/64, vmovdqa64)"
    if re.search(r"\bmovabs", text):
        return "movabs moffs"
    if re.search(r"\bsha256", text):
        return "sha256"
    canon = (c["canon"] or "").lower()
    if any(not -2**31 <= int(v) < 2**31 for v in re.findall(r"-?\b\d+\b", canon)) or \
            re.search(r"^\s*(s[ah][lr]|ro[lr]|rc[lr])\w*\s+\$(\d+)", canon) and \
            int(re.search(r"\$(\d+)", canon).group(1)) > 0xff:
        return "value out of its field's range (F2)"
    return "other"


def complete(v):
    """At least one of the 3 runs completed on both sides and agreed; the others agree too (a
    run where both fault compares no operand)."""
    return all(x.startswith("agree") for x in v) and any(x in ("agree", "agree-masked") for x in v)


def all_fault(v):
    return all(x.startswith("agree-fault") for x in v)


def apx_sigill(r, v):
    """GNU's bytes are EVEX map 4 and the CPU raised SIGILL on every run."""
    return apx_map4(r["abytes"]) and v and v[0] != "skip" and all(x.endswith("fault:4") for x in v)


# Kraken accepts the line, Enc refuses it under every hint and the assembler rejects it: the fixed
# list of reasons. Each is a predicate on Kraken's AST (and, for the vector width, the mnemonic)
# with the assembler and linker messages (`msg_kind`) that reason may give. A row that matches no
# (reason, message) pair is UNMAPPED.
def _ints(pat, s):
    return [int(x) for x in re.findall(pat, s)]


def _opw(a):
    m = re.search(r"Instr\.regular \(Width\.W\d+\) \(Width\.W(\d+)\)", a)
    return int(m.group(1)) if m else None


IMM_RANGE = {8: (-128, 255), 16: (-2 ** 15, 2 ** 16 - 1), 32: (-2 ** 31, 2 ** 32 - 1),
             64: (-2 ** 31, 2 ** 31 - 1)}


def _imm_out(a, t):
    w = _opw(a)
    lo, hi = IMM_RANGE.get(w, (None, None))
    if lo is not None and any(not lo <= v <= hi for v in _ints(r"Operand\.imm \(ConstExpr\.int64 \(?(-?\d+)", a)):
        return True
    if any(not -128 <= v <= 255 for v in _ints(r"ShiftCountExpr\.imm8 \(ConstExpr\.int64 \(?(-?\d+)", a)):
        return True
    if a.startswith("[Kraken.Directive.instr (Instr.avx") or "Operation.rorx" in a:
        # the trailing imm8 of a vector or rorx instruction
        tail = re.sub(r"disp := ConstExpr\.int64 \(?-?\d+\)?", "", a)
        return any(not -128 <= v <= 255 for v in _ints(r"\(ConstExpr\.int64 \(?(-?\d+)\)?\)", tail))
    return False


def _mnem(t):
    m = re.match(r"\s*([A-Za-z0-9]+)", t)
    return m.group(1) if m else ""


REFUSED = [
    ("no such width in 64-bit mode (pushb/pushl, popb/popl, leab, two- and three-operand imulb)",
     lambda a, t: re.search(r"\(Width\.W8\) \(Operation\.(push|pop|lea) |\(Width\.W32\) \(Operation\.(push|pop) |"
                            r"\(Width\.W8\) \(Operation\.imul (none|\(some)", a),
     r"invalid instruction suffix|invalid instruction mnemonic|instruction requires: Not N-bit mode|"
     r"operand size mismatch|invalid operand for instruction|without a size suffix"),
    ("%ah-%dh with an operand that needs a REX prefix",
     lambda a, t: re.search(r"Reg\.[abcd]h\b", a) and re.search(
         r"Reg64\.r(8|9|1[0-5])\b|Reg\.low \(Reg64\.r(sp|bp|si|di)\) \(Width\.W8\)|Reg\.low \(Reg64\.\w+\) \(Width\.W64\)", a),
     r"requiring REX|requiring EVEX/REX"),
    ("vector register 16-31 in a form without EVEX",
     lambda a, t: re.search(r"RegMm\.mm(1[6-9]|2\d|3[01])\)", a),
     r"no EVEX encoding|invalid operand for instruction|operand size mismatch|operand type mismatch|requiring EVEX"),
    ("vector width the mnemonic lacks (ymm/zmm in a legacy SSE form, zmm in a VEX-only form)",
     lambda a, t: "AvxWidth.W512" in a or ("AvxWidth.W256" in a and not _mnem(t).lower().startswith("v")),
     r"operand size mismatch|operand type mismatch|invalid operand for instruction|no EVEX encoding"),
    ("displacement beyond 32 bits",
     lambda a, t: any(not -2 ** 31 <= v < 2 ** 31 for v in _ints(r"disp := ConstExpr\.int64 \(?(-?\d+)", a)),
     r"signed Nbit displacement|displacement N is not within"),
    ("immediate beyond its field", _imm_out,
     r"operand type mismatch|operand size mismatch|without a size suffix|invalid operand for instruction|"
     r"too large for field|invalid instruction suffix"),
    ("label value in an 8- or 16-bit immediate",
     lambda a, t: _opw(a) in (8, 16) and re.search(r"Operand\.imm \(ConstExpr\.(label |(add|sub) .*ConstExpr\.label)", a),
     r"too large for field|relocation truncated|relocation overflows"),
    ("alignment not a power of 2",
     lambda a, t: any(v & (v - 1) for v in _ints(r"Operation\.nopalign (\d+)", a)),
     r"alignment"),
    ("movzx from a 32-bit source",
     lambda a, t: re.search(r"Operation\.movzx \(RegOrMem\.reg \(Reg\.low \(Reg64\.\w+\) \(Width\.W(32|64)\)\)\) "
                            r"\(RegOrMem\.reg \(Reg\.low \(Reg64\.\w+\) \(Width\.W32\)", a),
     r"operand size mismatch|invalid operand for instruction"),
    ("adcx/adox at 16 bits",
     lambda a, t: re.search(r"\(Width\.W16\) \(Operation\.ad[co]x ", a),
     r"operand size mismatch|without a size suffix|invalid operand for instruction"),
]


def _neg_imm(a):
    """A negative immediate (a literal other than a displacement)."""
    return re.search(r"ConstExpr\.int64 \(-\d+\)", re.sub(r"disp := ConstExpr\.int64 \(?-?\d+\)?", "", a))


def refused_reason(c, r):
    """The first reason of `REFUSED` whose predicate holds and whose messages include the row's; or,
    when GNU as names a negative immediate first (it rejects one where it reads an unsigned imm8,
    see the `GNU as rejects a negative unsigned imm8` class), the first reason whose predicate
    holds."""
    mk, a, t = msg_kind(r["msg"]), r["tshow"], c["text"]
    for name, pred, msgs in REFUSED:
        if pred(a, t) and re.search(msgs, mk):
            return name
    if r["asm"] == "gnu" and "operand type mismatch" in mk and _neg_imm(a):
        for name, pred, _ in REFUSED:
            if pred(a, t):
                return name + " (GNU as names the negative immediate first)"
    return None


def classify(c, r, other, sem):
    """(class, check) for one row. `other` is the other assembler's row of the same case."""
    tst, aok = r["tst"], r["aok"] == "1"
    if tst == "ok" and aok:
        if r["mT"] == "default":
            return "agree", "Enc(default hint) = bytes"
        if r["mT"] != "-":
            return "agree(hint)", f"Enc(hint {r['mT']}) = bytes"
        if leading_zero(c) and c.get("kcanon") and r["keq"] == "1" and r["mC"] != "-":
            return "DISAGREE:P1 (leading-zero literal read as decimal)", \
                f"bytes = Enc(canon) [{r['mC']}]; parse(text) = parse(kcanon)"
        n = nop_n(r)
        if n is not None and r["asm"] == "gnu" and r["abytes"] == "0f1f0425" + le32(n):
            return "P3: GNU as reads `nop N` as `nopl N` (DESIGN §5.5)", "bytes = 0f 1f 04 25 le32(N)"
        m = NOP_RE.search(r["tshow"])
        if m and r["tshow"].startswith("[Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop ") \
                and r["asm"] == "gnu" and r["encD"] != "none":
            n = int(m.group(1))
            if r["abytes"] == "0f1f0425" + le32(n) + r["encD"][2 * n:]:
                return "P3: GNU as reads `nop N` as `nopl N` (DESIGN §5.5)", \
                    "bytes = 0f 1f 04 25 le32(N) ++ Enc(rest of the line)"
            mc = re.match(r"^\s*nop\s+([^;\s]+)", c["canon"] or "")
            if leading_zero(c) and r["keq"] == "1" and mc and \
                    r["abytes"] == "0f1f0425" + le32(int(mc.group(1), 0)) + r["encD"][2 * n:]:
                return "DISAGREE:P1 (leading-zero literal read as decimal; `nop N`)", \
                    "P3 form: bytes = 0f 1f 04 25 le32(canon N) ++ Enc(rest); parse(text) = parse(kcanon)"
        if r["anyT"] == "0" and refused_named(c, r, r["tshow"]):
            return refused_named(c, r, r["tshow"])
        if r["anyT"] == "0" and leading_zero(c) and r["keq"] == "1" and truncated(c, r):
            # Kraken's values are not the canon's (refused_named failed), the bytes are the canon's
            return "DISAGREE:P1 (leading-zero literal read as decimal; the assembler truncates the canon's value)", \
                truncated(c, r)[1] + " for the canon's value; parse(text) = parse(kcanon)"
        kind = "enc-refuses" if r["anyT"] == "0" else "enc-other-encoding"
        why = reason(c, r, "T")
        if kind == "enc-other-encoding" and leading_zero(c) and r["keq"] == "1" and \
                moffs_same(r["abytes"], r["encC"]) and not moffs_same(r["abytes"], r["encD"]):
            return "DISAGREE:P1 (leading-zero literal read as decimal; `movabs` moffs)", \
                "bytes = moffs form of Enc(canon) (same prefixes, register and address); parse(text) = parse(kcanon)"
        if kind == "enc-other-encoding" and moffs_same(r["abytes"], r["encD"]):
            return "`movabs` with an address: the assembler uses the moffs form (A0-A3), Enc the ModRM form", \
                "bytes: same prefixes, register and address; Enc = 88-8B /r with SIB 25, disp32"
        if kind == "enc-other-encoding" and not (why.startswith("EVEX mnemonic") and evex_vs_vex(r["abytes"], r["encD"])):
            # Enc encodes the parse to other bytes, and the only named reason for that (an EVEX-only
            # mnemonic that Kraken reads as its VEX form) does not apply: an encoder or parser bug
            return "DISAGREE", f"Enc(parse(text)) != bytes, no named reason [{why}; Enc {r['encD']}]"
        if r["mC"] != "-":
            # Enc(parse canon) = the bytes, and Enc does not produce them from parse T: Kraken's parse
            # of the line is not the assembler's reading (the P1 rows with parse T = parse kcanon
            # returned above), so no CPU run may decide the row
            return "DISAGREE", f"Enc(parse canon) [{r['mC']}] = bytes != Enc(parse(text)), parse T != parse canon " \
                f"[{why}; Enc {r['encD']}]"
        ec = r["encC"]
        if r["cst"] == "ok" and r["mC"] == "-" and ec not in ("none", "-") and \
                not moffs_same(r["abytes"], ec) and \
                not (reason(c, r, "C").startswith("EVEX mnemonic") and evex_vs_vex(r["abytes"], ec)):
            # Enc encodes the canon (the assembler's reading) to other bytes, with no named reason:
            # an encoder bug, or a canon the gate got wrong; a CPU run of the line must not hide it
            return "DISAGREE", f"Enc(parse(canon)) != bytes, no named reason [{reason(c, r, 'C')}; Enc(canon) {ec}]"
        v = sem.get((r["id"], r["asm"], "T"))
        if apx_sigill(r, v):
            return f"{kind}: GNU as encodes it in APX EVEX map 4; the CPU has no APX", \
                "bytes = 62 with map 4; CPU SIGILL on 3 start states"
        if v is None:
            return "UNMAPPED", f"{kind}: no semantic run"
        if v[0] == "skip":
            return f"{kind}, not run: {v[1]}", "none (semantic run skipped)"
        if complete(v):
            return f"{kind}: {why}; CPU = Kraken", "3 start states: " + ",".join(sorted(set(v)))
        vc = sem.get((r["id"], r["asm"], "C"))
        if leading_zero(c) and r["keq"] == "1" and vc and vc[0] != "skip" and complete(vc):
            return f"DISAGREE:P1 (leading-zero literal read as decimal; {kind}, CPU run)", \
                f"{kind}: CPU = Kraken(canon) on 3 start states; CPU != Kraken(text) [{','.join(v)}]"
        if all_fault(v):
            return f"{kind}: {why}; not checked: the CPU and Kraken fault on 3 start states", \
                "none (" + ",".join(sorted(set(v))) + ")"
        return f"SEM-DIFF ({kind}: {why})", ",".join(v)
    if tst == "ok" and not aok:
        # Kraken accepts, the assembler rejects
        msg = r["msg"]
        if tagged(c, "num:underscore", "num:0o") and "1" in (r["ceq"], r["keq"]):
            return "kraken-only: `_` / `0o` literal", "parse(text) = parse(canon or kcanon)"
        if tagged(c, "num:bad-octal") and "1" in (r["ceq"], r["keq"]):
            return "kraken-only: invalid octal literal (08, 09) read as decimal", \
                "parse(text) = parse(canon or kcanon)"
        if tagged(c, "comment:lean") and r["ceq"] == "1":
            return "kraken-only: `--` comment", "parse(text) = parse(canon)"
        if tagged(c, "alias:movabs") and r["keq"] == "1":
            return "kraken-only: `movabs` read as `mov`", "parse(text) = parse(kcanon)"
        if r["anyT"] == "0":
            why = refused_reason(c, r)
            if why is None:
                return "UNMAPPED", f"kraken accepts, Enc refuses, the assembler rejects: no named reason [{msg_kind(msg)}]"
            return f"kraken-accepts, Enc refuses, the assembler rejects: {why}", \
                "Enc = none under every hint; the AST and the message match the reason"
        if r["word"] == "1":
            m = re.fullmatch(r"\[Kraken\.Directive\.word (\d) \(ConstExpr\.int64 (-?\d+)\)\]", r["tshow"])
            if m and not -2 ** (8 * int(m.group(1)) - 1) <= int(m.group(2)) < 2 ** (8 * int(m.group(1))):
                return "kraken-accepts a data word whose value does not fit; the assembler rejects it", \
                    "the literal is outside the word's range"
            if ("relocation truncated to fit" in msg or "relocation overflows" in msg) and "ConstExpr.label" in r["tshow"]:
                return "kraken-accepts a data word whose value does not fit; the linker rejects it", \
                    "a label word; the linker's overflow message"
        o = other
        # the other assembler's bytes are Enc's (of the line, or of its canon when the line is P1)
        oagree = o is not None and o["aok"] == "1" and \
            (o["mT"] != "-" or leading_zero(c) and o["keq"] == "1" and o["mC"] != "-")
        if oagree:
            if r["asm"] == "gnu" and "operand type mismatch" in msg:
                return "GNU as rejects a negative unsigned imm8 (shift, bt, palignr ...)", "LLVM bytes = Enc (of canon if P1)"
            if r["asm"] == "gnu" and "invalid instruction suffix for `jmp'" in msg:
                return "GNU as rejects `jmpq label`", "LLVM bytes = Enc (of canon if P1)"
            if r["asm"] == "llvm" and "invalid instruction mnemonic 'movsxd'" in msg:
                return "LLVM MC rejects `movsxd`", "GNU bytes = Enc (of canon if P1)"
            if r["asm"] == "llvm" and "without a size suffix" in msg:
                return "LLVM MC rejects an indirect `call`/`jmp` without `*` or suffix", "GNU bytes = Enc (of canon if P1)"
            if r["asm"] == "llvm" and "out of range literal value" in msg:
                return "LLVM MC rejects a data value that does not fit", "GNU bytes = Enc (of canon if P1)"
            if r["asm"] == "llvm" and "invalid operand for instruction" in msg and \
                    re.match(r"^\s*(callq|jmpq)\s+%", c["text"]):
                return "LLVM MC rejects `callq`/`jmpq %reg` without `*`", "GNU bytes = Enc (of canon if P1)"
            return "UNMAPPED", f"kraken accepts, {r['asm']} rejects, {o['asm']} bytes = Enc: no named reason [{msg_kind(msg)}]"
        if r["asm"] == "llvm" and "ambiguous instructions require an explicit suffix" in msg \
                and "Operation.nop " in r["tshow"]:
            return "P3: LLVM MC rejects `nop N` (DESIGN §5.5)", "AST nop N; LLVM message"
        if nop_n(r) is not None and r["asm"] == "llvm":
            return "P3: LLVM MC rejects `nop N` (DESIGN §5.5)", "AST nop N"
        if re.search(r"\b(jmpq|callq)\b", c["text"]) and r["keq"] == "1":
            return "kraken-only: `jmpq`/`callq label` read as `jmp`/`call`", "parse(text) = parse(kcanon)"
        return "UNMAPPED", "kraken accepts, assembler rejects"
    if tst == "rej" and aok:
        # completeness: Kraken rejects text the assembler accepts
        if r["cst"] == "none":
            nok = [t[9:] for t in c.get("tags", []) if t.startswith("nokraken:")]
            if nok:
                return f"kraken-rejects, no Kraken syntax: {nok[0]}", "none (no Kraken spelling)"
            return "UNMAPPED", "kraken rejects, no canon"
        if r["cst"] == "rej" and tagged(c, "src:") and not tagged(c, "src:fixed"):
            return "kraken-rejects, corpus line outside Kraken's grammar", "parse(text) rejected"
        if r["cst"] == "rej":
            if re.search(r"\bmovsxd\b.*,\s*%(r\d+[wd]|e?([abcd]x|[sd]i|[sb]p))\s*$", c["canon"]):
                return "kraken-rejects, no Kraken syntax: movsxd with a 16- or 32-bit destination", \
                    "parse(canon) rejected"
            return "UNMAPPED", "kraken rejects text and canon"
        if r["mC"] != "-":
            return "kraken-rejects", f"bytes = Enc(canon) [{r['mC']}]"
        if r["encC"] == "none" and refused_named(c, r):
            return ("kraken-rejects, canon: " + refused_named(c, r)[0], refused_named(c, r)[1])
        if r["encC"] != "none":
            # Enc encodes the canon to other bytes: only a byte-checked named difference lets the
            # row out of DISAGREE (an EVEX-only mnemonic read as VEX still needs the CPU run)
            nm = canon_named(c, r)
            if nm is None:
                return "DISAGREE", f"Enc(parse(canon)) != bytes, no named reason [{reason(c, r, 'C')}; Enc {r['encC']}]"
            if nm[0] != "cpu":
                return nm
        v = sem.get((r["id"], r["asm"], "C"))
        if apx_sigill(r, v):
            return "kraken-rejects, canon: GNU as encodes it in APX EVEX map 4; the CPU has no APX", \
                "bytes = 62 with map 4; CPU SIGILL on 3 start states"
        if v is None:
            return "UNMAPPED", "kraken rejects, canon differs, no semantic run"
        if v[0] == "skip":
            return f"kraken-rejects, canon not run: {v[1]}", "none (semantic run skipped)"
        if complete(v):
            return "kraken-rejects", "CPU = Kraken(canon), 3 start states"
        if all_fault(v):
            return "kraken-rejects, canon: not checked: the CPU and Kraken fault on 3 start states", \
                "none (" + ",".join(sorted(set(v))) + ")"
        return "SEM-DIFF (kraken-rejects, canon)", ",".join(v)
    return "both-reject", "-"


# The classes whose rows carry no check on bytes or on execution of Kraken's parse of the line (a
# rule hit counts as checked only on a row outside these, see `checked`).
UNCHECKED = ("both-reject", "kraken-rejects, no Kraken syntax", "kraken-rejects, corpus line",
             "kraken-accepts, Enc refuses", "kraken-accepts a data word", "kraken-only",
             "P3: LLVM MC", "UNMAPPED")


def checked(cl):
    """A row of this class compares the assembler's bytes, or the CPU, with Kraken's parse."""
    if cl.startswith(("SEM-DIFF", "DISAGREE")):
        return cl.startswith("DISAGREE:P1")
    return not (cl.startswith(UNCHECKED) or ", not run: " in cl or "canon not run" in cl or
                "not checked" in cl or "APX" in cl)


def group(cl, chk):
    """The group of a class in the report's summary table."""
    if cl in ("agree", "agree(hint)"):
        return "01 agree, agree(hint): Enc(parse T) = bytes"
    if cl == "kraken-rejects":
        return "02 Kraken rejects; bytes = Enc(parse canon)" if chk.startswith("bytes") else \
            "03 Kraken rejects; CPU = Kraken(parse canon)"
    if cl.startswith(("kraken-rejects, no Kraken syntax", "kraken-rejects, corpus line")):
        return "04 Kraken rejects, no Kraken spelling (no check)"
    if cl.startswith("kraken-accepts, Enc refuses"):
        return "05 Kraken accepts, Enc refuses, the assembler rejects: named reason (no byte check)"
    if cl == "both-reject":
        return "06 both reject (no check)"
    if cl.endswith("; CPU = Kraken"):
        return "07 Kraken accepts, Enc refuses or encodes otherwise; CPU = Kraken"
    if cl.startswith("kraken-only"):
        return "08 kraken-only, both assemblers reject: parse T = parse canon (no assembler bytes)"
    if cl.startswith("DISAGREE:P1"):
        return "09 DISAGREE:P1 (I-301)"
    if ", not run: " in cl or "canon not run" in cl:
        return "10 not run on the CPU (no check)"
    if "not checked" in cl:
        return "11 the CPU and Kraken fault on every start state (no check)"
    if "one assembler rejects" in cl or cl.startswith(("GNU as rejects", "LLVM MC rejects")):
        return "12 one assembler rejects, the other's bytes = Enc"
    if "APX" in cl:
        return "13 GNU as emits APX EVEX map 4, SIGILL (no operand check)"
    if cl.startswith("P3: LLVM"):
        return "14 P3, LLVM MC rejects `nop N` (no byte check)"
    if "P3" in cl:
        return "15 P3, GNU as `nopl N`: bytes checked"
    if "is not compared" in chk:
        return "16 Kraken rejects; the assembler truncates the canon's value (bytes vs the canon's text, no Kraken parse)"
    if "`.align N, F`" in cl or "pushw" in cl or "moffs" in cl:
        return "17 truncations (`.align` fill > 255, LLVM `pushw`), `movabs` moffs: bytes checked"
    if cl.startswith("kraken-accepts a data word"):
        return "18 data word out of range, the assembler or linker rejects (no byte check)"
    return "19 DISAGREE, SEM-DIFF, UNMAPPED"


# axes that can make Kraken reject a line (for the completeness tally by rule)
REJECT_AXES = ["case:", "ws:percent", "comment:c", "num:char", "num:expr", "num:tilde",
               "num:octal(scale)", "alias:", "const:num-first", "nokraken:", "form:nosuffix-default",
               "num:bad-octal", "num:octal(", "num:spaced", "num:plus", "ws:", "sep:", "num:"]


def axis_of(c):
    tags = c.get("tags", [])
    for p in REJECT_AXES:
        for t in tags:
            if t.startswith(p):
                return t
    fam = [t for t in tags if t.startswith("fam:")]
    return "(none) " + (fam[0] if fam else "")


def select(out):
    rows, cases = load_rows(out), load_cases(out)
    n = 0
    with open(os.path.join(out, "sem.in"), "w") as f:
        for i in sorted(rows):
            c = cases[i]
            for a in ASMS:
                r = rows[i].get(a)
                if r is None:
                    continue
                for src in needs_sem(c, r):
                    # Kraken's parser replaces tabs by spaces before parsing (`elabX64`)
                    text = (c["text"] if src == "T" else c["canon"]).replace("\t", " ")
                    f.write(f"{i}:{a}:{src}\t{text}\t{r['abytes']}\n")
                    n += 1
    print(f"sem.in: {n} rows")


def load_sem(out):
    sem = defaultdict(list)
    p = os.path.join(out, "sem.jsonl")
    if os.path.exists(p):
        for l in open(p):
            d = json.loads(l)
            key = d["name"].split("#")[0]
            i, a, s = key.split(":")
            v = d["verdict"]
            if v.endswith("fault") and "cpu" in d:
                v += ":" + d["cpu"].split("\t")[1]  # the CPU's signal
            sem[(i, a, s)].append(v)
    p = os.path.join(out, "sem-skip.tsv")
    if os.path.exists(p):
        for l in open(p):
            key, why = l.rstrip("\n").split("\t", 1)
            i, a, s = key.split(":")
            sem[(i, a, s)] = ["skip", why]
    return sem


def report(out):
    rows, cases = load_rows(out), load_cases(out)
    sem = load_sem(out)
    tally = {a: Counter() for a in ASMS}
    checks = {}
    examples = defaultdict(list)
    compl = {a: Counter() for a in ASMS}
    grp = {a: Counter() for a in ASMS}
    kinds = {}
    for l in open(os.path.join(out, "kinds.tsv")):
        f = l.rstrip("\n").split("\t")
        kinds[int(f[0])] = (f[1], f[2], f[3] if len(f) > 3 else "-")
    compl_rule = {a: Counter() for a in ASMS}
    chk_line = set()
    with open(os.path.join(out, "classes.tsv"), "w") as cf:
        for i in sorted(rows):
            c = cases[i]
            for a in ASMS:
                r = rows[i][a]
                o = rows[i].get("llvm" if a == "gnu" else "gnu")
                cl, chk = classify(c, r, o, sem)
                tally[a][cl] += 1
                grp[a][group(cl, chk)] += 1
                if checked(cl):
                    chk_line.add(i)
                checks.setdefault(cl, {})[re.sub(r" \[.*?\]", "", chk)] = None
                if cl == "kraken-rejects":
                    compl[a][axis_of(c)] += 1
                    if i in kinds and kinds[i][2] != "-":
                        for k in kinds[i][2].split(" "):
                            compl_rule[a][k] += 1
                if cl != "agree":
                    cf.write(f"{i}\t{a}\t{cl}\t{c['text'].replace(chr(9), '\\t')}\t{r['abytes']}\t{r['encD']}\t{r['msg'][:120]}\t{chk}\n")
                    if len(examples[cl]) < 4:
                        examples[cl].append((a, c["text"], r["abytes"], r["encD"], r["tshow"][:160]))
    p = print
    ncase = len(rows)
    p(f"cases: {ncase}")
    p("")
    p("## Classes (rows per assembler)")
    p("")
    p("| class | GNU as | LLVM MC | check |")
    p("|---|---:|---:|---|")
    keys = sorted(set(tally["gnu"]) | set(tally["llvm"]), key=lambda k: (-(tally["gnu"][k] + tally["llvm"][k]), k))
    for k in keys:
        p(f"| {k} | {tally['gnu'][k]} | {tally['llvm'][k]} | {' / '.join(checks[k])} |")
    p("")
    bad = {k: tally["gnu"][k] + tally["llvm"][k] for k in keys
           if k == "UNMAPPED" or k.startswith("SEM-DIFF") or k == "DISAGREE"}
    p(f"UNMAPPED rows: {tally['gnu']['UNMAPPED'] + tally['llvm']['UNMAPPED']}")
    p(f"DISAGREE rows (not attributed to a recorded issue): {tally['gnu']['DISAGREE'] + tally['llvm']['DISAGREE']}")
    p(f"SEM-DIFF rows: {sum(v for k, v in bad.items() if k.startswith('SEM-DIFF'))}")
    p("")
    p("## Groups (rows per assembler)")
    p("")
    p("| group | GNU as | LLVM MC |")
    p("|---|---:|---:|")
    for k in sorted(set(grp["gnu"]) | set(grp["llvm"])):
        p(f"| {k[3:]} | {grp['gnu'][k]} | {grp['llvm'][k]} |")
    p(f"| total | {sum(grp['gnu'].values())} | {sum(grp['llvm'].values())} |")
    p("")
    p("## Kraken rejects, the assembler accepts (checked through the canonical text): first generator axis")
    p("")
    p("| axis | GNU as | LLVM MC |")
    p("|---|---:|---:|")
    for k in sorted(set(compl["gnu"]) | set(compl["llvm"]), key=lambda k: (-(compl["gnu"][k] + compl["llvm"][k]), k)):
        p(f"| {k} | {compl['gnu'][k]} | {compl['llvm'][k]} |")
    p("")
    p("## Kraken rejects, the assembler accepts (checked through the canonical text): by syntax rule of the canon's parse")
    p("")
    p("A rejected line has no parse; each row counts once for every rule of Kraken's parse of its canon.")
    p("")
    p("| rule | GNU as | LLVM MC |")
    p("|---|---:|---:|")
    for k in sorted(set(compl_rule["gnu"]) | set(compl_rule["llvm"]),
                    key=lambda k: (-(compl_rule["gnu"][k] + compl_rule["llvm"][k]), k)):
        p(f"| `{k.replace('Kraken.X64.Parser.', '')}` | {compl_rule['gnu'][k]} | {compl_rule['llvm'][k]} |")
    p("")
    # rule hits
    rules = [l.rstrip("\n").split("\t") for l in open(os.path.join(out, "rules.tsv"))]
    acc, syn, chkd = Counter(), Counter(), Counter()
    for i, (st, ks, _) in kinds.items():
        if ks == "-":
            continue
        for k in ks.split(" "):
            syn[k] += 1
            if st == "acc":
                acc[k] += 1
                if i in chk_line:
                    chkd[k] += 1
    p("## Syntax rules of Kraken/X64/Parser/Syntax.lean: lines that parse")
    p("")
    p("checked: accepted lines with at least one row whose class compares the assembler's bytes or "
      "the CPU with Kraken's parse (not in `UNCHECKED`, not run, not a fault-only run, not APX); "
      "accepted: lines Kraken parses; syntax: lines the syntax parser reads (elaboration may still fail).")
    p("")
    oos = [(cat, k, pos) for cat, k, pos in rules if out_of_domain(k)]
    ins = [(cat, k, pos) for cat, k, pos in rules if not out_of_domain(k)]
    low = [(cat, k, pos) for cat, k, pos in ins if acc[k] < 100]
    lowc = [(cat, k, pos) for cat, k, pos in ins if chkd[k] < 100]
    p(f"rules: {len(rules)}; out of domain: {len(oos)}; in domain: {len(ins)}; "
      f"in domain hit by >= 100 accepted lines: {len(ins) - len(low)}; below 100: {len(low)}; "
      f"hit by >= 100 checked lines: {len(ins) - len(lowc)}; below 100: {len(lowc)}"
      + (" (" + ", ".join(f"`{k.replace('Kraken.X64.Parser.', '')}` {chkd[k]}" for _, k, _ in lowc) + ")"
         if 0 < len(lowc) <= 40 else ""))
    p("")
    p("| rule | line | checked | accepted | syntax |")
    p("|---|---|---:|---:|---:|")
    for cat, k, pos in rules:
        short = k.replace("Kraken.X64.Parser.", "")
        mark = " (out of domain: " + out_of_domain(k) + ")" if out_of_domain(k) else ""
        p(f"| `{short}`{mark} | {pos.replace('Kraken.X64.Parser.Syntax', 'Syntax.lean')} | {chkd[k]} | {acc[k]} | {syn[k]} |")
    p("")
    p("## Examples (up to 4 per class)")
    for k in keys:
        if k == "agree":
            continue
        p(f"- {k}")
        for a, t, b, e, ast in examples[k]:
            p(f"    - {a} `{t}` bytes {b} Enc {e}")


OOD = [("❰", "antiquotation (Lean terms only, not text)"),
       ("x64_avx_op.affixed.«|add|ps»", "addps: no Enc arm"),
       ("x64_avx_op.affixed.«|sub|ps»", "subps: no Enc arm"),
       ("x64_push_op.affixed.«|push|b»", "no such instruction in 64-bit mode: both assemblers reject, Enc refuses"),
       ("x64_push_op.affixed.«|push|l»", "no such instruction in 64-bit mode: both assemblers reject, Enc refuses"),
       ("x64_pop_op.affixed.«|pop|b»", "no such instruction in 64-bit mode: both assemblers reject, Enc refuses"),
       ("x64_pop_op.affixed.«|pop|l»", "no such instruction in 64-bit mode: both assemblers reject, Enc refuses"),
       ("x64_lea_op.affixed.«|lea|b»", "no such instruction: both assemblers reject, Enc refuses")]


def out_of_domain(k):
    for pat, why in OOD:
        if pat in k:
            return why
    return ""


def main():
    mode, out = sys.argv[1], sys.argv[2]
    if mode == "select":
        select(out)
    else:
        report(out)


if __name__ == "__main__":
    main()
