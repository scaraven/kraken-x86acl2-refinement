#!/usr/bin/env python3
"""Gate G-parse classifier.

  classify.py select OUT     writes OUT/sem.in: the rows that need a semantic run
  classify.py report OUT     reads OUT/rows.tsv, OUT/kinds.tsv, OUT/rules.tsv, OUT/cases.jsonl and
                             (if present) OUT/sem.jsonl; prints the report and writes
                             OUT/classes.tsv (one line per row that is not `agree`)

Every (case, assembler) row gets exactly one class by the fixed rules of `classify` below. Each
class other than `agree`, `both-reject` and the completeness classes without Kraken syntax
carries a check on bytes or on execution, so that a rule cannot hide an encoder or parser bug;
a row no rule explains is `UNMAPPED`, and a row whose bytes contradict the parse is
`DISAGREE` (the known ones are named after their issue: `DISAGREE:P1`).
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


ALIGN_RE = re.compile(r"^\s*\.(?:b?align|p2align)\s+([^,]+),\s*([^,#]+?)\s*(?:#.*)?$")
PUSH_RE = re.compile(r"^\s*pushq?\s+\$(\S+)\s*$")


def align_fill(c):
    """The fill byte value of a `.align N, F` line, read from the canon (None otherwise)."""
    m = ALIGN_RE.match(c["canon"] or "")
    return int(m.group(2), 0) if m else None


def apx_map4(b):
    """EVEX prefix whose map field is 4 (the APX promoted-legacy map, absent on the test CPU)."""
    while b[:2] in ("66", "67"):
        b = b[2:]
    return len(b) >= 4 and b[:2] == "62" and int(b[2:4], 16) & 7 == 4


def refused_named(c, r):
    """Byte-checked classes for a line whose canon Enc refuses (None if none applies)."""
    fill = align_fill(c)
    if fill is not None and fill > 0xff and \
            (r["abytes"] == "empty" or set(re.findall("..", r["abytes"])) == {f"{fill & 0xff:02x}"}):
        return "`.align N, F` with F > 255: the assembler keeps F's low byte; Enc refuses", \
            "bytes = (F & 0xff)* (or none); Enc(default hint) = none"
    m = PUSH_RE.match(c["canon"] or "")
    if m and r["asm"] == "llvm":
        v = int(m.group(1), 0)
        if not -2**31 <= v < 2**31 and r["abytes"] == "6668" + (v & 0xffff).to_bytes(2, "little").hex():
            return "LLVM MC encodes `push $imm` beyond imm32 as `pushw` (truncated); Enc refuses", \
                "bytes = 66 68 le16(imm)"
    return None


def msg_kind(msg):
    """An assembler or linker message with its numbers, names and paths blanked: the reason."""
    m = re.sub(r"`[^']*'|'[^']*'", "X", msg.split(";")[0].replace("can't", "cannot"))
    m = re.sub(r"0x[0-9a-fA-F]+|\d+", "N", m)
    m = re.sub(r" in \S+$| at \S+$", "", m)
    return m[:90]


def moffs_same(r):
    """The assembler's bytes are `mov` moffs (A0-A3, 8-byte address) and Enc's (default hint) the
    ModRM form of the same move (88-8B, ModRM mod 00 rm 100 reg 000, SIB 25, disp32) at the same
    address, with the same 66 and REX.W prefixes."""
    def split(b):
        pre = ""
        while b[:2] == "66" or (b[:1] == "4" and len(b) > 2):
            pre += b[:2]
            b = b[2:]
        return pre, b
    pa, a = split(r["abytes"])
    pe, e = split(r["encD"])
    if pa != pe or len(a) != 18 or len(e) != 14 or a[:2] not in ("a0", "a1", "a2", "a3"):
        return False
    op = {"a0": "8a", "a1": "8b", "a2": "88", "a3": "89"}[a[:2]]
    addr = int.from_bytes(bytes.fromhex(a[2:]), "little")
    disp = int.from_bytes(bytes.fromhex(e[6:]), "little", signed=True) % 2**64
    return e[:6] == op + "0425" and addr == disp


def evex_vs_vex(r):
    """The assembler's bytes are EVEX and Enc's (default hint) are VEX, after legacy prefixes."""
    def lead(b):
        while b[:2] in ("66", "67", "f2", "f3"):
            b = b[2:]
        return b[:2]
    return lead(r["abytes"]) == "62" and lead(r["encD"]) in ("c4", "c5")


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
    if r["cst"] == "ok" and r["mC"] == "-" and not (r["encC"] == "none" and refused_named(c, r)):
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
        if r["anyT"] == "0" and refused_named(c, r):
            return refused_named(c, r)
        kind = "enc-refuses" if r["anyT"] == "0" else "enc-other-encoding"
        why = reason(c, r, "T")
        if kind == "enc-other-encoding" and moffs_same(r):
            return "`movabs` with an address: the assembler uses the moffs form (A0-A3), Enc the ModRM form", \
                "bytes: same prefixes, register and address; Enc = 88-8B /r with SIB 25, disp32"
        if kind == "enc-other-encoding" and not (why.startswith("EVEX mnemonic") and evex_vs_vex(r)):
            # Enc encodes the parse to other bytes, and the only named reason for that (an EVEX-only
            # mnemonic that Kraken reads as its VEX form) does not apply: an encoder or parser bug
            return "DISAGREE", f"Enc(parse(text)) != bytes, no named reason [{why}; Enc {r['encD']}]"
        v = sem.get((r["id"], r["asm"], "T"))
        if apx_map4(r["abytes"]) and v and v[0] != "skip" and all(x == "SOUND-fault:4" for x in v):
            return f"{kind}: GNU as encodes it in APX EVEX map 4; the CPU has no APX", \
                "bytes = 62 with map 4; CPU SIGILL on 3 start states"
        if v is None:
            return "UNMAPPED", f"{kind}: no semantic run"
        if v[0] == "skip":
            return f"{kind}, not run: {v[1]}", "none (semantic run skipped)"
        if all(x.startswith("agree") for x in v):
            return f"{kind}: {why}; CPU = Kraken", "3 start states: " + ",".join(sorted(set(v)))
        vc = sem.get((r["id"], r["asm"], "C"))
        if leading_zero(c) and vc and vc[0] != "skip" and all(x.startswith("agree") for x in vc):
            return "DISAGREE:P1 (leading-zero literal read as decimal; Enc refuses, CPU run)", \
                f"{kind}: CPU = Kraken(canon) on 3 start states; CPU != Kraken(text) [{','.join(v)}]"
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
            return f"kraken-accepts, Enc refuses, the assembler rejects: {msg_kind(msg)}", \
                "Enc = none under every hint"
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
            return "kraken-accepts, one assembler rejects", f"{o['asm']} bytes = Enc (of canon if P1)"
        if r["asm"] == "llvm" and "ambiguous instructions require an explicit suffix" in msg \
                and "Operation.nop " in r["tshow"]:
            return "P3: LLVM MC rejects `nop N` (DESIGN §5.5)", "AST nop N; LLVM message"
        if nop_n(r) is not None and r["asm"] == "llvm":
            return "P3: LLVM MC rejects `nop N` (DESIGN §5.5)", "AST nop N"
        if tagged(c, "alias:jmpq") or re.search(r"\b(jmpq|callq)\b", c["text"]) and r["keq"] == "1":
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
        v = sem.get((r["id"], r["asm"], "C"))
        if v is None:
            return "UNMAPPED", "kraken rejects, canon differs, no semantic run"
        if v[0] == "skip":
            return f"kraken-rejects, canon not run: {v[1]}", "none (semantic run skipped)"
        if all(x.startswith("agree") for x in v):
            return "kraken-rejects", "CPU = Kraken(canon), 3 start states"
        if apx_map4(r["abytes"]) and all(x == "SOUND-fault:4" for x in v):
            return "kraken-rejects, canon: GNU as encodes it in APX EVEX map 4; the CPU has no APX", \
                "bytes = 62 with map 4; CPU SIGILL on 3 start states"
        return "SEM-DIFF (kraken-rejects, canon)", ",".join(v)
    return "both-reject", "-"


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
    with open(os.path.join(out, "classes.tsv"), "w") as cf:
        for i in sorted(rows):
            c = cases[i]
            for a in ASMS:
                r = rows[i][a]
                o = rows[i].get("llvm" if a == "gnu" else "gnu")
                cl, chk = classify(c, r, o, sem)
                tally[a][cl] += 1
                checks.setdefault(cl, {})[re.sub(r" \[.*?\]", "", chk)] = None
                if cl == "kraken-rejects":
                    compl[a][axis_of(c)] += 1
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
    p("## Kraken rejects, the assembler accepts (byte-checked through the canonical text): first axis")
    p("")
    p("| axis | GNU as | LLVM MC |")
    p("|---|---:|---:|")
    for k in sorted(set(compl["gnu"]) | set(compl["llvm"]), key=lambda k: (-(compl["gnu"][k] + compl["llvm"][k]), k)):
        p(f"| {k} | {compl['gnu'][k]} | {compl['llvm'][k]} |")
    p("")
    # rule hits
    rules = [l.rstrip("\n").split("\t") for l in open(os.path.join(out, "rules.tsv"))]
    acc, syn = Counter(), Counter()
    for l in open(os.path.join(out, "kinds.tsv")):
        i, st, ks = l.rstrip("\n").split("\t")
        if ks == "-":
            continue
        for k in ks.split(" "):
            syn[k] += 1
            if st == "acc":
                acc[k] += 1
    p("## Syntax rules of Kraken/X64/Parser/Syntax.lean: lines that parse (accepted / syntax only)")
    p("")
    oos = [(cat, k, pos) for cat, k, pos in rules if out_of_domain(k)]
    ins = [(cat, k, pos) for cat, k, pos in rules if not out_of_domain(k)]
    low = [(cat, k, pos) for cat, k, pos in ins if acc[k] < 100]
    p(f"rules: {len(rules)}; out of domain: {len(oos)}; in domain: {len(ins)}; "
      f"in domain hit by >= 100 accepted lines: {len(ins) - len(low)}; below 100: {len(low)}")
    p("")
    p("| rule | line | accepted | syntax |")
    p("|---|---|---:|---:|")
    for cat, k, pos in rules:
        short = k.replace("Kraken.X64.Parser.", "")
        mark = " (out of domain: " + out_of_domain(k) + ")" if out_of_domain(k) else ""
        p(f"| `{short}`{mark} | {pos.replace('Kraken.X64.Parser.Syntax', 'Syntax.lean')} | {acc[k]} | {syn[k]} |")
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
       ("x64_avx_op.affixed.«|sub|ps»", "subps: no Enc arm")]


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
