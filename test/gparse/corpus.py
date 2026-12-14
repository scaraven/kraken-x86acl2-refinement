#!/usr/bin/env python3
"""Gate G-parse corpus: the lines of real x86-64 assembly texts, as cases for run.sh.

  corpus.py OUT KRAKEN LEANVM_ASM [FIXED]

KRAKEN is the pinned Kraken checkout (`.lake/packages/Kraken`): its `Kraken/X64/Test/asm/*.S`
files and the `⸨prog| ... ⸩` blocks of `Kraken/X64/Examples/**/*.lean`. LEANVM_ASM is leanVM's
`formal/lean_sig_asm/rustc/asm/` (the `*x86_64.s` files). FIXED is the gate's fixed regression
corpus (`fixed.txt`: one `text<TAB>canon<TAB>kcanon<TAB>tags` line per case). Writes OUT/cases.jsonl
and OUT/corpus-skip.tsv.

Each instruction or data line becomes one case. The case layout of drive.py defines only the
labels `cN_b`, `cN_f`, `cN_l`, `farL` and `ext` (with a GOT slot), so every symbol in an operand is
renamed: `X@GOTPCREL` to `ext@GOTPCREL` (the GOT slot, as in the text) and every other symbol to
`farL` (the same in the text and the canon; the gate compares the parse, not the program). The
lexing of the real label and mangled symbol names is therefore not exercised. A label definition
becomes `cN_l:`. Lines that the case layout cannot hold are skipped and listed with the reason:
section and symbol directives, CFI, and lines with a Lean antiquotation.
"""
import glob
import json
import os
import re
import sys

SKIP_DIRS = (".section", ".text", ".data", ".bss", ".rodata", ".globl", ".global", ".local",
             ".type", ".size", ".file", ".ident", ".cfi_", ".intel_syntax", ".att_syntax",
             ".hidden", ".weak", ".loc", ".previous", ".pushsection",
             ".popsection", ".addrsig", ".set", ".equ", ".comm", ".lcomm", ".macro", ".endm",
             ".ascii", ".asciz", ".string", ".zero", ".skip", ".space", ".uleb128", ".sleb128")
KEEP_DIRS = (".byte", ".short", ".word", ".long", ".int", ".quad", ".align", ".p2align", ".balign")
PREFIXES = ("rep", "repe", "repz", "repne", "repnz", "lock", "notrack")
LABEL_DEF = re.compile(r"^\s*([A-Za-z_.$][\w.$]*):\s*(.*)$")
IDENT = re.compile(r"(?<![%\w.])([A-Za-z_.][\w.]*(?:@[A-Za-z]+)?)")


def strip_comment(l):
    # `#` starts a comment in AT&T x86 (no string literals in the kept lines)
    return l.split("#", 1)[0].rstrip()


def rename(ops):
    """Rename every symbol of an operand list: `X@GOTPCREL` to `ext@GOTPCREL`, any other to `farL`
    (registers keep their `%`)."""
    return IDENT.sub(lambda m: "ext@GOTPCREL" if m.group(1).endswith("@GOTPCREL") else "farL", ops)


def statement(s, n):
    """(text, reason): the case text for one statement, or None and why it is skipped."""
    s = s.strip()
    if not s:
        return None, "empty"
    if "❰" in s:
        return None, "antiquotation"
    m = LABEL_DEF.match(s)
    if m:
        if m.group(2).strip():
            return None, "label and statement"
        return f"c{n}_l:", None
    head = s.split(None, 1)
    w = head[0].lower()
    if w.startswith("."):
        if w in KEEP_DIRS:
            return f"{head[0]} {rename(head[1]) if len(head) > 1 else ''}".rstrip(), None
        return None, "directive " + head[0]
    pre = ""
    if w in PREFIXES and len(head) > 1:
        pre, s = head[0] + " ", head[1]
        head = s.split(None, 1)
    ops = rename(head[1]) if len(head) > 1 else ""
    return (pre + head[0] + (" " + ops if ops else "")).rstrip(), None


def lines_of(path):
    if path.endswith(".lean"):
        src = open(path, encoding="utf-8").read()
        for blk in re.findall(r"⸨prog\|(.*?)⸩", src, flags=re.S):
            for l in blk.splitlines():
                yield l.split("--", 1)[0]  # a Lean comment inside the block
    else:
        yield from open(path, encoding="utf-8", errors="replace").read().splitlines()


def main():
    out, kraken, leanvm = sys.argv[1:4]
    fixed = sys.argv[4] if len(sys.argv) > 4 else None
    os.makedirs(out, exist_ok=True)
    srcs = sorted(glob.glob(os.path.join(kraken, "Kraken/X64/Test/asm/*.S")))
    srcs += sorted(glob.glob(os.path.join(kraken, "Kraken/X64/Examples/**/*.lean"), recursive=True))
    srcs += sorted(glob.glob(os.path.join(leanvm, "*x86_64.s")))
    cases, skips, n = [], [], 0
    if fixed:
        for l in open(fixed, encoding="utf-8"):
            if not l.strip() or l.startswith("//"):
                continue
            t, c, k, tags = (l.rstrip("\n").split("\t") + ["", "", ""])[:4]
            cases.append({"id": n, "k": n % 16, "text": t, "canon": c or None, "kcanon": k or None,
                          "tags": ["src:fixed"] + tags.split()})
            n += 1
    for p in srcs:
        rel = os.path.relpath(p, kraken if p.startswith(kraken) else leanvm)
        for ln, raw in enumerate(lines_of(p), 1):
            for st in strip_comment(raw).split(";"):
                if not st.strip():
                    continue
                t, why = statement(st, n)
                if t is None:
                    if why != "empty":
                        skips.append(f"{rel}:{ln}\t{why}\t{st.strip()}")
                    continue
                cases.append({"id": n, "k": n % 16, "text": t, "canon": t, "kcanon": None,
                              "tags": ["src:" + rel]})
                n += 1
    with open(os.path.join(out, "cases.jsonl"), "w") as f:
        for c in cases:
            f.write(json.dumps(c, sort_keys=True, ensure_ascii=False) + "\n")
    with open(os.path.join(out, "corpus-skip.tsv"), "w") as f:
        f.write("\n".join(skips) + "\n")
    print(f"corpus: {len(cases)} cases from {len(srcs)} files; {len(skips)} lines skipped")


if __name__ == "__main__":
    main()
