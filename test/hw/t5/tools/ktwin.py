#!/usr/bin/env python3
"""Stage T5: the `_k` twin of a model run lemma (S7's recipe, step 3): drop `hnr` and the
`effaddr_imm_irrel` rewrite and state `hea` at the immediate count KEXPR instead of `0#3`.
Usage (from KrakenRefinement/): ktwin.py FILE NAME KEXPR ... (pairs)"""
import re, sys
src = open(sys.argv[1]).read()
args = sys.argv[2:]
for n, kx in zip(args[::2], args[1::2]):
    m = re.search(rf"^((?:/--(?:(?!-/)(?:.|\n))*-/\n)?theorem {re.escape(n)}\b(?:.|\n)*?)(?=\n\n|\nend )", src, re.M)
    if not m:
        sys.exit(f"not found: {n}")
    t = m.group(1)
    t = re.sub(r"\n    \(hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3\)", "", t)
    t = re.sub(r"(\(hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3\)) ?", "", t)
    t = t.replace("effaddr_imm_irrel false _ rex _ _ sib _ hnr, ",
                  "Bool.false_or, Bool.or_false, BitVec.reduceBEq, ↓reduceIte, ")
    t = re.sub(r"(\(hea : \(x86_effective_addr(?:.|\n)*?sib) 0#3\)", rf"\1 {kx})", t, count=1)
    t = re.sub(rf"\b{re.escape(n)}\b", n + "_k", t)
    assert "hnr" not in t, n
    print(t + "\n")
