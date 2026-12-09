"""Pass 4: any-operand (base register or none) twins of the address-size-32 forms.
Usage: python3 p4_any32.py SRC... > BODY  (the declarations only; the header is written by hand).
Keeps every predicate `def XA`, its `xA_instrEffect`, `instrSim_xA`, and `section Kraken` blocks;
drops helper lemmas (they stay in the imported source file)."""
import re, sys

def decls(text):
    ns = re.search(r"^namespace (\S+)\n", text, re.M)
    body = text[ns.end():text.rindex("end " + ns.group(1))]
    # top-level chunks: split before a line starting a declaration or doc comment or section
    parts = re.split(r"\n(?=(?:theorem|def|abbrev|/--|section|end|variable|set_option|@\[|private)\b)", body)
    return parts

def xform(t, names):
    for n in names:
        ln = n[0].lower() + n[1:]
        t = re.sub(rf"\b{n}\b", n + "Any", t)
        t = re.sub(rf"\b{ln}_instrEffect\b", ln + "Any_instrEffect", t)
        t = re.sub(rf"\binstrSim_{ln}\b", f"instrSim_{ln}Any", t)
        t = re.sub(rf"\benc_{ln}\b", f"enc_{ln}Any", t)
    t = re.sub(r"⟨some \(\.reg\s+b\),\s+ix,\s+e⟩", "mA", t)
    t = re.sub(r"\(b : Reg64\)\s*\(ix : Option\s+AddrIndex\)\s*\(e :\s*ConstExpr\)", "(mA : AddrExpr)", t)
    t = t.replace("[b + ix + e]", "[m]")
    t = re.sub(r"∃ ((?:\w+ )*?)b ix e\b", r"∃ \1mA", t)
    t = re.sub(r"\{(\w+ )?b : Reg64\}\s*\{ix : Option AddrIndex\} \{e c : ConstExpr\}",
               lambda m: (f"{{{m.group(1).strip()} : Reg64}} " if m.group(1) else "") + "{mA : AddrExpr} {c : ConstExpr}", t)
    t = t.replace("cshape_split hsh", "gshape_split hsh")
    t = re.sub(r"\((\w+(?: \w+)*) b : Reg64\) \(ix : Option AddrIndex\)\s*\(e : ConstExpr\)",
               r"(\1 : Reg64) (mA : AddrExpr)", t)
    t = re.sub(r"\((\w+(?: \w+)*) b : Reg64\) \(ix : Option AddrIndex\)\s*\(e (\w+) : ConstExpr\)",
               r"(\1 : Reg64) (mA : AddrExpr) (\2 : ConstExpr)", t)
    t = re.sub(r"\(b : Reg64\) \(ix : Option AddrIndex\)\s*\(e : ConstExpr\)", "(mA : AddrExpr)", t)
    t = re.sub(r"\(b : Reg64\) \(ix : Option AddrIndex\)\s*\(e (\w+) : ConstExpr\)",
               r"(mA : AddrExpr) (\1 : ConstExpr)", t)
    t = re.sub(r"\(b : Reg64\) \(ix : Option\s*AddrIndex\) \(e : ConstExpr\)", "(mA : AddrExpr)", t)
    t = t.replace("(mA : AddrExpr) (dat : MachineData) (P : MachineState → Prop)",
                  "(mA : AddrExpr)\n    (dat : MachineData) (P : MachineState → Prop)")
    t = re.sub(r"(@?)krAddrIx32 (_ )?([\w.']+) b ix e\b", r"\1krAddrAny32 \2\3 mA", t)
    t = t.replace("addrMA32 k b ix e dat", "addrMA32A k mA dat")
    t = t.replace("[addrMA32,", "[addrMA32A,").replace("[addrMA32]", "[addrMA32A]")
    t = re.sub(r"obtain ⟨((?:\w+, )*?)b, ix, e, ((?:\w+, )*?)rfl⟩ := hS", r"obtain ⟨\1mA, \2rfl⟩ := hS", t)
    t = t.replace("enc_ashape_ix32", "enc_gshape32")
    t = t.replace("obtain ⟨hok, -, rx, T,", "obtain ⟨hok, hnrip, -, rx, T,")
    t = re.sub(r"change AShape _ _ (.*?) b ix _ T bs at hsh", r"change GShape _ _ \1 _ T bs at hsh", t,
               flags=re.S)
    t = re.sub(r"opAt_p4 \(operand_ix hm hrip hsh hbytes hcan \(rxv rx\) hB hX hok hR\.regs\.1\)\n\s*rw \[← krAddrIx32_eq\] at hea",
               "operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1", t)
    t = t.replace("opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)",
                  "operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1")
    t = t.replace("  have hz : ∀ x : BitVec 64, (((x.setWidth 32).setWidth 64).setWidth 32).setWidth 64 =\n      (x.setWidth 32).setWidth 64 := by intro x; simp\n", "")
    t = t.replace("rw [hreg, hri.1, hz, ← krAddrIx32_eq] at hrun", "rw [hreg, hri.1, krAddrAny32_setWidth] at hrun")
    t = t.replace(", ← krAddrIx32_eq] at hrun", "] at hrun")
    t = t.replace("obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh", "obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh")
    return t

srcs = sys.argv[1:]
out = []
for f in srcs:
    text = open(f).read()
    names = re.findall(r"^def (\w+A) \(i : Instr\) : Prop", text, re.M)
    lnames = [n[0].lower() + n[1:] for n in names]
    keep = []
    insec = False
    for p in decls(text):
        if p.startswith("section Kraken"):
            insec = True
        if insec:
            keep.append(p)
            if p.startswith("end Kraken"):
                insec = False
            continue
        if any(re.search(rf"\b(def {n}\b|theorem ({ln}_instrEffect|instrSim_{ln})\b)", p)
               for n, ln in zip(names, lnames)) or re.match(r"theorem enc_\w+A\b", p) or re.match(r"theorem \w+A_instrEffect", p):
            keep.append(p)
        elif p.startswith("/--") and any(re.search(rf"\b(def {n}\b|theorem ({ln}_instrEffect|instrSim_{ln})\b)", p) for n, ln in zip(names, lnames)):
            keep.append(p)
    body = "\n".join(keep)
    # instrEffect lemmas with names not of the form xA_instrEffect (shared ones, e.g. movzxM64A)
    shared = set(re.findall(r"theorem (\w+A)_instrEffect", body)) - set(lnames)
    t = xform(body, names)
    for s in shared:
        t = re.sub(rf"\b{s}_instrEffect\b", s + "Any_instrEffect", t)
    out.append(f"/-! ## From `{f.split('KrakenRefinement/')[-1]}` -/\n\n" + t.strip() + "\n")
print("\n".join(out))
