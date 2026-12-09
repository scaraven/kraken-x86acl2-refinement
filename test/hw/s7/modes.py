#!/usr/bin/env python3
"""Stage S7: which memory forms are proved at which addressing mode, from the predicates.

Run from the repository root: python3 -I test/hw/s7/modes.py > test/hw/s7/modes.out

Lists every `def X (i : Instr) : Prop` under KrakenRefinement/ whose body (one existential, no
disjunction) has a memory operand, with the operand pattern:
  base      `⟨some (.reg b), …⟩` or `memR b ix e` (base register; with `ix`, also base+index)
  rip       `⟨some .rip, none, e⟩`
  any       an `AddrExpr` variable (`mA`): base register, rip-relative or no base, any index
  nrip      `⟨Option.map RegOrRip.reg bo, ix, e⟩` (pass 4): a base register or none, never rip
and the address size (first width of `.regular`/`.avx`). A form's cell is its body with the
operand and the variable names erased; an address-size-64 cell is "all modes" when an `any`
predicate in the batch `S_addrAny` (`Sim/Forms/AddrAny.lean`) has its body. The SSE/VEX predicates that take the operand through `memB`/`memV` are
listed from their helper (base register, `ix`).
"""
import re, glob, collections

rows = []
for f in sorted(glob.glob("KrakenRefinement/**/*.lean", recursive=True)):
    s = open(f).read()
    for m in re.finditer(r"^def (\w+) \(i : Instr\) : Prop :=\s*(.*?)(?=\n\n|\n/--|\ntheorem|\nsection|\ndef)",
                         s, re.M | re.S):
        name, body = m.group(1), " ".join(m.group(2).split())
        if " ∨ " in body or not body.startswith("∃"):
            continue
        mm = re.match(r"∃ (.*?), i = (.*)$", body)
        if not mm:
            continue
        vs = re.findall(r"\(?(\w+(?: \w+)*)(?: : [^)]*)?\)?", mm.group(1))
        names = " ".join(vs).split()
        pat = mm.group(2)
        mode = None
        if re.search(r"⟨some \(\.reg b\), (ix|none|some ⟨x, s⟩), e⟩|memR b ix e|mem[BV] b ix e", pat):
            mode = "base"
        elif "⟨some .rip, none, e⟩" in pat:
            mode = "rip"
        elif re.search(r"\bmA\b", pat):
            mode = "any"
        elif "⟨Option.map RegOrRip.reg bo, ix, e⟩" in pat:
            mode = "nrip"
        if mode is None:
            continue
        cell = re.sub(r"\bmemR b ix e\b|\bmem[BV] b ix e\b", ".mem M", pat)
        cell = re.sub(r"⟨some \(\.reg b\), (ix|none|some ⟨x, s⟩), e⟩|⟨some \.rip, none, e⟩|\bmA\b"
                      r"|⟨Option\.map RegOrRip\.reg bo, ix, e⟩", "M", cell)
        cell = cell.replace("(.mem M)", ".mem M").replace("((.mem M))", ".mem M")
        for v in names:
            if v not in ("M",):
                cell = re.sub(rf"\b{v}\b", "_", cell)
        aw = re.match(r"\.(?:regular|avx) \.(W\d+)", pat)
        rows.append((name, f.replace("KrakenRefinement/", ""), mode, aw.group(1) if aw else "?", cell))

batch = open("KrakenRefinement/Sim/Forms/AddrAny.lean").read()
inset = set(re.findall(r"(\w+) i(?: ∨|\n\ntheorem)", batch.split("def S_addrAny")[1].split(":=")[1]))
# pass 2: the batch `S_addrAnyX` (`Sim/Forms/AddrAnyX.lean`, in `S_C`)
batchX = open("KrakenRefinement/Sim/Forms/AddrAnyX.lean").read()
insetX = set(re.findall(r"(\w+) i(?: ∨|\n\n)", batchX.split("def S_addrAnyX")[1].split(":=")[1]))
inset |= insetX
anycells = {r[4] for r in rows if r[2] == "any" and r[3] == "W64" and r[0] in inset}
outset = sorted(r[0] for r in rows if r[2] == "any" and r[0] not in inset)
print(f"{'predicate':18} {'aw':4} {'mode':5} all-modes  file")
for name, f, mode, aw, cell in rows:
    am = "yes" if (aw == "W64" and cell in anycells) else "-"
    print(f"{name:18} {aw:4} {mode:5} {am:9}  {f}")
c64 = sorted({r[4] for r in rows if r[3] == "W64"})
done = [c for c in c64 if c in anycells]
print()
print(f"address-size-64 memory cells: {len(c64)}; with an any-mode predicate: {len(done)}; without: "
      f"{len(c64) - len(done)}")
for c in c64:
    if c not in anycells:
        print("  without:", c)
c32 = sorted({r[4] for r in rows if r[3] == "W32"})
print(f"any-mode predicates proved but not in S_addrAny: {len(outset)}: {' '.join(outset)}")
print(f"S_addrAny disjuncts: {len(inset - insetX)}; S_addrAnyX disjuncts: {len(insetX)}")
print(f"address-size-32 memory cells (base register, with or without index): {len(c32)}")
# review round 1: the base-register address-size-32 predicates of this stage (`…A` in
# Sim/Forms/AddrAny/) are not disjuncts; each is contained in the `…AAny` predicate of its cell
aout = sorted(r[0] for r in rows if r[2] == "base" and r[3] == "W32" and r[1].startswith("Sim/Forms/AddrAny/")
              and r[0] not in inset)
asub = [n for n in aout if n + "Any" in inset]
print(f"stage-S7 base-register address-size-32 predicates not in S_addrAny: {len(aout)}, of which "
      f"contained in the …AAny disjunct of their cell: {len(asub)}")
# pass 4: address-size-32 cells with a base-register-or-none predicate in S_addrAny
n32 = {r[4] for r in rows if r[2] == "nrip" and r[3] == "W32" and r[0] in inset}
print(f"address-size-32 memory cells with a base-register-or-none (absolute, index-only) predicate "
      f"in S_addrAny: {len(n32)} of {len(c32)}")
