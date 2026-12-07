#!/usr/bin/env python3
"""Compare leanVM elf_witness.py's per-directive layout with the real linked ELF.

Usage: compare_layout.py ASM WITNESS.lean ELF OBJDUMP FUNC_SYMBOL SIZES_INDEX

Directives are reconstructed from the .s exactly as RustcIngest/X64.lean does for a function
body: every instruction line and every `.p2align` line is one `.instr` directive (labels are
`.label`, `.cfi_*` dropped). Witness sizes are `instrSizesN` from the generated Lean, assigned
as `instrSizeList` does (positional zip over `.instr`, `max 1 s`, fallback 1). Real addresses
come from `objdump -d` of the linked ELF: an instruction directive takes the next disassembled
instruction; a `.p2align` takes the following run of NOP instructions (possibly empty).
"""
import re, subprocess, sys

asm, wit, elf, objdump, sym, idx = sys.argv[1:7]
idx = int(idx)

lines = open(asm).read().splitlines()
start = lines.index(f"{sym}:")
dirs = []  # (kind, text, asm line no)
for n in range(start + 1, len(lines)):
    l = lines[n].split("#")[0].strip()
    if not l:
        continue
    if l.startswith(".Lfunc_end"):
        break
    if l.endswith(":"):
        dirs.append(("label", l, n + 1)); continue
    if l.startswith(".cfi_"):
        continue
    if l.startswith(".p2align"):
        dirs.append(("align", l.replace("\t", " "), n + 1)); continue
    if l.startswith("."):
        raise SystemExit(f"unexpected directive {l} at line {n+1}")
    dirs.append(("instr", re.sub(r"\s+", " ", l), n + 1))

src = open(wit).read()
m = re.search(rf"private def instrSizes{idx} : List Nat := \[([^\]]*)\]", src)
sizes = [int(x) for x in m.group(1).split(",")]
m2 = re.search(rf"vaddr := (0x[0-9a-f]+), prog := [^,]*, dirSizes := instrSizeList \S+ instrSizes{idx}\b", src)
if m2 is None:
    m2 = re.search(rf"mkX64Layout (0x[0-9a-f]+) \S+ instrSizes{idx}\b", src)
vaddr = int(m2.group(1), 16)

ninstr = sum(1 for k, _, _ in dirs if k != "label")
print(f"{sym}: vaddr={vaddr:#x}  .instr directives (instr+align) = {ninstr}, witness sizes = {len(sizes)}")

# witness layout (instrSizeList / instrByteLen)
wl = []
ss = list(sizes)
addr = vaddr
for k, t, n in dirs:
    if k == "label":
        wl.append((addr, 0)); continue
    s = max(1, ss.pop(0)) if ss else 1
    wl.append((addr, s)); addr += s
print(f"witness byteLen = {addr - vaddr}, sum(sizes) = {sum(sizes)}")

# real layout from objdump
# function end = vaddr + sum of witness sizes (= the ELF symbol size: elf_witness.py checks it)
nxt = vaddr + sum(sizes)
out = subprocess.check_output([objdump, "-d", f"--start-address={vaddr:#x}", f"--stop-address={nxt:#x}", elf], text=True)
ins = []
for line in out.splitlines():
    mm = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*(.*)$", line)
    if mm:
        ins.append((int(mm.group(1), 16), len(mm.group(2).split()), mm.group(3).strip()))
isnop = lambda t: t.startswith("nop") or t.startswith("data16") or t.startswith("cs nop") or t.startswith("xchg %ax,%ax")
real = []
i = 0
for k, t, n in dirs:
    if k == "label":
        real.append((ins[i][0] if i < len(ins) else None, 0)); continue
    if k == "align":
        a = ins[i][0]; s = 0
        while i < len(ins) and isnop(ins[i][2]):
            s += ins[i][1]; i += 1
        real.append((a, s)); continue
    if i >= len(ins):
        real.append((nxt, 0)); continue
    a, s, txt = ins[i]; i += 1
    real.append((a, s))

first = None
empty_aligns = []
for j, ((k, t, n), (wa, ws), (ra, rs)) in enumerate(zip(dirs, wl, real)):
    if k == "align" and rs == 0:
        empty_aligns.append((n, ra))
    if first is None and (wa != ra or (k != "label" and ws != rs)):
        first = j
print("zero-byte .p2align in body (asm line, real addr):", [(n, hex(a)) for n, a in empty_aligns])
if first is None:
    print("no divergence"); sys.exit(0)
print("first diverging directive (index, asm line, kind, text): witness addr/size vs real addr/size")
for j in range(max(0, first - 3), min(len(dirs), first + 6)):
    k, t, n = dirs[j]
    mark = "  <== first divergence" if j == first else ""
    print(f"  [{j:4}] line {n:5} {k:5} {t:38.38} witness {wl[j][0]:#x}/{wl[j][1]:<2}  real {real[j][0]:#x}/{real[j][1]:<2}{mark}")
k, t, n = dirs[-1]
print(f"  last [{len(dirs)-1}] line {n} {t}: witness {wl[-1][0]:#x}/{wl[-1][1]}  real {real[-1][0]:#x}/{real[-1][1]}")
ndiff = sum(1 for (k, _, _), (wa, _), (ra, _) in zip(dirs, wl, real) if wa != ra)
print(f"directives at a wrong address: {ndiff} of {len(dirs)}")
