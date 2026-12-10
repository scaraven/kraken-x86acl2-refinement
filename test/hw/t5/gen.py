#!/usr/bin/env python3
"""Stage T5 (round 3): the read-modify-write cells of S4/S4b at the other addressing modes, and
the bit-count memory cells at address size 32. Writes cases.tsv (run from anywhere).

Cells (as test/hw/s4/gen.py): `alu` add adc sub sbb and or xor cmp at [m],r (mr), r,[m] (rm),
[m],imm (mi) and test at mr/mi, widths 8 16 32 64; `un` inc dec neg not [m]; `sh` shl shr sar rol
ror rcl rcr [m] by imm8 and by cl (the narrow rotates only by a literal count up to the bound:
the cells of S_rmwShiftN; by cl they are I-6); `shd` shld shrd [m], r at 32/64 by imm8 and cl;
`bc` (item 3) tzcnt lzcnt popcnt bsr at 16 32 64 from memory, address size 32 only.

Modes (address size 64):
  rip   F@GOTPCREL(%rip)   rip-relative, the GOT slot 0x600000 (8 bytes, writable, holding F)
  abs   0x600000           base-less absolute (ModRM 04, SIB 25, disp32)
  ix1   0x10(,%rbx,1)      base-less, index rbx = heap (not rcx: cl is a shift count)
  ix8x  -0x8(,%r13,8)      base-less, REX.X index, scale 8 -> heap + 0x18
  ix2x  0x7f0(,%r12,2)     base-less, REX.X index r12 (index field 100 with REX.X), scale 2
  ripc  end(%rip)          rip-relative near the code: the operand is the `nop` after the
                           instruction (code page, read-only on the CPU; not Kraken data memory)
                           -- only for one read-only and one writing form per family (probe)
Modes (address size 32, 67 prefix), on the GOT slot:
  a32b  0x3(%edi) / (%edi)    rdi = 0xffffffff00600000 (8-byte operands at offset 0)
  a32i  -0x4(%esi,%r8d,4)     rsi = 0x5ffff0, r8 = 0xffffffff00000005
  a32n  {a32} 0x600000        absolute
  a32x  0x600010(,%ebp,1)     rbp = -0x10: the 32-bit sum 0x1_00600000 wraps
  a32xx -0x10(,%r13d,4)       REX.X index, r13 = 0xffffffff00180004 (upper half dropped)
For the GOT modes the operand value is the GOT slot's (the address of F); for the heap modes the
fifth column writes a known value. Case names end `-in` (an admitted cell of S4/S4b, so a cell
this stage restates) or `-probe` (ripc).
Usage: python3 -I gen.py
"""
HEAP = 0x7FFE00001000
SFX = {8: "b", 16: "w", 32: "l", 64: "q"}
BYTES = {8: 1, 16: 2, 32: 4, 64: 8}
MODES64 = [
    ("rip", "F@GOTPCREL(%rip)", {}, None),
    ("abs", "0x600000", {}, None),
    ("ix1", "0x10(,%rbx,1)", {"rbx": HEAP}, HEAP + 0x10),
    ("ix8x", "-0x8(,%r13,8)", {"r13": HEAP // 8 + 4}, HEAP + 0x18),
    ("ix2x", "0x7f0(,%r12,2)", {"r12": HEAP // 2}, HEAP + 0x7F0),
]
MODES32 = [
    ("a32b", None, {"rdi": 0xFFFFFFFF00600000}, None),
    ("a32i", "-0x4(%esi,%r8d,4)", {"rsi": 0x5FFFF0, "r8": 0xFFFFFFFF00000005}, None),
    ("a32n", "{a32} 0x600000", {}, None),
    ("a32x", "0x600010(,%ebp,1)", {"rbp": 0xFFFFFFFFFFFFFFF0}, None),
    ("a32xx", "-0x10(,%r13d,4)", {"r13": 0xFFFFFFFF00180004}, None),
]
RIPC = ("ripc", "end(%rip)", {}, None)
# register operand per width, two choices (no REX / REX), none used by an address above
REG = {8: ["dl", "r10b"], 16: ["dx", "r10w"], 32: ["edx", "r10d"], 64: ["rdx", "r10"]}
FULL = {"dl": "rdx", "dx": "rdx", "edx": "rdx", "rdx": "rdx", "r10b": "r10", "r10w": "r10",
        "r10d": "r10", "r10": "r10"}
RVAL = [0x0123456789AB80FF, 0xFEDCBA9876543201]
MVAL = [0x8899AABBCCDDEE7F, 0xFFFFFFFFFFFFFFFF, 0x0000000100010001]
# small (83 ib / 80 ib) and large (81) immediates
IMM = {8: ["0x7f", "-1"], 16: ["-2", "0x1234"], 32: ["5", "0x12345678"],
       64: ["-0x80", "0x7fffffff"]}
rows = []


def modes(w, a32=True):
    out = list(MODES64)
    if a32:
        for name, m, regs, slot in MODES32:
            if name == "a32b":
                m = "(%edi)" if w == 64 else "0x3(%edi)"
            out.append((name, m, regs, slot))
    return out


def add(name, text, regs, flags, mem):
    r = ",".join(f"{k}=0x{v:x}" for k, v in regs.items())
    if "{a32} " in text:
        text = "{a32} " + text.replace("{a32} ", "")
    rows.append("\t".join([name, text, r, flags, mem]))


def memcol(slot, w, j):
    if slot is None:
        return "got"
    n = BYTES[w]
    return f"0x{slot:x}=0x{MVAL[j % 3] & ((1 << (8 * n)) - 1):0{2 * n}x}"


def alu():
    for op in ["add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"]:
        for w in [8, 16, 32, 64]:
            s = SFX[w]
            for j, (mn, m, mregs, slot) in enumerate(modes(w)):
                r = REG[w][j % 2]
                regs = dict(mregs)
                regs[FULL[r]] = RVAL[j % 2]
                fl = "1000" if j % 2 else "0000"
                add(f"alu-{op}{w}-mr-{mn}-in", f"{op}{s} %{r}, {m}", regs, fl, memcol(slot, w, j))
                if op != "test":
                    add(f"alu-{op}{w}-rm-{mn}-in", f"{op}{s} {m}, %{r}", regs, fl,
                        memcol(slot, w, j))
                for ii, imm in enumerate(IMM[w]):
                    add(f"alu-{op}{w}-mi{ii}-{mn}-in", f"{op}{s} ${imm}, {m}", dict(mregs), fl,
                        memcol(slot, w, j))
            # probe: rip-relative operand in the code
            if w == 32 and op in ("cmp", "add"):
                add(f"alu-{op}{w}-mi0-ripc-probe", f"{op}{s} $5, end(%rip)", {}, "0000", "")


def unary():
    for op in ["inc", "dec", "neg", "not"]:
        for w in [8, 16, 32, 64]:
            for j, (mn, m, mregs, slot) in enumerate(modes(w)):
                add(f"un-{op}{w}-{mn}-in", f"{op}{SFX[w]} {m}", dict(mregs),
                    "1000" if j % 2 else "0000", memcol(slot, w, j))


def bound(op, w):
    if w in (8, 16) and op in ("rol", "ror"):
        return w
    if w in (8, 16) and op in ("rcl", "rcr"):
        return w + 1
    return None


def shifts():
    for op in ["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"]:
        for w in [8, 16, 32, 64]:
            s = SFX[w]
            b = bound(op, w)
            cnts = sorted({0, 1, 2, w - 1, w, w + 1, 17, 31, 33, 255})
            if b is not None:
                cnts = [c for c in cnts if (c & 0x1F) <= b]
            for kind in ["imm", "cl"]:
                if kind == "cl" and b is not None:
                    continue  # I-6: narrow rotates by cl are not admitted
                for j, (mn, m, mregs, slot) in enumerate(modes(w)):
                    # count 1 (D1) and one other count (C1 ib / D3) per mode
                    for c in sorted({1, cnts[(j * 3 + 2) % len(cnts)]}):
                        cf = j % 2
                        regs = dict(mregs)
                        if kind == "imm":
                            add(f"sh-{op}{w}-imm-{c}-{mn}-in", f"{op}{s} ${c}, {m}", regs,
                                f"{cf}000", memcol(slot, w, j))
                        else:
                            regs["rcx"] = 0xABCDEF00 | c
                            add(f"sh-{op}{w}-cl-{c}-{mn}-in", f"{op}{s} %cl, {m}", regs,
                                f"{cf}000", memcol(slot, w, j))


def shxd():
    for op in ["shld", "shrd"]:
        for w in [32, 64]:
            s = SFX[w]
            cnts = [0, 1, 4, w - 1, w + 1, 255]
            for kind in ["imm", "cl"]:
                for j, (mn, m, mregs, slot) in enumerate(modes(w)):
                    r = REG[w][j % 2]
                    regs = dict(mregs)
                    regs[FULL[r]] = RVAL[j % 2]
                    for c in sorted({cnts[j % len(cnts)], cnts[(j + 3) % len(cnts)]}):
                        if kind == "imm":
                            add(f"shd-{op}{w}-imm-{c}-{mn}-in", f"{op}{s} ${c}, %{r}, {m}", regs,
                                "0000", memcol(slot, w, j))
                        else:
                            rr = dict(regs)
                            rr["rcx"] = 0x1200 | c
                            add(f"shd-{op}{w}-cl-{c}-{mn}-in", f"{op}{s} %cl, %{r}, {m}", rr,
                                "1111", memcol(slot, w, j))


def bitcount():
    # item 3: the 12 bit-count memory cells at address size 32 (destination never an address reg)
    for op in ["tzcnt", "lzcnt", "popcnt", "bsr"]:
        for w in [16, 32, 64]:
            r = {16: "dx", 32: "edx", 64: "rdx"}[w]
            for j, (mn, m, mregs, slot) in enumerate(modes(w)[len(MODES64):]):
                regs = dict(mregs)
                regs["rdx"] = 0xDEADBEEFCAFEF00D
                add(f"bc-{op}{w}-{mn}-in", f"{op} {m}, %{r}", regs, "1010" if j % 2 else "0101",
                    "got")


alu()
unary()
shifts()
shxd()
bitcount()
with open(__file__.rsplit("/", 1)[0] + "/cases.tsv", "w") as f:
    f.write("# Stage T5 hardware cases (generated by gen.py; read-modify-write at other modes)\n")
    f.write("\n".join(rows) + "\n")
print(len(rows), "cases")
