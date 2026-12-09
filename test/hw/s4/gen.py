#!/usr/bin/env python3
"""Writes cases.tsv: the stage S4 hardware cases (memory-operand family, EXTEND-ABC §1.7) for
RunCases.lean.

Families (case name prefix):
* `alu`: add adc sub sbb and or xor cmp at `[m],r` (MR), `r,[m]` (RM), `[m],imm` (MI), and test at
  `[m],r` (MR; `85 /r`, the same encoding as `r,[m]`) and `[m],imm` (MI), widths 8 16 32 64;
* `un`: inc dec neg not `[m]`;
* `sh`: shl shr sar rol ror rcl rcr `[m]` by imm8 and by cl;
* `shd`: shld shrd `[m], r` by imm8 and by cl at widths 32 and 64.
Every cell has three vectors, one per memory operand shape:
* A: `8(%rdi)`, rdi = heap + 0x100 (no REX unless the register needs it; at 8 bits the register
  operand is `ah`/`ch`, which forbids REX), an 8-aligned address;
* B: `3(%r12,%rbx,4)`, r12 = heap, rbx = 5 (REX.B, SIB, unaligned address heap + 0x17);
* C: `D(%rsp)` with D chosen so the operand straddles the stack's page boundary 0x7ffecafee000
  (SIB with base rsp; unaligned, crossing pages for every width >= 16).
The memory operand's value is written by the fifth column (known bytes), CF is 0 for A and 1 for
B and C (adc, sbb, rcl, rcr read it). Shifts: count bytes 0, 1, 2, w-1, w, w+1, 17, 31, 33 and (imm
only) 255; the A shape runs every count, B and C one count each. The narrow (8, 16) rotates at
masked count > width (rol/ror) or > width + 1 (rcl/rcr) are tagged `-out` (I-6, expected MODEL
WRONG); every other case is `-in`.
"""
HEAP = 0x7FFE00001000
RSP0 = 0x7FFECAFEE1F8
PAGE = 0x7FFECAFEE000
SFX = {8: "b", 16: "w", 32: "l", 64: "q"}
BYTES = {8: 1, 16: 2, 32: 4, 64: 8}
# register operand per shape: A (no REX at 8 bits), B (REX), C
REG = {8: ["ah", "r9b", "sil"], 16: ["dx", "r9w", "si"], 32: ["edx", "r9d", "esi"],
       64: ["rdx", "r9", "rsi"]}
FULL = {"ah": "rax", "r9b": "r9", "sil": "rsi", "dx": "rdx", "r9w": "r9", "si": "rsi",
        "edx": "rdx", "r9d": "r9", "esi": "rsi", "rdx": "rdx", "r9": "r9", "rsi": "rsi"}
# register values (full 64 bits) and memory values per shape
RVAL = [0x0123456789AB80FF, 0xFEDCBA9876543201, 0x8000000080008080]
MVAL = [0x8899AABBCCDDEE7F, 0xFFFFFFFFFFFFFFFF, 0x0000000100010001]
IMM = {8: ["0x7f", "0x80", "-1"], 16: ["0x1234", "-2", "0xff80"],
       32: ["0x12345678", "-3", "0x7fffffff"], 64: ["-0x12345678", "5", "0x7fffffff"]}
rows = []


def mem(shape, w):
    """(operand text, address, base registers)."""
    if shape == 0:
        return "8(%rdi)", HEAP + 0x108, {"rdi": HEAP + 0x100}
    if shape == 1:
        return "3(%r12,%rbx,4)", HEAP + 0x17, {"r12": HEAP, "rbx": 5}
    a = PAGE - BYTES[w] // 2 - (1 if w == 8 else 0)
    return f"{a - RSP0}(%rsp)", a, {}


def add(name, text, regs, flags, mvals):
    r = ",".join(f"{k}=0x{v:x}" for k, v in regs.items())
    m = ",".join(f"0x{a:x}=0x{v:0{2 * n}x}" for a, v, n in mvals)
    rows.append(f"{name}\t{text}\t{r}\t{flags}\t{m}")


def regval(reg, shape):
    v = RVAL[shape]
    if reg == "ah":
        v = (v & ~0xFF00) | 0x8100
    return v


def cell(name, text_of, w, shape, extra_regs=None, cf=None):
    mt, a, regs = mem(shape, w)
    regs = dict(regs)
    if extra_regs:
        regs.update(extra_regs)
    n = BYTES[w]
    flags = f"{cf if cf is not None else (0 if shape == 0 else 1)}000"
    add(name, text_of(mt), regs, flags, [(a, MVAL[shape] & ((1 << (8 * n)) - 1), n)])


def alu():
    for op in ["add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"]:
        for w in [8, 16, 32, 64]:
            s = SFX[w]
            for shape in range(3):
                r = REG[w][shape]
                rv = {FULL[r]: regval(r, shape)}
                cell(f"alu-{op}{w}-mr-{shape}-in", lambda mt: f"{op}{s} %{r}, {mt}", w, shape, rv)
                if op != "test":
                    cell(f"alu-{op}{w}-rm-{shape}-in", lambda mt: f"{op}{s} {mt}, %{r}", w, shape,
                         rv)
                imm = IMM[w][shape]
                cell(f"alu-{op}{w}-mi-{shape}-in", lambda mt: f"{op}{s} ${imm}, {mt}", w, shape)


def unary():
    for op in ["inc", "dec", "neg", "not"]:
        for w in [8, 16, 32, 64]:
            for shape in range(3):
                cell(f"un-{op}{w}-{shape}-in", lambda mt: f"{op}{SFX[w]} {mt}", w, shape)
    # neg of zero (CF := 0) and inc of all ones (ZF, CF kept)
    for w in [8, 16, 32, 64]:
        mt, a, regs = mem(0, w)
        add(f"un-neg{w}-zero-in", f"neg{SFX[w]} {mt}", regs, "1000", [(a, 0, BYTES[w])])
        add(f"un-inc{w}-ones-in", f"inc{SFX[w]} {mt}", regs, "1000",
            [(a, (1 << w) - 1, BYTES[w])])


def tag(op, w, c):
    m = c & (0x3F if w == 64 else 0x1F)
    if w in (8, 16) and op in ("rol", "ror") and m > w:
        return "out"
    if w in (8, 16) and op in ("rcl", "rcr") and m > w + 1:
        return "out"
    return "in"


def shifts():
    for op in ["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"]:
        for w in [8, 16, 32, 64]:
            s = SFX[w]
            cnts = sorted({0, 1, 2, w - 1, w, w + 1, 17, 31, 33})
            for kind in ["imm", "cl"]:
                for shape in range(3):
                    for c in (cnts + ([255] if kind == "imm" else []) if shape == 0
                              else [cnts[(shape * 3) % len(cnts)]]):
                        for cf in ([0, 1] if shape == 0 else [1]):
                            if kind == "imm":
                                cell(f"sh-{op}{w}-imm-{c}-{shape}-{cf}-{tag(op, w, c)}",
                                     lambda mt: f"{op}{s} ${c}, {mt}", w, shape, cf=cf)
                            else:
                                cell(f"sh-{op}{w}-cl-{c}-{shape}-{cf}-{tag(op, w, c)}",
                                     lambda mt: f"{op}{s} %cl, {mt}", w, shape,
                                     {"rcx": 0xABCDEF00 | c}, cf=cf)


def shxd():
    for op in ["shld", "shrd"]:
        for w in [32, 64]:
            s = SFX[w]
            cnts = sorted({0, 1, 2, w - 1, 17, 31, 33, w + 1})
            for kind in ["imm", "cl"]:
                for shape in range(3):
                    r = REG[w][shape]
                    for c in (cnts if shape == 0 else [cnts[shape * 2]]):
                        rv = {FULL[r]: regval(r, shape)}
                        if kind == "imm":
                            cell(f"shd-{op}{w}-imm-{c}-{shape}-in",
                                 lambda mt: f"{op}{s} ${c}, %{r}, {mt}", w, shape, rv)
                        else:
                            rv["rcx"] = 0x1200 | c
                            cell(f"shd-{op}{w}-cl-{c}-{shape}-in",
                                 lambda mt: f"{op}{s} %cl, %{r}, {mt}", w, shape, rv)


alu()
unary()
shifts()
shxd()
with open(__file__.rsplit("/", 1)[0] + "/cases.tsv", "w") as f:
    f.write("# Stage S4 hardware cases (generated by gen.py; memory-operand family)\n")
    f.write("\n".join(rows) + "\n")
print(len(rows), "cases")
