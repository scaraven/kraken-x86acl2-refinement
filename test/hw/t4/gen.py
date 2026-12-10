#!/usr/bin/env python3
"""Writes cases.tsv: the stage T4 (round 3) hardware cases, for RunT4.lean (RunCases.lean with
extra mapped regions, `map=0xADDR+0xLEN` in the fifth column).

Families (the case name's first field):
  mulm8 imulm8 mulm16 imulm16   one-operand `mul`/`imul` with a memory operand at W8/W16
  imul16rm imul16rmi            `imul r16, [m]` and `imul r16, [m], imm` (6B and 69)
  shld16r shrd16r               `shld`/`shrd r16, r16` by imm8 and cl, every count class
  shld16m shrd16m               `shld`/`shrd [m16], r16` by imm8 and cl
  btcmi16 btcmi32 btcmi64       `btc [m], imm8`
  btcmr16 btcmr32 btcmr64       `btc [m], r` (bit-string addressing: the register offset is signed
                                and selects a word outside the operand), large positive and
                                negative offsets, operands far from the heap (extra regions),
                                and words straddling the end of a mapped region
  btca32                        `btc [m], r` and `btc [m], imm8` at address size 32 (67),
                                including bit-string offsets that wrap around 2^32
Memory shapes: S0 `8(%rdi)` (or `(%rdi)`), S1 `3(%r12,%rbx,4)` (REX.B, SIB, unaligned), S2 an
operand straddling the stack page boundary through `D(%rsp)`.
The suffix `-in` marks a case of a cell T4 plans to prove at address size 64; `-probe` a case
outside that (address size 32, or an expected fault).
"""
HEAP = 0x7FFE00001000
HEAPLEN = 0x1000
RSP0 = 0x7FFECAFEE1F8
PAGE = 0x7FFECAFEE000
STACKLO = RSP0 - 0x800
STACKHI = RSP0 + 0x100
SFX = {8: "b", 16: "w", 32: "l", 64: "q"}
BYTES = {8: 1, 16: 2, 32: 4, 64: 8}
rows = []


def add(name, text, regs, flags, mem=None, maps=()):
    r = ",".join(f"{k}=0x{x & (2 ** 64 - 1):x}" for k, x in regs.items())
    ents = []
    for a, v, n in (mem or []):
        ents.append(f"0x{a:x}=0x{v & ((1 << (8 * n)) - 1):0{2 * n}x}")
    for a, n in maps:
        ents.append(f"map=0x{a:x}+0x{n:x}")
    row = f"{name}\t{text}\t{r}\t{flags}"
    if ents:
        row += "\t" + ",".join(ents)
    rows.append(row)


def shape(k, n):
    """(text, address, base registers) of memory shape k for an n-byte operand."""
    if k == 0:
        return "8(%rdi)", HEAP + 0x108, {"rdi": HEAP + 0x100}
    if k == 1:
        return "3(%r12,%rbx,4)", HEAP + 0x17, {"r12": HEAP, "rbx": 5}
    a = PAGE - max(n // 2, 1)
    return f"{a - RSP0}(%rsp)", a, {}


FL = ["0000", "1111"]

# ---------------------------------------------------------------- mul / imul1 [m] at W8, W16
P8 = [(0, 0), (1, 1), (0xFF, 0xFF), (0x80, 0x80), (0x7F, 0x7F), (0x80, 0x7F), (0x10, 0x10),
      (0x0F, 0x11), (0xFF, 0x01), (0x02, 0x81)]
P16 = [(0, 0), (1, 1), (0xFFFF, 0xFFFF), (0x8000, 0x8000), (0x7FFF, 0x7FFF), (0x8000, 0x7FFF),
       (0x100, 0x100), (0xFF, 0x101), (0xFFFF, 1), (2, 0x8001)]
for op in ["mul", "imul"]:
    for w in [8, 16]:
        P = P8 if w == 8 else P16
        for k in [0, 1, 2]:
            for j, (a, m) in enumerate(P if k == 0 else P[2:6]):
                for fl in (FL if k == 0 else ["1111"]):
                    mt, addr, regs = shape(k, BYTES[w])
                    regs = dict(regs)
                    regs["rax"] = 0x1122334455667700 & ~((1 << w) - 1) | a
                    regs["rdx"] = 0xA5A5A5A5A5A5A5A5
                    add(f"{op}m{w}-s{k}-p{j}-{fl}-in", f"{op}{SFX[w]} {mt}", regs, fl,
                        [(addr, m, BYTES[w])])
        # an unmapped operand: every side faults
        add(f"{op}m{w}-fault-probe", f"{op}{SFX[w]} (%rdi)", {"rdi": HEAP + 0x3000}, "0000")

# ---------------------------------------------------------------- imul r16, [m] (, imm)
for j, (a, m) in enumerate(P16):
    for d, full in [("cx", "rcx"), ("r9w", "r9")]:
        regs = {"rdi": HEAP + 0x100, full: 0x7777777777770000 | a}
        add(f"imul16rm-p{j}-{d}-{FL[j % 2]}-in", f"imulw 8(%rdi), %{d}", regs, FL[j % 2],
            [(HEAP + 0x108, m, 2)])
add("imul16rm-dst-base-in", "imulw 8(%rdi), %di", {"rdi": HEAP + 0x100}, "1111",
    [(HEAP + 0x108, 0x1234, 2)])
for k in [1, 2]:
    mt, addr, regs = shape(k, 2)
    regs = dict(regs)
    regs["rsi"] = 0x00000000DEAD0123
    add(f"imul16rm-s{k}-in", f"imulw {mt}, %si", regs, "1111", [(addr, 0x8765, 2)])
IMMS = [3, -1, 127, -128, 300, -300, 32767, -32768, 0]
for im in IMMS:
    for j, m in enumerate([0x7FFF, 0x8000, 0xFFFF, 0x0123]):
        regs = {"rdi": HEAP + 0x100, "rcx": 0x5555555555555555}
        add(f"imul16rmi-{im}-m{j}-in".replace("--", "-m"), f"imulw ${im}, 8(%rdi), %cx", regs,
            FL[j % 2], [(HEAP + 0x108, m, 2)])
for k in [1, 2]:
    mt, addr, regs = shape(k, 2)
    for im in [-2, 1000]:
        regs2 = dict(regs)
        add(f"imul16rmi-s{k}-{im}-in".replace("--", "-m"), f"imulw ${im}, {mt}, %r10w", regs2,
            "1111", [(addr, 0x4321, 2)])

# ---------------------------------------------------------------- shld / shrd W16
CNT = [0, 1, 2, 7, 8, 15, 16, 17, 24, 31, 32, 33, 48, 63, 96, 127, 128, 255]
PAIRS16 = [(0x8899AABBCCDDEE7F, 0x0123456789AB80FF), (0x00000001F000F00F, 0xFFFFFFFF0000FFFF)]


def cnt_tag(c):
    return str(c).replace("-", "m")


for op in ["shld", "shrd"]:
    for kind in ["imm", "cl"]:
        cnts = CNT + ([-1, -128] if kind == "imm" else [])
        for c in cnts:
            for pi, fl in [(0, "0000"), (0, "1111"), (1, "1111")]:
                dv, sv = PAIRS16[pi]
                regs = {"rax": dv, "rbx": sv}
                if kind == "cl":
                    regs["rcx"] = 0xABCD1200 | (c & 0xFF)
                    text = f"{op}w %cl, %bx, %ax"
                else:
                    text = f"{op}w ${c}, %bx, %ax"
                add(f"{op}16r-{kind}-c{cnt_tag(c)}-p{pi}-{fl}-in", text, regs, fl)
        # REX registers, destination = source, cx as the destination of its own count
        for c in [1, 15, 16, 17, 31]:
            regs = {"r9": PAIRS16[0][0], "r10": PAIRS16[0][1]}
            if kind == "cl":
                regs["rcx"] = c
                add(f"{op}16r-{kind}-rex-c{c}-in", f"{op}w %cl, %r10w, %r9w", regs, "1111")
                add(f"{op}16r-{kind}-cxdst-c{c}-in", f"{op}w %cl, %r10w, %cx", regs, "1111")
            else:
                add(f"{op}16r-{kind}-rex-c{c}-in", f"{op}w ${c}, %r10w, %r9w", regs, "1111")
                add(f"{op}16r-{kind}-same-c{c}-in", f"{op}w ${c}, %r9w, %r9w", regs, "0000")
        # memory operand
        for c in cnts:
            for pi, fl in [(0, "0000"), (0, "1111"), (1, "1111")]:
                mv, sv = PAIRS16[pi]
                mt, addr, regs = shape(0, 2)
                regs = dict(regs)
                regs["rdx"] = sv
                if kind == "cl":
                    regs["rcx"] = 0xABCD1200 | (c & 0xFF)
                    text = f"{op}w %cl, %dx, {mt}"
                else:
                    text = f"{op}w ${c}, %dx, {mt}"
                add(f"{op}16m-{kind}-c{cnt_tag(c)}-p{pi}-{fl}-in", text, regs, fl,
                    [(addr, mv, 2)])
        for k in [1, 2]:
            for c in [1, 15, 16, 17, 31]:
                mt, addr, regs = shape(k, 2)
                regs = dict(regs)
                regs["r9"] = PAIRS16[1][1]
                if kind == "cl":
                    regs["rcx"] = c
                    text = f"{op}w %cl, %r9w, {mt}"
                else:
                    text = f"{op}w ${c}, %r9w, {mt}"
                add(f"{op}16m-{kind}-s{k}-c{c}-in", text, regs, "1111", [(addr, PAIRS16[1][0], 2)])

# ---------------------------------------------------------------- btc [m], imm8
for w in [16, 32, 64]:
    n = BYTES[w]
    for im in [0, 1, 7, 8, w - 1, w, w + 1, 128, 255, -1, -128]:
        for j, mv in enumerate([0, -1]):
            mt, addr, regs = shape(0, n)
            add(f"btcmi{w}-i{cnt_tag(im)}-v{j}-{FL[j]}-in", f"btc{SFX[w]} ${im}, {mt}", regs, FL[j],
                [(addr, mv, n)])
    for k in [1, 2]:
        for im in [3, w - 1]:
            mt, addr, regs = shape(k, n)
            add(f"btcmi{w}-s{k}-i{im}-in", f"btc{SFX[w]} ${im}, {mt}", regs, "1111",
                [(addr, 0x0123456789ABCDEF, n)])
    # the operand straddles the end of the heap: every side faults
    add(f"btcmi{w}-heapend-probe", f"btc{SFX[w]} $0, (%rdi)", {"rdi": HEAP + HEAPLEN - n // 2}, "0000")

# ---------------------------------------------------------------- btc [m], r (bit strings)
OFFS = {
    16: [0, 1, 7, 8, 15, 16, 17, 100, 1000, 0x7FFF, -1, -8, -9, -16, -17, -1000, -0x8000],
    32: [0, 1, 31, 32, 33, 1000, 1 << 20, 0x7FFFFFFF, -1, -32, -33, -1000, -(1 << 20), -(1 << 31)],
    64: [0, 1, 63, 64, 65, 1000, 1 << 34, 1 << 40, 1 << 62, -1, -64, -65, -1000, -(1 << 34),
         -(1 << 63)],
}
REGS = {16: ("cx", "rcx"), 32: ("ecx", "rcx"), 64: ("rcx", "rcx")}
CANON = 1 << 47


def maps_for(base, off, w):
    """Extra regions for the word Kraken accesses and the byte the model accesses, when they lie
    outside the heap and stack: the 4 KiB pages containing them (nothing for non-canonical or
    negative addresses, which then fault)."""
    n = BYTES[w]
    word = base + (off // w) * n
    byte = base + (off // 8)
    out = []
    for a in {word, word + n - 1, byte}:
        if not (0 < a < CANON):
            continue
        if HEAP <= a < HEAP + HEAPLEN or STACKLO <= a < STACKHI:
            continue
        pg = a & ~0xFFF
        if (pg, 0x1000) not in out:
            out.append((pg, 0x1000))
    return out


for w in [16, 32, 64]:
    d, full = REGS[w]
    junk = 0xDEAD0000_00000000 if w == 32 else (0xDEADBEEF_00000000 if w == 16 else 0)
    for i, off in enumerate(OFFS[w]):
        for j in [0, 1]:
            base = HEAP + 0x800
            regs = {"rdi": base, full: junk | (off & ((1 << w) - 1)) | (0xBEEF0000 if w == 16 else 0)}
            tag = f"{'m' if off < 0 else ''}{abs(off):x}"
            fits = 0 < base + (off // 8) < CANON
            add(f"btcmr{w}-o{tag}-{FL[j]}-{'in' if fits else 'probe'}", f"btc{SFX[w]} %{d}, (%rdi)",
                regs, FL[j], maps=maps_for(base, off, w))
    # the offset register is the index register of the operand
    add(f"btcmr{w}-idx-in", f"btc{SFX[w]} %{REGS[w][0].replace('c', 'b', 1) if w != 64 else 'rbx'},"
        f" 3(%r12,%rbx,4)", {"r12": HEAP, "rbx": 5}, "1111")
    # an operand straddling the stack page boundary, small offsets
    for off in [0, w - 1, -1]:
        mt, addr, regs = shape(2, BYTES[w])
        regs = dict(regs)
        regs["rsi"] = off & ((1 << w) - 1)
        si = {16: "si", 32: "esi", 64: "rsi"}[w]
        add(f"btcmr{w}-s2-o{off}-in".replace("-o-", "-om"), f"btc{SFX[w]} %{si}, {mt}", regs, "0000")
    # Kraken's word straddles the end of the heap, the model's byte does not
    n = BYTES[w]
    add(f"btcmr{w}-heapend-probe", f"btc{SFX[w]} %{d}, (%rdi)", {"rdi": HEAP + HEAPLEN - 1}, "0000")
    # ... and the start of the heap, with a negative offset
    add(f"btcmr{w}-heapstart-probe", f"btc{SFX[w]} %{d}, (%rdi)",
        {"rdi": HEAP + 1, "rcx": (-1) & ((1 << w) - 1)}, "0000")

# ---------------------------------------------------------------- address size 32
LOW = 0x700000
add("btca32-reg-probe", "{a32} btcl %ecx, (%eax)", {"rax": LOW + 0x10, "rcx": 0x40}, "0000",
    maps=[(LOW, 0x1000)])
add("btca32-reg-hi-probe", "{a32} btcl %ecx, (%eax)", {"rax": 0xDEAD000000000000 | (LOW + 0x10),
    "rcx": 0x41}, "1111", maps=[(LOW, 0x1000)])
add("btca32-reg-neg-probe", "{a32} btcl %ecx, (%eax)", {"rax": LOW + 0x10, "rcx": (-0x41) & 0xFFFFFFFF},
    "0000", maps=[(LOW, 0x1000)])
# a negative bit offset below address 0: the CPU wraps to 0xFFFFFFF0 (address size 32)
add("btca32-reg-wrapdown-probe", "{a32} btcl %ecx, (%eax)", {"rax": 0x10, "rcx": (-0x100) & 0xFFFFFFFF},
    "0000", maps=[(0xFFFFF000, 0x1000)])
add("btca32-regw-wrapdown-probe", "{a32} btcw %cx, (%eax)", {"rax": 0x10, "rcx": (-0x100) & 0xFFFF},
    "0000", maps=[(0xFFFFF000, 0x1000)])
# a positive bit offset above 2^32: the CPU wraps to 0x10010
add("btca32-reg-wrapup-probe", "{a32} btcl %ecx, (%eax)",
    {"rax": 0xFFFFFFF0, "rcx": 8 * (0x10010 + 0x10)}, "0000",
    maps=[(0xFFFFF000, 0x1000), (0x10000, 0x1000)])
add("btca32-imm-probe", "{a32} btcl $5, (%eax)", {"rax": LOW + 0x10}, "1111", maps=[(LOW, 0x1000)])
add("btca32-imm-hi-probe", "{a32} btcq $63, (%eax)", {"rax": 0xFFFF000000000000 | (LOW + 0x10)},
    "0000", maps=[(LOW, 0x1000)])

with open(__file__.rsplit("/", 1)[0] + "/cases.tsv", "w") as f:
    f.write("# Stage T4 hardware cases (generated by gen.py; see its docstring)\n")
    f.write("\n".join(rows) + "\n")
print(len(rows), "cases")
