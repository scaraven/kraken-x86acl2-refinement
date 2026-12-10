#!/usr/bin/env python3
"""Stage T1 (round 3): `xchg` vectors for RunCases.lean. Writes cases.tsv.

Families (case name prefix):
* `rr8`: `xchg %a, %b` at 8 bits for every ordered pair (equal registers included) of al cl dl bl,
  ah ch dh bh, bpl sil dil (empty REX), r8b r9b r12b r15b (spl is in `rrsp`), except a high-byte
  register with a register that needs REX (no encoding); default hint (`86 /r`, reg = a, rm = b)
  and `hint=swap` (reg = b, rm = a).
* `rr16`, `rr32`, `rr64`: every ordered pair of the 15 registers other than rsp, default hint
  (`90+r` when one operand is the accumulator, else `87 /r`); `hint=swap` for the pairs of
  rcx rdx rbx rbp rsi r8 r9 r12 r13 r15 and every accumulator pair; `hint=noacc` for every pair with
  the accumulator (`87 /r` in place of `90+r`).
* `rrsp`: rsp at every width against rax, rcx and r9 (both orders, all hints).
* `mem<w>`: `xchg %r, M` (and the same instruction written `xchg M, %r`) at 8-64 bits, M in
  A `8(%rdi)` (rdi = heap + 0x100), B `3(%r12,%rbx,4)` (r12 = heap, rbx = 5), C `D(%rsp)` straddling
  the stack page boundary 0x7ffecafee000, D `-0x10(%r13,%r9,8)` (REX.B, REX.X, negative disp), with
  the register operand in turn the accumulator, a high byte, a REX register.
* `alias<w>`: the register operand is the base or the index of the address (`xchg %r12, 8(%r12)`,
  `xchg %rbx, 3(%r12,%rbx,4)`, `xchg %rsp, 0x10(%rsp)`, `xchg %ah, 8(%rax)`, `xchg %r12b, ...`):
  the address must be computed from the register's value before the exchange, in all three.
* `mode<w>`: the other addressing modes (S7's): rip-relative `F@GOTPCREL(%rip)`, absolute
  `0x600000`, index-only `0x10(,%rcx,1)`, `-0x8(,%r13,8)`; address size 32 `0x3(%edi)`
  (upper half of rdi set), `-0x4(%esi,%r8d,4)`, `{a32} 0x600000`, `0x600010(,%ebp,1)` (wraps).
* `malias<w>` (pass 2): those modes with the register operand the base or the index of the address
  (`xchg %rcx, 0x10(,%rcx,1)`, `xchg %r13, -0x8(,%r13,8)`, `xchg %rdi, (%edi)`,
  `xchg %r8, -0x4(%esi,%r8d,4)`, `xchg %rsi, -0x4(%esi,%r8d,4)`, `xchg %rbp, 0x600010(,%ebp,1)`
  and their narrower registers): at address size 32 the address is the 32-bit sum of the full
  registers' low halves, computed before the exchange.
* `flags` (close-out): one vector per encoding shape (86/87 /r, `swap`, `90+r`, `90`, `66 90`,
  `87 c0`, both hints, memory, rip-relative, address size 32) started with CF ZF SF OF = 1111,
  1010 and 0101 (every other family starts with them clear): `xchg` must leave them as they were.
* `both<w>` (close-out): `hint=swap,hint=noacc` together on every pair with the accumulator
  (`87 /r` with the fields exchanged).
* `set-<family>` (round-3 integration): every vector of every other family (not `flags`) again,
  started with CF ZF SF OF = 1111, so that every family shows `xchg` keeps set flags.
Register values are distinct per register with bytes set in every lane, so a missed zero-extension,
a merge into the wrong byte or a missed write shows. Memory operands are written by the fifth
column. Usage: python3 -I test/hw/t1/gen.py > test/hw/t1/cases.tsv
"""
HEAP = 0x7FFE00001000
RSP0 = 0x7FFECAFEE1F8
PAGE = 0x7FFECAFEE000
GOT = 0x600000
R64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
N16 = "ax cx dx bx sp bp si di r8w r9w r10w r11w r12w r13w r14w r15w".split()
N32 = "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d".split()
NAMES = {16: N16, 32: N32, 64: R64}
SFX = {8: "b", 16: "w", 32: "l", 64: "q"}
BYTES = {8: 1, 16: 2, 32: 4, 64: 8}
VAL = {r: (0x0101010101010101 * (0x11 * ((i % 15) + 1)) ^ (0x8000000000000000 if i % 2 else 0)
           ^ (0x80 << (8 * (i % 7)))) & 0xFFFFFFFFFFFFFFFF
       for i, r in enumerate(R64) if r != "rsp"}
BASEREGS = ",".join(f"{k}=0x{v:x}" for k, v in VAL.items())
HI = ["ah", "ch", "dh", "bh"]
REX8 = ["spl", "bpl", "sil", "dil", "r8b", "r9b", "r12b", "r15b"]
W8 = ["al", "cl", "dl", "bl"] + HI + REX8
rows = []


def regs_with(extra):
    d = dict(VAL)
    d.update(extra)
    return ",".join(f"{k}=0x{v & 0xFFFFFFFFFFFFFFFF:x}" for k, v in d.items())


def add(name, text, regs, flags="0000", fifth=""):
    rows.append(f"{name}\t{text}\t{regs}\t{flags}" + (f"\t{fifth}" if fifth else ""))


# register-register, 8 bits
for a in W8:
    for b in W8:
        if (a in HI and b in REX8) or (b in HI and a in REX8):
            continue
        if "spl" in (a, b):
            continue   # spl is rsp's low byte; the rrsp family covers rsp
        add(f"rr8_{a}_{b}", f"xchg %{a}, %{b}", BASEREGS)
        add(f"rr8_{a}_{b}_swap", f"xchg %{a}, %{b}", BASEREGS, fifth="hint=swap")
SWAPSET = {"rcx", "rdx", "rbx", "rbp", "rsi", "r8", "r9", "r12", "r13", "r15"}
for w in (16, 32, 64):
    nm = NAMES[w]
    for i, a in enumerate(R64):
        for j, b in enumerate(R64):
            if "rsp" in (a, b):
                continue
            base = f"rr{w}_{a}_{b}"
            add(base, f"xchg %{nm[i]}, %{nm[j]}", BASEREGS)
            acc = "rax" in (a, b)
            if acc or (a in SWAPSET and b in SWAPSET):
                add(base + "_swap", f"xchg %{nm[i]}, %{nm[j]}", BASEREGS, fifth="hint=swap")
            if acc:
                add(base + "_noacc", f"xchg %{nm[i]}, %{nm[j]}", BASEREGS, fifth="hint=noacc")
# rsp against rax, rcx, r9 at every width (the 8-bit low byte of rsp is spl)
for w in (8, 16, 32, 64):
    for o in ("rax", "rcx", "r9"):
        if w == 8:
            sp, other = "spl", {"rax": "al", "rcx": "cl", "r9": "r9b"}[o]
        else:
            sp, other = NAMES[w][4], NAMES[w][R64.index(o)]
        for (x, y) in ((sp, other), (other, sp)):
            for hint in ("", "hint=swap", "hint=noacc"):
                add(f"rrsp{w}_{x}_{y}" + (f"_{hint[5:]}" if hint else ""), f"xchg %{x}, %{y}",
                    BASEREGS, fifth=hint)


def mem_shapes(w):
    """(tag, operand text, address, extra registers)."""
    n = BYTES[w]
    c = PAGE - n // 2 - (1 if w == 8 else 0)
    return [("A", "8(%rdi)", HEAP + 0x108, {"rdi": HEAP + 0x100}),
            ("B", "3(%r12,%rbx,4)", HEAP + 0x17, {"r12": HEAP, "rbx": 5}),
            ("C", f"{c - RSP0}(%rsp)", c, {}),
            ("D", "-0x10(%r13,%r9,8)", HEAP + 0x200 - 0x10 + 8 * 3,
             {"r13": HEAP + 0x200, "r9": 3})]


MVAL = 0x8899AABBCCDDEE7F
REGM = {8: ["al", "ah", "r10b", "dil"], 16: ["ax", "r10w", "si"], 32: ["eax", "r10d", "esi"],
        64: ["rax", "r10", "rsi"]}


def memv(a, w):
    n = BYTES[w]
    return f"0x{a:x}=0x{MVAL & ((1 << (8 * n)) - 1):0{2 * n}x}"


for w in (8, 16, 32, 64):
    for tag, mt, a, ex in mem_shapes(w):
        for r in REGM[w]:
            if r in HI and tag in ("B", "D"):
                continue   # REX needed by the address: no encoding with ah..bh
            regs = regs_with(ex)
            add(f"mem{w}_{tag}_{r}", f"xchg{SFX[w]} %{r}, {mt}", regs, fifth=memv(a, w))
            add(f"mem{w}_{tag}_{r}_rev", f"xchg{SFX[w]} {mt}, %{r}", regs, fifth=memv(a, w))
# aliasing: the register operand is (part of) the base or index register
ALIAS = [
    # (name, text, extra regs, address)
    ("base64", "xchgq %r12, 8(%r12)", {"r12": HEAP}, HEAP + 8, 64),
    ("base32", "xchgl %r12d, 8(%r12)", {"r12": HEAP}, HEAP + 8, 32),
    ("base16", "xchgw %r12w, 8(%r12)", {"r12": HEAP}, HEAP + 8, 16),
    ("base8", "xchgb %r12b, 8(%r12)", {"r12": HEAP}, HEAP + 8, 8),
    ("base8hi", "xchgb %ah, 8(%rax)", {"rax": HEAP}, HEAP + 8, 8),
    ("base8lo", "xchgb %al, 8(%rax)", {"rax": HEAP}, HEAP + 8, 8),
    ("index64", "xchgq %rbx, 3(%r12,%rbx,4)", {"r12": HEAP, "rbx": 5}, HEAP + 0x17, 64),
    ("index32", "xchgl %ebx, 3(%r12,%rbx,4)", {"r12": HEAP, "rbx": 5}, HEAP + 0x17, 32),
    ("index16", "xchgw %bx, 3(%r12,%rbx,4)", {"r12": HEAP, "rbx": 5}, HEAP + 0x17, 16),
    ("index8", "xchgb %bl, 3(%r12,%rbx,4)", {"r12": HEAP, "rbx": 5}, HEAP + 0x17, 8),
    ("both64", "xchgq %rcx, 0x10(%rcx,%rcx,1)", {"rcx": HEAP + 0x80}, 2 * (HEAP + 0x80) + 0x10, 64),
    ("rsp64", "xchgq %rsp, 0x10(%rsp)", {}, RSP0 + 0x10, 64),
    ("rsp64b", "xchgq %rsp, (%rsp)", {}, RSP0, 64),
    ("rsp32", "xchgl %esp, 0x10(%rsp)", {}, RSP0 + 0x10, 32),
    ("rsp16", "xchgw %sp, 0x10(%rsp)", {}, RSP0 + 0x10, 16),
    ("rsp8", "xchgb %spl, 0x10(%rsp)", {}, RSP0 + 0x10, 8),
    ("rbp64", "xchgq %rbp, 0x20(%rbp)", {"rbp": HEAP + 0x40}, HEAP + 0x60, 64),
    ("r13_32", "xchgl %r13d, (%r13)", {"r13": HEAP + 0x40}, HEAP + 0x40, 32),
]
for name, text, ex, a, w in ALIAS:
    if name == "both64":
        continue   # 2 * heap is not mapped; replaced by the next line
    add(f"alias{w}_{name}", text, regs_with(ex), fifth=memv(a, w))
add("alias64_both", "xchgq %rcx, 0x10(%rdx,%rcx,1)", regs_with({"rcx": 0x80, "rdx": HEAP}),
    fifth=memv(HEAP + 0x90, 64))
# the other addressing modes (stage S7's operands)
MODES = [
    ("rip", "F@GOTPCREL(%rip)", {}, GOT, "got"),
    ("abs", "0x600000", {}, GOT, "got"),
    ("ix1", "0x10(,%rcx,1)", {"rcx": HEAP}, HEAP + 0x10, None),
    ("ix8x", "-0x8(,%r13,8)", {"r13": HEAP // 8 + 4}, HEAP + 0x18, None),
    ("a32b", "0x3(%edi)", {"rdi": 0xFFFFFFFF00600000}, GOT + 3, "got"),
    ("a32i", "-0x4(%esi,%r8d,4)", {"rsi": 0x5FFFF0, "r8": 0xFFFFFFFF00000005}, GOT, "got"),
    ("a32n", "{a32} 0x600000", {}, GOT, "got"),
    ("a32x", "0x600010(,%ebp,1)", {"rbp": 0xFFFFFFFFFFFFFFF0}, GOT, "got"),
]
for w in (8, 16, 32, 64):
    r = {8: "dl", 16: "dx", 32: "edx", 64: "rdx"}[w]
    for tag, mt, ex, a, got in MODES:
        if tag == "a32b" and w == 64:
            mt, a = "(%edi)", GOT   # only the 8-byte GOT slot is mapped
        if tag == "a32b" and w == 32:
            mt, a = "0x2(%edi)", GOT + 2
        if got:
            # the GOT slot's bytes are lockstep3's (the address of F); no fifth-column write
            add(f"mode{w}_{tag}", (f"{{a32}} xchg{SFX[w]} %{r}, 0x600000" if tag == "a32n"
                                   else f"xchg{SFX[w]} %{r}, {mt}"), regs_with(ex), fifth="got")
        else:
            add(f"mode{w}_{tag}", f"xchg{SFX[w]} %{r}, {mt}", regs_with(ex), fifth=memv(a, w))

# pass 2: the other modes with the register operand the base or the index of the address
MREG = {"rcx": ["cl", "cx", "ecx", "rcx"], "r13": ["r13b", "r13w", "r13d", "r13"],
        "rdi": ["dil", "di", "edi", "rdi"], "r8": ["r8b", "r8w", "r8d", "r8"],
        "rsi": ["sil", "si", "esi", "rsi"], "rbp": ["bpl", "bp", "ebp", "rbp"]}
MALIAS = [
    ("ix1", "rcx", "0x10(,%rcx,1)", {"rcx": HEAP}, HEAP + 0x10, None),
    ("ix8x", "r13", "-0x8(,%r13,8)", {"r13": HEAP // 8 + 4}, HEAP + 0x18, None),
    ("a32b", "rdi", "(%edi)", {"rdi": 0xFFFFFFFF00600000}, GOT, "got"),
    ("a32i", "r8", "-0x4(%esi,%r8d,4)", {"rsi": 0x5FFFF0, "r8": 0xFFFFFFFF00000005}, GOT, "got"),
    ("a32ib", "rsi", "-0x4(%esi,%r8d,4)", {"rsi": 0x5FFFF0, "r8": 0xFFFFFFFF00000005}, GOT, "got"),
    ("a32x", "rbp", "0x600010(,%ebp,1)", {"rbp": 0xFFFFFFFFFFFFFFF0}, GOT, "got"),
]
for i, w in enumerate((8, 16, 32, 64)):
    for tag, base, mt, ex, a, got in MALIAS:
        r = MREG[base][i]
        add(f"malias{w}_{tag}", f"xchg{SFX[w]} %{r}, {mt}", regs_with(ex),
            fifth="got" if got else memv(a, w))

# close-out: start flags set (every other vector starts with CF ZF SF OF clear), so an `xchg`
# that cleared a flag shows; and both hints at once on the accumulator pairs
FLROWS = [
    ("rr8hl", "xchg %ah, %al", BASEREGS, ""), ("rr8x", "xchg %cl, %r9b", BASEREGS, ""),
    ("rr16", "xchg %cx, %dx", BASEREGS, ""), ("rr32", "xchg %ecx, %r12d", BASEREGS, ""),
    ("rr64", "xchg %rsi, %r13", BASEREGS, ""), ("acc16", "xchg %ax, %cx", BASEREGS, ""),
    ("acc32", "xchg %r9d, %eax", BASEREGS, ""), ("acc64", "xchg %rax, %r15", BASEREGS, ""),
    ("nop64", "xchg %rax, %rax", BASEREGS, ""), ("nop16", "xchg %ax, %ax", BASEREGS, ""),
    ("eaxeax", "xchg %eax, %eax", BASEREGS, ""),
    ("swap64", "xchg %rcx, %rdx", BASEREGS, "hint=swap"),
    ("both64", "xchg %rax, %rbx", BASEREGS, "hint=swap,hint=noacc"),
    ("mem8", "xchgb %ah, 8(%rdi)", regs_with({"rdi": HEAP + 0x100}), memv(HEAP + 0x108, 8)),
    ("mem16", "xchgw %r10w, 8(%rdi)", regs_with({"rdi": HEAP + 0x100}), memv(HEAP + 0x108, 16)),
    ("mem32", "xchgl %esi, 8(%rdi)", regs_with({"rdi": HEAP + 0x100}), memv(HEAP + 0x108, 32)),
    ("mem64", "xchgq %rax, 3(%r12,%rbx,4)", regs_with({"r12": HEAP, "rbx": 5}),
     memv(HEAP + 0x17, 64)),
    ("rip64", "xchgq %rdx, F@GOTPCREL(%rip)", BASEREGS, "got"),
    ("a32w32", "xchgl %edx, -0x4(%esi,%r8d,4)",
     regs_with({"rsi": 0x5FFFF0, "r8": 0xFFFFFFFF00000005}), "got"),
]
for fl in ("1111", "1010", "0101"):
    for tag, text, regs, fifth in FLROWS:
        add(f"flags_{tag}_{fl}", text, regs, flags=fl, fifth=fifth)
for w in (16, 32, 64):
    nm = NAMES[w]
    for j, b in enumerate(R64):
        if b == "rsp":
            continue
        for (x, y) in ((nm[0], nm[j]), (nm[j], nm[0])) if b != "rax" else ((nm[0], nm[0]),):
            add(f"both{w}_{x}_{y}", f"xchg %{x}, %{y}", BASEREGS, fifth="hint=swap,hint=noacc")

# integration: every family again with CF ZF SF OF set
for r in [r for r in rows if not r.startswith("flags_")]:
    f = r.split("\t")
    f[0], f[3] = "set-" + f[0], "1111"
    rows.append("\t".join(f))

print(__doc__.strip().replace("\n", "\n# ").join(["# ", ""]))
print("\n".join(rows))
