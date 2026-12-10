#!/usr/bin/env python3
"""Writes cases.tsv: the stage T3 hardware sweep (doc/design/EXTEND-3.md "Stage T3 as landed"),
the narrow and small register forms left by round 2 (EXTEND-2 S6 "Not done"), for RunCases.lean.
Case names are `<cell>-<detail>`; `<cell>` is the residue cell, so summarize.py counts per cell.
Every 64-bit register starts with nonzero bits above the operand (`UP`), so a write that clobbers
them, or fails to merge, shows. S6's sweep (test/hw/s6/) already ran the register cells with the
default hint; this sweep adds the register pairs S6 did not run (high bytes against the REX
registers that admit them, `spl`/`bpl`/`sil`/`dil`, `r15`), the G-E/E-G encodings under
`hint=swap`, the memory forms, and the stack forms.
* `movsx r16<-r8`, `movzx r16<-r8`, `movzx r64<-r8`, `movzx r64<-r16`; `movsx`/`movzx r16<-[m8]`.
* `mov` W8/W16 r,r (`88`/`89`, and `8a`/`8b` under `hint=swap`), r,imm (`b0+r`, `66 b8+r`),
  r,[m] loads (`8a`, `66 8b`).
* `cmovcc` W16 r,r and r,[m] (taken and skipped, all 16 condition codes).
* `bt` W16 with a register and an imm8 offset.
* `lea r16`.
* `setcc [m8]`: all 16 condition codes, base+disp and base+index.
* `push`/`pop` W16 (`66 50+r`, `66 58+r`): rsp moves by 2; `sp` itself as the operand.
Memory: the data page at 0x7ffe00001000 (r12, r13) and the stack (rsp), as s5/ does.
"""
rows = []
UP = 0xDEADBEEFCAFE0000
D = 0x7FFE00001000


def add(name, text, regs, flags="0000", mem=""):
    r = ",".join(f"{k}=0x{v:x}" for k, v in regs.items())
    rows.append(f"{name}\t{text}\t{r}\t{flags}" + (f"\t{mem}" if mem else ""))


FULL = {}
for r64, l8, l16 in [("rax", "al", "ax"), ("rbx", "bl", "bx"), ("rcx", "cl", "cx"), ("rdx", "dl", "dx"),
                     ("rsi", "sil", "si"), ("rdi", "dil", "di"), ("rbp", "bpl", "bp"), ("rsp", "spl", "sp")]:
    FULL[l8] = r64; FULL[l16] = r64; FULL[r64] = r64
for n in range(8, 16):
    FULL[f"r{n}b"] = f"r{n}"; FULL[f"r{n}w"] = f"r{n}"; FULL[f"r{n}"] = f"r{n}"
for h, r64 in [("ah", "rax"), ("bh", "rbx"), ("ch", "rcx"), ("dh", "rdx")]:
    FULL[h] = r64
HIGH = {"ah", "bh", "ch", "dh"}
B8 = {"al", "bl", "cl", "dl", "sil", "dil", "bpl", "spl"} | {f"r{n}b" for n in range(8, 16)}


def put(regs, r, v):
    f = FULL[r]
    cur = regs.get(f, UP | 0x5A5A)
    if r in HIGH:
        cur = (cur & ~0xFF00) | ((v & 0xFF) << 8)
    elif r in B8:
        cur = (cur & ~0xFF) | (v & 0xFF)
    elif r == f:
        cur = v
    else:
        cur = (cur & ~0xFFFF) | (v & 0xFFFF)
    regs[f] = cur
    return regs


# ---------------------------------------------------------------- movsx / movzx, registers
V8 = [0, 1, 0x7F, 0x80, 0xFF, 0xA5]
P16_8 = [("bx", "al"), ("bx", "ah"), ("cx", "bh"), ("ax", "ah"), ("r9w", "sil"), ("si", "dil"),
         ("r15w", "spl"), ("bp", "r15b"), ("ax", "al"), ("dx", "dh")]
for v in V8:
    for d, s in P16_8:
        add(f"movsx16_8-{v:x}-{d}{s}", f"movsbw %{s}, %{d}", put({}, s, v))
        add(f"movzx16_8-{v:x}-{d}{s}", f"movzbw %{s}, %{d}", put({}, s, v))
    for d, s in [("rbx", "al"), ("r15", "spl"), ("rax", "al"), ("r12", "r10b"), ("rsi", "dil"),
                 ("rdi", "bpl")]:
        add(f"movzx64_8-{v:x}-{d}{s}", f"movzbq %{s}, %{d}", put({}, s, v))
for v in [0, 1, 0x7FFF, 0x8000, 0xFFFF, 0xA53C]:
    for d, s in [("rbx", "ax"), ("r9", "si"), ("rax", "ax"), ("r15", "r10w"), ("rsp", "bp")][:4]:
        add(f"movzx64_16-{v:x}-{d}{s}", f"movzwq %{s}, %{d}", put({}, s, v))
    add(f"movzx64_16-{v:x}-rbpsp", "movzwq %sp, %rbp", {"rbp": UP})

# ---------------------------------------------------------------- movsx / movzx r16 <- [m8]
for v in [0, 0x7F, 0x80, 0xFF]:
    add(f"movsx16_8m-{v:x}-bd", "movsbw 8(%r12), %bx", {"r12": D, "rbx": UP}, mem=f"0x{D + 8:x}=0x{v:02x}")
    add(f"movzx16_8m-{v:x}-bd", "movzbw 8(%r12), %bx", {"r12": D, "rbx": UP}, mem=f"0x{D + 8:x}=0x{v:02x}")
    add(f"movsx16_8m-{v:x}-bi", "movsbw -3(%r12,%rcx,4), %r9w", {"r12": D, "rcx": 3, "r9": UP},
        mem=f"0x{D + 9:x}=0x{v:02x}")
    add(f"movzx16_8m-{v:x}-bi", "movzbw -3(%r12,%rcx,4), %r9w", {"r12": D, "rcx": 3, "r9": UP},
        mem=f"0x{D + 9:x}=0x{v:02x}")
add("movsx16_8m-rsp", "movsbw 5(%rsp), %ax", {"rax": UP})
add("movzx16_8m-rsp", "movzbw 5(%rsp), %ax", {"rax": UP})

# ---------------------------------------------------------------- mov W8/W16 r,r, r,imm, r,[m]
PR8 = [("bl", "ah"), ("ah", "bl"), ("bh", "ch"), ("dh", "ah"), ("sil", "dil"), ("r9b", "al"),
       ("al", "r10b"), ("al", "al"), ("ah", "ah"), ("spl", "r15b"), ("r12b", "bpl")]
PR16 = [("bx", "ax"), ("r9w", "si"), ("ax", "r10w"), ("ax", "ax"), ("sp", "r15w"), ("r12w", "bp")]
for w, prs, vals, suf in [(8, PR8, [0, 0x80, 0xFF, 0xA5], "b"), (16, PR16, [0, 0x80, 0xFFFF, 0xA53C], "w")]:
    for v in vals:
        for d, s in prs:
            regs = put({}, s, v)
            add(f"mov{w}rr-{v:x}-{d}{s}", f"mov{suf} %{s}, %{d}", dict(regs))
            if v == vals[-1]:
                add(f"mov{w}rr-{v:x}-{d}{s}-swap", f"mov{suf} %{s}, %{d}", dict(regs), mem="hint=swap")
for d in ["al", "ah", "bh", "ch", "dh", "sil", "spl", "r9b", "r15b"]:
    for im in [0, 0x7F, 0x80, 0xFF]:
        add(f"mov8ri-{d}-{im:x}", f"movb ${im}, %{d}", put({}, d, 0x5A))
for d in ["ax", "bx", "si", "sp", "r9w", "r15w"]:
    for im in [0, 0x7F, 0x80, 0xFF, 0x1234, 0xFFFF, 0x8000]:
        add(f"mov16ri-{d}-{im:x}", f"movw ${im}, %{d}", put({}, d, 0x5A5A))
for v in [0, 0x7F, 0x80, 0xFF]:
    for d in ["al", "sil", "r9b"]:
        add(f"mov8rm-{v:x}-{d}-bd", f"movb 8(%r12), %{d}", {"r12": D}, mem=f"0x{D + 8:x}=0x{v:02x}")
    # `ah`..`bh` forbid a REX prefix, so the base is a legacy register
    for d in ["ah", "bh"]:
        add(f"mov8rm-{v:x}-{d}-bd", f"movb 8(%rsi), %{d}", {"rsi": D}, mem=f"0x{D + 8:x}=0x{v:02x}")
        add(f"mov8rm-{v:x}-{d}-bi", f"movb 2(%rsi,%rdi,2), %{d}", {"rsi": D, "rdi": 3},
            mem=f"0x{D + 8:x}=0x{v:02x}")
    add(f"mov8rm-{v:x}-bi", "movb -3(%r12,%rcx,4), %dl", {"r12": D, "rcx": 3}, mem=f"0x{D + 9:x}=0x{v:02x}")
    add(f"mov8rm-{v:x}-r13", "movb 1(%r13,%r14,1), %r15b", {"r13": D, "r14": 0x20},
        mem=f"0x{D + 0x21:x}=0x{v:02x}")
for v in [0, 0x7FFF, 0x8000, 0xFFFF, 0xA53C]:
    for d in ["ax", "si", "r9w"]:
        add(f"mov16rm-{v:x}-{d}-bd", f"movw 8(%r12), %{d}", {"r12": D}, mem=f"0x{D + 8:x}=0x{v:04x}")
    add(f"mov16rm-{v:x}-bi", "movw -6(%r12,%rbx,8), %r14w", {"r12": D, "rbx": 2}, mem=f"0x{D + 10:x}=0x{v:04x}")
add("mov8rm-rsp", "movb 3(%rsp), %cl", {})
add("mov16rm-rsp", "movw 6(%rsp), %bp", {})
add("mov8rm-swap", "movb 8(%r12), %al", {"r12": D}, mem=f"0x{D + 8:x}=0x81,hint=swap")

# ---------------------------------------------------------------- cmovcc W16 r,r and r,[m]
CCS = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
FLS = ["0000", "1000", "0100", "0010", "0001", "0011", "1111"]
for cc in CCS:
    for fl in FLS:
        for d, s in [("ax", "bx"), ("r9w", "r10w"), ("sp", "r15w")]:
            if d != "ax" and fl not in ("0000", "1111"):
                continue
            add(f"cmov16-{cc}-{fl}-{d}", f"cmov{cc}w %{s}, %{d}", put(put({}, d, 0x1111), s, 0xBEEF), fl)
        add(f"cmov16m-{cc}-{fl}-bd", f"cmov{cc}w 8(%r12), %cx", {"r12": D, "rcx": UP | 0x1111}, fl,
            mem=f"0x{D + 8:x}=0xbeef")
        if fl in ("0000", "1111"):
            add(f"cmov16m-{cc}-{fl}-bi", f"cmov{cc}w -2(%r12,%rdx,2), %r11w", {"r12": D, "rdx": 5, "r11": UP},
                fl, mem=f"0x{D + 8:x}=0x8001")
add("cmov16m-rsp", "cmovew 6(%rsp), %si", {"rsi": UP}, "0100")

# ---------------------------------------------------------------- bt W16
for base in [0x0001, 0x8000, 0xAAAA, 0x5555]:
    for off in [0, 1, 15, 16, 17, 31, 0x7FFF, 0x8000, 0xFFFF, 0x10F]:
        add(f"bt16r-{base:x}-{off:x}", "btw %bx, %ax", put(put({}, "ax", base), "bx", off), "0110")
        add(f"bt16r-{base:x}-{off:x}-rex", "btw %r10w, %r15w", put(put({}, "r15w", base), "r10w", off), "1001")
    for off in [0, 1, 15, 16, 17, 31, 128, 255]:
        add(f"bt16i-{base:x}-{off}", f"btw ${off}, %si", put({}, "si", base), "0110")
        add(f"bt16i-{base:x}-{off}-rex", f"btw ${off}, %r9w", put({}, "r9w", base), "1001")
add("bt16r-self", "btw %ax, %ax", {"rax": UP | 0x0013})
add("bt16r-sp", "btw %sp, %bp", {"rbp": UP | 0x0013})

# ---------------------------------------------------------------- lea r16
LEA = [("8(%rax)", {"rax": 0x1234}), ("-8(%rax)", {"rax": 0x10004}), ("0x7fff(%rax)", {"rax": 0xFFFF}),
       ("(%rax,%rbx,4)", {"rax": 0xFFF0, "rbx": 0x4005}), ("16(%rax,%rbx,8)", {"rax": UP, "rbx": 3}),
       ("(%r9,%r10,2)", {"r9": 0xABCDEF, "r10": 0x123}), ("-1(%r13)", {"r13": 0}),
       ("0x10(%rsp)", {}), ("(%rbp,%r12,1)", {"rbp": 0xFFFF, "r12": 0xFFFF})]
for li, (m, regs) in enumerate(LEA):
    for d in ["cx", "r11w", "ax", "sp"]:
        add(f"lea16-{li}-{d}", f"leaw {m}, %{d}", dict(regs, **{FULL[d]: regs.get(FULL[d], UP)}))

# ---------------------------------------------------------------- setcc [m8]
for cc in CCS:
    for fl in FLS:
        add(f"setccm-{cc}-{fl}-bd", f"set{cc} 8(%r12)", {"r12": D}, fl, mem=f"0x{D + 8:x}=0x5a5a")
    add(f"setccm-{cc}-bi", f"set{cc} -1(%r13,%rcx,8)", {"r13": D, "rcx": 2}, "1111", mem=f"0x{D + 15:x}=0xa5a5")
add("setccm-rsp", "sete 7(%rsp)", {}, "0100")

# ---------------------------------------------------------------- push / pop W16
for r, v in [("ax", 0xBEEF), ("r9w", 0x1234), ("bx", 0x8000), ("r15w", 0xFFFF), ("bp", 0x0001)]:
    add(f"push16-{r}", f"pushw %{r}", put({}, r, v))
    add(f"pop16-{r}", f"popw %{r}", put({}, r, v))
add("push16-sp", "pushw %sp", {})
add("pop16-sp", "popw %sp", {})

print("# T3 hardware sweep (generated by gen.py; EXTEND-3 'Stage T3 as landed')")
print("\n".join(rows))
