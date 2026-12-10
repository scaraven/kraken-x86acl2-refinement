#!/usr/bin/env python3
"""Stage T3 pass 2, second batch: vectors for the forms added after p2 (test/hw/t3/p2).
Writes cases.tsv (for RunCases.lean).
* `mov byte [m], r8` from every high byte (ah, bh, ch, dh), from REX-only low bytes (sil, r9b)
  and from al (`[REX] 88 /r`), on STORE_MODES (`bd`, `ix1`, `ix8x`, `ix2x`) and NOREX_MODES
  (`bd0`, `bix0`). A high byte cannot be encoded with a REX prefix, so the high bytes skip the
  STORE_MODES whose base or index is r8..r15 (`bd`, `ix8x`, `ix2x`) and run on `ix1`, `bd0` and
  `bix0`; the encoder rejects the skipped pairs, as the assembler does. No rip-relative or
  absolute store is generated;
* `setcc byte [m]` (`sete`, `setb`) on the base-less index modes (`ix1`, `ix8x`, `ix2x`), flags all
  clear and all set;
* `lea r16, m` (`66 [REX] 8D /r`) on all five S7 modes (no memory access), destinations dx and
  r11w with nonzero upper 48 bits.
The base+disp `setcc [m8]`, `lea r16` and `push`/`pop r16` vectors ran in ../cases.tsv (pass 1).
Usage: python3 -I gen.py > cases.tsv
"""
HEAP = 0x7ffe00001000
UP = 0xDEADBEEFCAFE0000
NOREX_MODES = [
    ("bd0", "8(%rdi)", f"rdi={HEAP:#x}", f"{HEAP + 8:#x}=0x5a5a"),
    ("bix0", "0x20(%rdi,%rbp,2)", f"rdi={HEAP:#x},rbp=0x8", f"{HEAP + 0x30:#x}=0x5a5a"),
]
STORE_MODES = [
    ("bd", "8(%r12)", f"r12={HEAP:#x}", f"{HEAP + 8:#x}=0x5a5a"),
    ("ix1", "0x10(,%rcx,1)", f"rcx={HEAP:#x}", f"{HEAP + 0x10:#x}=0x5a5a"),
    ("ix8x", "-0x8(,%r13,8)", f"r13={HEAP // 8 + 4:#x}", f"{HEAP + 0x18:#x}=0x5a5a"),
    ("ix2x", "0x7f0(,%r12,2)", f"r12={HEAP // 2:#x}", f"{HEAP + 0x7f0:#x}=0x5a5a"),
]
LEA_MODES = [
    ("rip", "F@GOTPCREL(%rip)", ""),
    ("abs", "0x600000", ""),
    ("ix1", "0x10(,%rcx,1)", f"rcx={HEAP:#x}"),
    ("ix8x", "-0x8(,%r13,8)", f"r13={HEAP // 8 + 4:#x}"),
    ("ix2x", "0x7f0(,%r12,2)", f"r12={HEAP // 2:#x}"),
]
SRC = [("ah", "rax", 0x1122334455667788), ("bh", "rbx", 0x0102030405069a0b),
       ("ch", "rcx", 0x8877665544332211), ("dh", "rdx", 0x00000000000080ff),
       ("sil", "rsi", 0x00000000000000c3), ("r9b", "r9", 0xffffffffffffff7e),
       ("al", "rax", 0x00000000000012e5)]
rows = []
for mode, op, regs, mem in STORE_MODES + NOREX_MODES:
    for s, s64, v in SRC:
        if s64 == "rcx" and mode == "ix1":
            continue  # rcx is the index there
        if s in ("ah", "bh", "ch", "dh") and mode in ("bd", "ix8x", "ix2x"):
            continue  # needs a REX prefix: not encodable with a high byte
        r = ",".join(x for x in [regs, f"{s64}={v:#x}"] if x)
        rows.append(f"store8r-{mode}-{s}\tmovb %{s}, {op}\t{r}\t0000\t{mem}")
for cc in ["e", "b"]:
    for fl in ["0000", "1111"]:
        for mode, op, regs, mem in STORE_MODES[1:]:
            rows.append(f"setccm-{cc}-{fl}-{mode}\tset{cc} {op}\t{regs}\t{fl}\t{mem}")
for mode, op, regs in LEA_MODES:
    for d, d64 in [("dx", "rdx"), ("r11w", "r11")]:
        r = ",".join(x for x in [regs, f"{d64}={UP | 0x1111:#x}"] if x)
        rows.append(f"lea16-{mode}-{d}\tleaw {op}, %{d}\t{r}\t0000")
print(__doc__.strip().replace("\n", "\n# ").join(["# ", ""]))
print("\n".join(rows))
