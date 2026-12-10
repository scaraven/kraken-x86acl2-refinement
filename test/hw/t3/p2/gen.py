#!/usr/bin/env python3
"""Stage T3 pass 2: addressing-mode vectors for the memory forms T3 proves with any operand at
address size 64 (`enc_gshape`/`operand_any`). Writes cases.tsv (for RunCases.lean).
The base+disp and base+index operands ran in ../cases.tsv (pass 1); these are the five modes
stage S7 added (test/hw/s7/gen.py):
  rip   F@GOTPCREL(%rip)   rip-relative, reads the GOT slot (0x600000)
  abs   0x600000           base-less absolute (ModRM 04 + SIB 25 + disp32)
  ix1   0x10(,%rcx,1)      base-less with an index: rcx = heap (0x7ffe00001000)
  ix8x  -0x8(,%r13,8)      base-less, REX.X index, scale 8
  ix2x  0x7f0(,%r12,2)     base-less, REX.X index r12, scale 2
* `movzx`/`movsx r16, byte [m]` (`66 [REX] 0F B6/BE /r`), destinations ax, r9w (REX.R), sp, r15w.
* `cmovcc r16, word [m]` (`66 [REX] 0F 40+cc /r`): `cmovo`/`cmovno` with all four flags clear and
  set (so each is taken once and skipped once), destinations cx and r11w.
The destination's upper 48 bits start nonzero, so a write that clobbers them shows.
Usage: python3 -I gen.py > cases.tsv
"""
HEAP = 0x7ffe00001000
UP = 0xDEADBEEFCAFE0000
MODES = [
    ("rip", "F@GOTPCREL(%rip)", "", "got"),
    ("abs", "0x600000", "", "got"),
    ("ix1", "0x10(,%rcx,1)", f"rcx={HEAP:#x}", ""),
    ("ix8x", "-0x8(,%r13,8)", f"r13={HEAP // 8 + 4:#x}", ""),
    ("ix2x", "0x7f0(,%r12,2)", f"r12={HEAP // 2:#x}", ""),
]
DST = [("ax", "rax"), ("r9w", "r9"), ("sp", "rsp"), ("r15w", "r15")]
rows = []
for cell, mn in [("movzx16_8m", "movzbw"), ("movsx16_8m", "movsbw")]:
    for mode, op, regs, mem in MODES:
        for d, d64 in DST:
            if d64 == "rsp" and mode != "rip":
                continue  # the stack pointer once, on the GOT read
            r = ",".join(x for x in [regs, "" if d64 == "rsp" else f"{d64}={UP | 0x1111:#x}"] if x)
            rows.append(f"{cell}-{mode}-{d}\t{mn} {op}, %{d}\t{r}\t0000" + (f"\t{mem}" if mem else ""))
for cc in ["o", "no"]:
    for fl in ["0000", "1111"]:
        for mode, op, regs, mem in MODES:
            for d, d64 in [("cx", "rcx"), ("r11w", "r11")]:
                r = ",".join(x for x in [regs, f"{d64}={UP | 0x1111:#x}"] if x)
                rows.append(f"cmov16m-{cc}-{fl}-{mode}-{d}\tcmov{cc}w {op}, %{d}\t{r}\t{fl}"
                            + (f"\t{mem}" if mem else ""))
print(__doc__.strip().replace("\n", "\n# ").join(["# ", ""]))
print("\n".join(rows))
