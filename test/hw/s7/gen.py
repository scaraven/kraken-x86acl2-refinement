#!/usr/bin/env python3
"""Stage S7 (round 2): addressing-mode vectors. Writes cases.tsv.

Every scalar memory form of the stage, each with five operands that are not base+disp:
  rip   F@GOTPCREL(%rip)   rip-relative; the disp32 is the GOT slot (0x600000) minus the end of
                           the instruction, so the forms with an immediate after the displacement
                           test that the address is relative to the end of the instruction
  abs   0x600000           base-less absolute (ModRM 04 + SIB 25 + disp32; the encoder never
                           uses ModRM 05, which is rip-relative in 64-bit mode)
  ix1   0x10(,%rcx,1)      base-less with an index: rcx = heap (0x7ffe00001000)
  ix8x  -0x8(,%r13,8)      base-less, REX.X index, scale 8: r13 = heap/8 + 4 -> heap + 0x18
  ix2x  0x7f0(,%r12,2)     base-less, REX.X index r12 (index field 100 with REX.X), scale 2
The four movsx forms (and, from pass 3, the forms in A32) also run at address size 32 (prefix 67), on the GOT slot:
  a32b  0x3(%edi)          rdi = 0xffffffff00600000: the upper half of the base is dropped
  a32i  -0x4(%esi,%r8d,4)  rsi = 0x5ffff0, r8 = 0xffffffff00000005: REX.X index, upper half dropped
  (forms with an 8-byte operand use (%edi) for a32b: only the 8-byte GOT slot is mapped)
Pass 4: every address-size-32 cell (the forms in A32 and the B-3 forms in B3) also runs with a
base-less operand at address size 32, on the GOT slot:
  a32n  {a32} 0x600000           absolute: 67, ModRM 04 + SIB 25 + disp32 (`{a32} ` is RunCases'
                                 address-size-32 marker; `addr32` for GNU as)
  a32x  0x600010(,%ebp,1)        index only, rbp = -0x10: the 32-bit sum 0x1_00600000 wraps
  a32xx -0x10(,%r13d,4)          index only, REX.X, scale 4, r13 = 0xffffffff00180004: upper
                                 half dropped
The GOT slot holds the address of F (lockstep3's `got`); the heap is random. jmp/call targets:
the slot or heap word read is a canonical address (the GOT's F; the heap word is written to
0x500000). Usage: python3 -I gen.py > cases.tsv
"""
HEAP = 0x7ffe00001000
MODES = [
    ("rip", "F@GOTPCREL(%rip)", "", "got"),
    ("abs", "0x600000", "", "got"),
    ("ix1", "0x10(,%rcx,1)", f"rcx={HEAP:#x}", ""),
    ("ix8x", "-0x8(,%r13,8)", f"r13={HEAP // 8 + 4:#x}", ""),
    ("ix2x", "0x7f0(,%r12,2)", f"r12={HEAP // 2:#x}", ""),
]
MODES32 = [
    ("a32b", "0x3(%edi)", "rdi=0xffffffff00600000", "got"),
    ("a32i", "-0x4(%esi,%r8d,4)", "rsi=0x5ffff0,r8=0xffffffff00000005", "got"),
]
A32 = {"movsx8_r32", "movsx16_r32", "movsx8_r64", "movsx16_r64",
       # pass 3: the MemSrc forms and adc/sbb at address size 32
       "movzx8_r64", "movzx16_r64", "cmov64_t", "cmov64_n", "cmov32_t", "cmov32_n",
       "imul_rm64", "imul_rm32", "mul64", "mul32", "imul1_64", "imul1_32", "adc_rm64", "sbb_rm64",
       "movsxd_r64", "jmp_m", "call_m", "imul_rmi8_64", "imul_rmi32_64", "imul_rmi8_32",
       "imul_rmi32_32"}
# 8-byte operands: the GOT slot is the only mapped data (8 bytes), so the base form reads at 0
A32Q = {"cmov64_t", "cmov64_n", "imul_rm64", "mul64", "imul1_64", "adc_rm64", "sbb_rm64",
        "jmp_m", "call_m", "imul_rmi8_64", "imul_rmi32_64"}
MODES32Q = [("a32b", "(%edi)", "rdi=0xffffffff00600000", "got"), MODES32[1]]
# imul_rmi8_32 sets r8 (its destination): its a32i operand uses r9 as the index
A32I9 = {"imul_rmi8_32": ("a32i", "-0x4(%esi,%r9d,4)", "rsi=0x5ffff0,r9=0xffffffff00000005", "got")}
# pass 4: the B-3 cells (Sim/Forms/Addr32/), and the base-less address-size-32 modes of A32 | B3
B3 = {"load32", "load64", "store8", "store16", "store32", "store64", "xor_mr64", "xor_rm64",
      "lea32", "lea64", "movmi64", "movmi32", "movmi16", "movmi8", "movzx8_r32", "movzx16_r32",
      "xormi8", "cmpmi8"}
MODES32N = [
    ("a32n", "{a32} 0x600000", "", "got"),
    ("a32x", "0x600010(,%ebp,1)", "rbp=0xfffffffffffffff0", "got"),
    ("a32xx", "-0x10(,%r13d,4)", "r13=0xffffffff00180004", "got"),
]
# heap address each base-less mode reads (for jmp/call targets)
SLOT = {"ix1": HEAP + 0x10, "ix8x": HEAP + 0x18, "ix2x": HEAP + 0x7f0}

FORMS = [
    # (name, AT&T with {M}, extra regs, flags, kind)
    ("movzx8_r32", "movzbl {M}, %eax", "rax=0xffffffffffffffff", "0000", "load"),
    ("movzx16_r32", "movzwl {M}, %r9d", "r9=0xffffffffffffffff", "1111", "load"),
    ("movzx8_r64", "movzbq {M}, %rax", "rax=0x1234", "0101", "load"),
    ("movzx16_r64", "movzwq {M}, %r10", "r10=0x5555", "1010", "load"),
    ("movsx8_r32", "movsbl {M}, %ecx", "", "0000", "load"),
    ("movsx16_r32", "movswl {M}, %r11d", "r11=0xffffffffffffffff", "0000", "load"),
    ("movsx8_r64", "movsbq {M}, %rdx", "", "1111", "load"),
    ("movsx16_r64", "movswq {M}, %r8", "", "0000", "load"),
    ("movsxd_r64", "movslq {M}, %r15", "", "0101", "load"),
    ("load32", "movl {M}, %eax", "rax=0xffffffffffffffff", "0000", "load"),
    ("load64", "movq {M}, %rsi", "", "1111", "load"),
    ("store8", "movb %dl, {M}", "rdx=0x5a", "0000", "store"),
    ("store16", "movw %r9w, {M}", "r9=0x1234", "0000", "store"),
    ("store32", "movl %r10d, {M}", "r10=0x123456789abcdef0", "1010", "store"),
    ("store64", "movq %r11, {M}", "r11=0xfedcba9876543210", "0101", "store"),
    ("xor_mr64", "xorq %rbx, {M}", "rbx=0x00ff00ff00ff00ff", "0000", "rmw"),
    ("xor_rm64", "xorq {M}, %rdx", "rdx=0x0f0f0f0f0f0f0f0f", "1111", "load"),
    ("adc_rm64", "adcq {M}, %rax", "rax=0xffffffffffffffff", "1000", "load"),
    ("sbb_rm64", "sbbq {M}, %rcx", "rcx=0x5", "1000", "load"),
    ("lea32", "leal {M}, %eax", "rax=0xffffffffffffffff", "0000", "lea"),
    ("lea64", "leaq {M}, %r9", "", "0000", "lea"),
    ("cmov64_t", "cmovzq {M}, %rax", "rax=0x1", "0100", "load"),
    ("cmov64_n", "cmovzq {M}, %rax", "rax=0x1", "0000", "load"),
    ("cmov32_t", "cmovnel {M}, %ecx", "rcx=0xffffffffffffffff", "0000", "load"),
    ("cmov32_n", "cmovnel {M}, %ecx", "rcx=0xffffffffffffffff", "0100", "load"),
    ("imul_rm64", "imulq {M}, %rax", "rax=0x7", "0000", "load"),
    ("imul_rm32", "imull {M}, %ecx", "rcx=0x10003", "0000", "load"),
    ("mul64", "mulq {M}", "rax=0xffffffffffffffff,rdx=0x1", "0000", "load"),
    ("mul32", "mull {M}", "rax=0xffffffff,rdx=0x1", "0000", "load"),
    ("imul1_64", "imulq {M}", "rax=0xfffffffffffffff0", "0000", "load"),
    ("imul1_32", "imull {M}", "rax=0x80000000", "0000", "load"),
    ("tzcnt16", "tzcnt {M}, %ax", "rax=0xdeadbeefcafef00d", "0101", "load"),
    ("tzcnt32", "tzcnt {M}, %ecx", "rcx=0xdeadbeefcafef00d", "1010", "load"),
    ("tzcnt64", "tzcnt {M}, %rdx", "", "0000", "load"),
    ("lzcnt16", "lzcnt {M}, %r8w", "r8=0x1111222233334444", "1111", "load"),
    ("lzcnt32", "lzcnt {M}, %r9d", "", "0000", "load"),
    ("lzcnt64", "lzcnt {M}, %r10", "", "0101", "load"),
    ("popcnt16", "popcnt {M}, %ax", "rax=0xdeadbeefcafef00d", "1111", "load"),
    ("popcnt32", "popcnt {M}, %esi", "", "0000", "load"),
    ("popcnt64", "popcnt {M}, %rdi", "", "1010", "load"),
    ("bsr16", "bsr {M}, %bx", "rbx=0x9999999999999999", "0000", "load"),
    ("bsr32", "bsr {M}, %r11d", "", "1111", "load"),
    ("bsr64", "bsr {M}, %r14", "", "0000", "load"),
    ("jmp_m", "jmp *{M}", "", "0000", "branch"),
    ("call_m", "call *{M}", "", "1111", "branch"),
    # immediate after the displacement
    ("movmi64", "movq $-1, {M}", "", "0000", "store"),
    ("movmi32", "movl $0x11223344, {M}", "", "0000", "store"),
    ("movmi16", "movw $0x1234, {M}", "", "1111", "store"),
    ("movmi8", "movb $0x5a, {M}", "", "0000", "store"),
    ("xormi8", "xorb $0x0f, {M}", "", "0000", "rmw"),
    ("cmpmi8", "cmpb $-1, {M}", "", "1111", "load"),
    ("imul_rmi8_64", "imulq $-3, {M}, %rdx", "", "0000", "load"),
    ("imul_rmi32_64", "imulq $0x12345, {M}, %r10", "", "0000", "load"),
    ("imul_rmi8_32", "imull $5, {M}, %r8d", "r8=0xffffffffffffffff", "0000", "load"),
    ("imul_rmi32_32", "imull $-0x12345, {M}, %ecx", "", "1111", "load"),
]

def main():
    print(__doc__.strip().replace("\n", "\n# ").join(["# ", ""]))
    for name, tmpl, regs, fl, kind in FORMS:
        m32 = (MODES32Q if name in A32Q else MODES32) if name in A32 else []
        if name in A32I9:
            m32 = [m32[0], A32I9[name]]
        m32n = MODES32N if (name in A32 or name in B3) else []
        for mname, m, mregs, fifth in MODES + m32 + m32n:
            r = ",".join(x for x in (regs, mregs) if x)
            mem = fifth
            if kind == "branch" and mname in SLOT:
                mem = f"{SLOT[mname]:#x}=0x0000000000500000"
            txt = tmpl.format(M=m)
            if "{a32} " in txt:
                txt = "{a32} " + txt.replace("{a32} ", "")
            line = [f"{name}_{mname}", txt, r, fl]
            if mem:
                line.append(mem)
            print("\t".join(line))

main()
