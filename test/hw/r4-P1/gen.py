#!/usr/bin/env python3
"""Round 4 stage P1: vectors for the six remaining push/pop cells, written before the proofs.
Writes cases.tsv (for RunCases.lean). Usage: python3 -I gen.py > cases.tsv

Cells (each at W64 and W16, `pushq`/`pushw`, `popq`/`popw`):
* `push imm`: `[66] 6A ib` (sign-extended imm8) and `[66] 68 id/iw`. W64 values -128, -1, 0, 1,
  127 (6A) and 128, -129, 0x7fffffff, -0x80000000, 0x12345678 (68); W16 values -128, -1, 127,
  0xff80, 0xffff (6A; the encoder takes 0xff80..0xffff as the sign extension of a byte) and 128,
  0x1234, 0x8000, -0x8000, 0x7fff (66 68 iw). `immL-*` rows run the small values under
  `HW_HINT=immLong` (cases-immlong.tsv), so 68 carries values that fit a byte.
* `push [m]` (`[66] [REX] FF /6`) and `pop [m]` (`[66] [REX] 8F /0`) on every address-size-64
  operand mode (S7: base+disp, base+index with and without REX, rip-relative, absolute, index-only
  with and without REX.X) and the address-size-32 modes of S7 (`67`; on the GOT slot, the one
  mapped data region below 2^32), with known memory contents, plus one esp-based row per memory form
  at address size 32 (`a32esp`: a disp32 wraps esp onto the GOT slot).
* Stack aliasing (`stk*` rows): `push [rsp + d]` reads at the old rsp (before the decrement);
  `pop [rsp + d]` writes at the NEW rsp (after the increment, SDM POP) — d = 0, 8, -8, -2, 2,
  0x10 and base+index `0x10(%rsp,%rax,8)`. With d = -8 (W64) or -2 (W16) `pop` writes the popped
  value back to the slot it read from; with d = 0 it overwrites the next slot.
rsp is lockstep3's rsp0 = 0x7ffecafee1f8 (stack mapped on [rsp0 - 0x800, rsp0 + 0x100)).
"""
import sys

HEAP = 0x7ffe00001000
RSP0 = 0x7ffecafee1f8
Q = 0x8877665544332211

# (name, operand, regs, memory: list of (addr, 8-byte value)) at address size 64
MODES64 = [
    ("bd", "8(%rdi)", f"rdi={HEAP:#x}", [(HEAP + 8, Q)]),
    ("bdx", "-0x10(%r12)", f"r12={HEAP + 0x100:#x}", [(HEAP + 0xf0, Q)]),
    ("bix", "0x20(%rdi,%rbp,2)", f"rdi={HEAP:#x},rbp=0x8", [(HEAP + 0x30, Q)]),
    ("bixx", "0x3(%r13,%r9,8)", f"r13={HEAP:#x},r9=0x10", [(HEAP + 0x83, Q)]),
    ("bd0", "(%rsi)", f"rsi={HEAP + 0x200:#x}", [(HEAP + 0x200, Q)]),
    ("rip", "F@GOTPCREL(%rip)", "", "got"),
    ("abs", "0x600000", "", "got"),
    ("ix1", "0x10(,%rcx,1)", f"rcx={HEAP:#x}", [(HEAP + 0x10, Q)]),
    ("ix8x", "-0x8(,%r13,8)", f"r13={HEAP // 8 + 4:#x}", [(HEAP + 0x18, Q)]),
    ("ix2x", "0x7f0(,%r12,2)", f"r12={HEAP // 2:#x}", [(HEAP + 0x7f0, Q)]),
]
# address size 32, on the GOT slot (0x600000, 8 bytes, holds F's address)
MODES32 = [
    ("a32b", "(%edi)", "rdi=0xffffffff00600000"),
    ("a32i", "-0x4(%esi,%r8d,4)", "rsi=0x5ffff0,r8=0xffffffff00000005"),
    ("a32n", "0x600000", ""),  # needs RunCases' `{a32} ` marker before the mnemonic
    ("a32x", "0x600010(,%ebp,1)", "rbp=0xfffffffffffffff0"),
    ("a32xx", "-0x10(,%r13d,4)", "r13=0xffffffff00180004"),
]
# address size 32 with base esp, on the GOT slot: the sum wraps mod 2^32, so from rsp0 (low half
# 0xcafee1f8) a disp32 reaches 0x600000. pop uses the NEW rsp (rsp0 + 8 or + 2): the before-increment
# address (0x5ffff8, 0x5ffffe) is unmapped. push reads at the old rsp. (width suffix, push op, pop op)
STACK32 = [
    ("q", "0x35611e08(%esp)", "0x35611e00(%esp)"),
    ("w", "0x35611e08(%esp)", "0x35611e06(%esp)"),
]
assert all((RSP0 + d) % 2**32 == 0x600000 for d in (0x35611e08, 0x35611e00 + 8, 0x35611e06 + 2))
# operands relative to rsp: (name, operand, regs)
STACK = [
    ("stk0", "(%rsp)", ""),
    ("stk8", "8(%rsp)", ""),
    ("stkm8", "-8(%rsp)", ""),
    ("stkm2", "-2(%rsp)", ""),
    ("stk2", "2(%rsp)", ""),
    ("stk10", "0x10(%rsp)", ""),
    ("stkix", "0x10(%rsp,%rax,8)", "rax=0x2"),
]
STACKMEM = ",".join(f"{RSP0 + o:#x}={v:#018x}" for o, v in
                    [(-0x10, 0x1112131415161718), (-8, 0x2122232425262728), (0, 0x3132333435363738),
                     (8, 0x4142434445464748), (0x10, 0x5152535455565758), (0x18, 0x6162636465666768),
                     (0x20, 0x7172737475767778)])


def mem(m):
    return m if isinstance(m, str) else ",".join(f"{a:#x}={v:#018x}" for a, v in m)


def row(name, text, regs, m=""):
    return "\t".join([name, text, regs, "0000"] + ([m] if m else []))


IMM = {
    "q": [-128, -1, 0, 1, 127, 128, -129, 0x7fffffff, -0x80000000, 0x12345678],
    "w": [-128, -1, 127, 0xff80, 0xffff, 128, 0x1234, 0x8000, -0x8000, 0x7fff],
}
SMALL = {"q": [-128, -1, 0, 127], "w": [-128, -1, 127, 0xff80]}


def imm_rows(prefix, vals, flags="0000"):
    out = []
    for sfx, vs in vals.items():
        w = "64" if sfx == "q" else "16"
        for v in vs:
            tag = f"m{-v:x}" if v < 0 else f"{v:x}"
            out.append("\t".join([f"{prefix}{w}-{tag}", f"push{sfx} ${v}", "", flags]))
    return out


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "main"
    rows = []
    if which == "immlong":
        rows += imm_rows("pushiL", SMALL)
        print("\n".join(rows))
        return
    rows += imm_rows("pushi", IMM)
    # a label immediate (F's address, resolved by the encoder) at W64
    rows.append(row("pushi64-lbl", "pushq $F", ""))
    # flags set: push/pop leave rflags alone
    rows += imm_rows("pushi", {"q": [-1], "w": [-1]}, "1111")
    for sfx, w in (("q", "64"), ("w", "16")):
        for name, op, regs, m in MODES64:
            rows.append(row(f"pushm{w}-{name}", f"push{sfx} {op}", regs, mem(m)))
            rows.append(row(f"popm{w}-{name}", f"pop{sfx} {op}", regs, mem(m)))
        for name, op, regs in MODES32:
            a = "{a32} " if name == "a32n" else ""
            rows.append(row(f"pushm{w}-{name}", f"{a}push{sfx} {op}", regs, "got"))
            rows.append(row(f"popm{w}-{name}", f"{a}pop{sfx} {op}", regs, "got"))
        for s32, pushop, popop in STACK32:
            if s32 == sfx:
                rows.append(row(f"pushm{w}-a32esp", f"push{sfx} {pushop}", "", "got"))
                rows.append(row(f"popm{w}-a32esp", f"pop{sfx} {popop}", "", "got"))
        for name, op, regs in STACK:
            rows.append(row(f"pushm{w}-{name}", f"push{sfx} {op}", regs, STACKMEM))
            rows.append(row(f"popm{w}-{name}", f"pop{sfx} {op}", regs, STACKMEM))
        # flags all set
        rows.append("\t".join([f"pushm{w}-bdF", f"push{sfx} 8(%rdi)", f"rdi={HEAP:#x}", "1111",
                               mem(MODES64[0][3])]))
        rows.append("\t".join([f"popm{w}-bdF", f"pop{sfx} 8(%rdi)", f"rdi={HEAP:#x}", "1111",
                               mem(MODES64[0][3])]))
    print("\n".join(rows))


main()
