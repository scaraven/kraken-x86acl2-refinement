#!/usr/bin/env python3
"""GOTPCRELX relaxation, as the linker does it, applied to rustc's assembly text (corpus liberty).

Under fat LTO rustc 1.99.1 calls the libcalls memcpy/memset/memmove/bcmp through the GOT (`RtLibUseGOT`), whatever
the relocation model or RELRO level (see README.md). For a symbol the module defines, GNU ld and lld relax
  movq sym@GOTPCREL(%rip), %reg   ->  leaq sym(%rip), %reg       (R_X86_64_REX_GOTPCRELX)
  callq *sym@GOTPCREL(%rip)       ->  addr32 call sym             (R_X86_64_GOTPCRELX)
  jmpq *sym@GOTPCREL(%rip)        ->  jmp sym; nop                (R_X86_64_GOTPCRELX)
This rewrites the assembly the same way, but writes `callq sym` / `jmp sym` (5 bytes, no addr32 prefix or nop
padding: the instruction stream is reassembled, so lengths need not be kept). A symbol the file does not define is
left alone. Usage: relax.py IN.s OUT.s
"""
import re, sys

src = open(sys.argv[1]).read()
defined = set(re.findall(r"^([A-Za-z_$.][A-Za-z0-9_$.]*):", src, re.M))
count = {"mov": 0, "call": 0, "jmp": 0, "kept": 0}


def mov(m):
    if m.group(2) not in defined:
        count["kept"] += 1
        return m.group(0)
    count["mov"] += 1
    return f"{m.group(1)}leaq\t{m.group(2)}(%rip), {m.group(3)}"


def branch(m):
    if m.group(3) not in defined:
        count["kept"] += 1
        return m.group(0)
    kind = "call" if m.group(2).startswith("call") else "jmp"
    count[kind] += 1
    return f"{m.group(1)}{'callq' if kind == 'call' else 'jmp'}\t{m.group(3)}"


out = re.sub(r"^(\s+)movq\s+([A-Za-z_$.][A-Za-z0-9_$.]*)@GOTPCREL\(%rip\),\s*(%\w+)", mov, src, flags=re.M)
out = re.sub(r"^(\s+)(callq|call|jmpq|jmp)\s+\*([A-Za-z_$.][A-Za-z0-9_$.]*)@GOTPCREL\(%rip\)", branch, out, flags=re.M)
open(sys.argv[2], "w").write(out)
print(f"{sys.argv[2]}: relaxed {count}", file=sys.stderr)
