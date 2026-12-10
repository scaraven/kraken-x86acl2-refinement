#!/usr/bin/env python3
"""Stage T5: cells of `S_rmwAny` (EXTEND-ABC §1.7 count) from the classifier test program.

Run from the repository root: python3 -I test/hw/t5/count.py

Reads `rmwAnyProg` (KrakenRefinement/Ext/RmwAny.lean, accepted by `rmwAnyB`, checked by
`rmwAnyProg_classified`) and maps each instruction to its cell (operation, kind, width; for
group 2 and shld/shrd the count kind `cl`/`imm`; `test r,[m]` is the cell of `test [m],r`).
The 6 cells S7 had already proved at every address-size-64 operand (`XorRM64Any`, `XorMR64Any`,
`XorMI8Any`, `CmpMI8Any`, `AdcRM64Any`, `SbbRM64Any` in `S_addrAny`) are subtracted to give the
new cells; each new cell gains two (cell, mode) variants, rip-relative and base-less.
"""
import re
src = open("KrakenRefinement/Ext/RmwAny.lean").read()
prog = src.split("def rmwAnyProg : Program :=")[1].split("/-- The classifier accepts")[0]
cells = set()
for m in re.finditer(r"\.instr \(\.regular \.W64 \.(W\d+) \(\.(\w+) (.*)\)\),?\]?$", prog, re.M):
    w, op, rest = m.groups()
    if op in ("inc", "dec", "neg", "not"):
        kind = "M"
    elif op in ("rol", "ror", "rcl", "rcr", "shl", "shr", "sar", "shld", "shrd"):
        kind = "cl" if rest.rstrip(")").endswith(".cl") else "imm"
    elif rest.startswith("(.mem") and ".imm" in rest:
        kind = "MI"
    elif rest.startswith("(.mem"):
        kind = "MR"
    else:
        kind = "MR" if op == "test" else "RM"
    cells.add((op, kind, w))
fam = {"alu": {"add", "or", "and", "sub", "xor", "cmp", "test"}, "carry": {"adc", "sbb"},
       "unary": {"inc", "dec", "neg", "not"}, "shld": {"shld", "shrd"}}
def family(c):
    for f, ops in fam.items():
        if c[0] in ops:
            return f
    return "shift" if c[2] in ("W32", "W64") else "shiftN"
by = {}
for c in cells:
    by[family(c)] = by.get(family(c), 0) + 1
s7 = {("xor", "RM", "W64"), ("xor", "MR", "W64"), ("xor", "MI", "W8"), ("cmp", "MI", "W8"),
      ("adc", "RM", "W64"), ("sbb", "RM", "W64")}
assert s7 <= cells
print("instructions:", len(re.findall(r"\.instr ", prog)))
print("cells:", len(cells), dict(sorted(by.items())))
print("cells already at every address-size-64 operand (S7):", len(s7))
print("new cells at rip-relative and base-less operands:", len(cells - s7))
print("new (cell, mode) variants:", 2 * len(cells - s7))

# Pass 2: `S_rmwAny32` (address size 32) from `rmwAny32Prog` (KrakenRefinement/Ext/RmwAny32.lean,
# checked by `rmwAny32Prog_classified`). S7 proved the same 6 cells at address size 32 with any
# operand (`XorRM64AAny`, `XorMR64AAny`, `XorMI8AAny`, `CmpMI8AAny`, `AdcRM64AAny`,
# `SbbRM64AAny`); each new cell gains two (cell, mode) variants at address size 32, a base
# register (with or without an index) and base-less (absolute or index only).
src32 = open("KrakenRefinement/Ext/RmwAny32.lean").read()
prog32 = src32.split("def rmwAny32Prog : Program :=")[1].split("/-- The classifier accepts")[0]
cells32 = set()
for m in re.finditer(r"\.instr \(\.regular \.W32 \.(W\d+) \(\.(\w+) (.*)\)\),?\]?$", prog32, re.M):
    w, op, rest = m.groups()
    if op in ("inc", "dec", "neg", "not"):
        kind = "M"
    elif op in ("rol", "ror", "rcl", "rcr", "shl", "shr", "sar", "shld", "shrd"):
        kind = "cl" if rest.rstrip(")").endswith(".cl") else "imm"
    elif rest.startswith("(.mem") and ".imm" in rest:
        kind = "MI"
    elif rest.startswith("(.mem"):
        kind = "MR"
    else:
        kind = "MR" if op == "test" else "RM"
    cells32.add((op, kind, w))
assert cells32 == cells and s7 <= cells32
print("address size 32: instructions:", len(re.findall(r"\.instr ", prog32)))
print("address size 32: cells:", len(cells32))
print("address size 32: cells already with any operand (S7):", len(s7))
print("address size 32: new cells:", len(cells32 - s7))
print("address size 32: new (cell, mode) variants:", 2 * len(cells32 - s7))

# Pass 3: `S_bitCountAny32` (bit counts with a memory source at address size 32) from
# `bitCountAny32Prog` (KrakenRefinement/Ext/BitCount32.lean, checked by
# `bitCountAny32Prog_classified`): cells (operation, width); none was proved at address size 32
# before; each gains two (cell, mode) variants, a base register (with or without an index) and
# base-less (absolute or index only).
srcbc = open("KrakenRefinement/Ext/BitCount32.lean").read()
progbc = srcbc.split("def bitCountAny32Prog : Program :=")[1].split("/-- The classifier accepts")[0]
cellsbc = set(re.findall(r"\.instr \(\.regular \.W32 \.(W\d+) \(\.(tzcnt|lzcnt|popcnt|bsr) ", progbc))
operands = set(re.findall(r"\(\.mem (m\w+)\)", progbc))
print("bit counts at address size 32: instructions:", len(re.findall(r"\.instr ", progbc)))
print("bit counts at address size 32: cells:", len(cellsbc), "operands:", sorted(operands))
print("bit counts at address size 32: new (cell, mode) variants:", 2 * len(cellsbc))
