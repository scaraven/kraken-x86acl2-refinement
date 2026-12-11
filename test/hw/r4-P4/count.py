#!/usr/bin/env python3
"""count.py: the EXTEND-ABC section 1.7 cells of stage P4's three batches, read from their classifiers.

Run from the repository root: python3 -I test/hw/r4-P4/count.py

A cell is operation x width x operand kind at address size 64; a memory cell's address-size-32
variants are counted apart, per mode (base register, no base). The classifiers are the Boolean
mirrors of the batch predicates (each has a soundness theorem, `*B_sound`), so a pattern line
`| <instr> => true` is one form of the batch. "Before" is what the base cb9cf48 proved of the same
cell: the narrow rotates by an imm8 count within the rotation bound (E7 `S_rot816` for registers,
S4 `S_rmwShiftN` / T5 `S_rmwShiftNAny{,32}` for memory). The base rejected the other forms; its
tests `rot816B_rejects`, `rmwShiftNB_rejects` and `vexAB_rejects` check this, and `not_extX_ymm_store`
stated it for the vmovups/vmovdqu ymm stores.
"""
import re, sys
from collections import OrderedDict

SRC = {
    'S_rot816X': 'KrakenRefinement/Sim/Forms/Rot816X/Classify.lean',
    'S_rmwShiftNAll': 'KrakenRefinement/Sim/Forms/RmwShiftNAll/Classify.lean',
    'S_vexStoreY': 'KrakenRefinement/Sim/Forms/VexStoreY/Classify.lean',
}
REG = re.compile(r'\|\s*\.regular\s+(\S+)\s+\.(W\d+)\s+\(\.(\w+)\s+\((\.reg|\.mem)\b(.*?)\)\s*(\.cl|\(\.imm8 _\)|_)\)\s*=>\s*true')
AVX = re.compile(r'\|\s*\.avx\s+\.(W\d+)\s+\.(W\d+)\s+\(\.(\w+)\s+\(\.mem\s*(.*?)\)\s+\(\.avx \(\.ymm _\)\)\)\s*=>\s*true')

def mode(aw, m):
    if aw == 'W64' or aw == '_':
        return 'any'
    if 'none' in m:
        return 'nobase'
    if 'some (.reg' in m:
        return 'base'
    return '?'

def cells():
    out = OrderedDict()
    for b, f in SRC.items():
        rows = set()
        for line in open(f):
            m = REG.search(line)
            if m:
                aw, w, op, kind, rest, cnt = m.groups()
                aw = aw.lstrip('.')
                if kind == '.reg':
                    k = 'r,cl' if cnt == '.cl' else 'r,imm'
                    rows.add((op, w, k, 'any', 'any'))
                else:
                    for k in (['[m],imm', '[m],cl'] if cnt == '_' else
                              ['[m],cl' if cnt == '.cl' else '[m],imm']):
                        rows.add((op, w, k, aw, mode(aw, rest)))
                continue
            m = AVX.search(line)
            if m:
                aw, v, op, rest = m.groups()
                rows.add((op, v, '[m],ymm', aw, mode(aw, rest)))
        out[b] = sorted(rows)
    return out

def before(op, w, k):
    """Was the cell proved at the base (at some count/mode)?"""
    return op in ('rol', 'ror', 'rcl', 'rcr') and k in ('r,imm', '[m],imm')

c = cells()
tot_new = tot_ext = tot_v32 = tot_v32new = 0
for b, rows in c.items():
    cell64 = sorted({(op, w, k) for (op, w, k, aw, md) in rows if aw in ('W64', 'any')})
    v32 = sorted({(op, w, k, md) for (op, w, k, aw, md) in rows if aw == 'W32'})
    new = [x for x in cell64 if not before(*x)]
    ext = [x for x in cell64 if before(*x)]
    v32new = [x for x in v32 if not before(*x[:3])]
    tot_new += len(new); tot_ext += len(ext); tot_v32 += len(v32); tot_v32new += len(v32new)
    print(f'{b}: {len(cell64)} cells at address size 64 ({len(new)} new, {len(ext)} extended to every count);'
          f' {len(v32)} (cell, mode) variants at address size 32 ({len(v32new)} new,'
          f' {len(v32) - len(v32new)} extended to every count)')
    for x in new:
        print('  new      ', *x)
    for x in ext:
        print('  extended ', *x)
    for x in v32:
        print('  aw32     ', *x)
print(f'total: {tot_new} new cells, {tot_ext} cells extended to every count; '
      f'{tot_v32} address-size-32 (cell, mode) variants, {tot_v32new} of them new')
