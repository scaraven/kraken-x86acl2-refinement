"""Stage T2 (item 3): print the address-size-32 (`adr = 67`) twins of model lemmas.

For each `FILE:NAME[:NEWNAME]` argument, copy the declaration `theorem NAME` from FILE (run from the
repository root) with these substitutions, as S7 pass 3 did for the scalar handlers
(`Model/Lib/AddrAny32Src.lean`):
  `_get_prefixes_adr pf = 0)`               -> `_get_prefixes_adr pf = 0x67#8)`
  `x86_effective_addr .Mode_64bit false`     -> `... true`  (the address at `p4 = true`)
  `select_segment_register_pf hseg hadr`     -> `select_segment_register_pf67 hseg hadr`
  `OperandRead1 σ` / `OperandRead σ`         -> `OperandRead167 σ` / `OperandRead67 σ`
  `seg false tr` / `seg false\\n`            -> `seg true ...` (the `p4` argument of the operand read)
  every name in RENAME                       -> its `67` twin
The NEWNAME defaults to NAME + `67`. The output still has to be checked by Lean.
"""
import re
import sys

RENAME = ['operand_xmm_mem_run_imm', 'operand_zmm_mem_run_ac', 'operand_zmm_mem_run', 'operand_xmm_mem_run', 'vex2_decode_run', 'vex3_decode_run',
          'vex2_decode_sib_run', 'vex3_decode_sib_run', 'vex3_decode_run3', 'vex3_decode_sib_run3']
STARTS = ('theorem ', 'def ', 'abbrev ', 'end ', '/--', '/-!', 'omit ', 'section', 'lemma ',
          '@[', 'private ', 'variable', 'namespace', 'open ', 'set_option')


def decl(path, name):
    lines = open(path).read().split('\n')
    for i, l in enumerate(lines):
        if re.match(r'(private )?theorem ' + re.escape(name) + r'\b', l):
            j = i + 1
            while j < len(lines) and not lines[j].startswith(STARTS):
                j += 1
            while lines[j - 1].strip() == '':
                j -= 1
            return '\n'.join(lines[i:j])
    raise SystemExit(f'{name} not in {path}')


def twin(text, name, new):
    t = text.replace(f'theorem {name}', f'theorem {new}', 1)
    t = t.replace('_get_prefixes_adr pf = 0)', '_get_prefixes_adr pf = 0x67#8)')
    t = t.replace('x86_effective_addr .Mode_64bit false', 'x86_effective_addr .Mode_64bit true')
    t = t.replace('select_segment_register_pf hseg hadr', 'select_segment_register_pf67 hseg hadr')
    t = t.replace('OperandRead1 σ', 'OperandRead167 σ')
    t = re.sub(r'\bOperandRead σ', 'OperandRead67 σ', t)
    t = re.sub(r'seg false(\s)', r'seg true\1', t)
    for r in RENAME:
        t = re.sub(r'\b' + r + r'\b(?!67)', r + '67', t)
    t = t.replace(f'theorem {new}67', f'theorem {new}')
    return t


for a in sys.argv[1:]:
    parts = a.split(':')
    path, name = parts[0], parts[1]
    new = parts[2] if len(parts) > 2 else name + '67'
    print(f'/-- `{name}` at address size 32 (`adr = 67`). -/')
    print(twin(decl(path, name), name, new))
    print()
