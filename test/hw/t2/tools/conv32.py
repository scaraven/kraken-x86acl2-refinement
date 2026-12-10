"""Stage T2 (item 3): first draft of an address-size-32 form file from an S7 `…Any` file.

Usage: conv32.py SRC > DRAFT. Applies the mechanical part of the recipe (EXTEND-3, "Stage T2 as
landed"): `.W64` address size -> `.W32`, `krAddrAny` -> `krAddrAny32`, `decode_vex_m` ->
`decode_vex_m67`, `operand_any` -> `operand_any32` (no `hpa`, with `hnr`), the `GShape` head with
`67` and the operand `dispA32`, `hea _ k rfl rfl` -> `hea _ rfl`, the handler runs -> their `67`
twins, `…Any` names -> `…32`. The predicates (`bo`/`ix`/`e`, no `rip`) and the encoder lemmas
are finished by hand.
"""
import re
import sys

RUNS = ['vmov_a_mem_run', 'vmov_b_mem_run', 'vmova_a_mem_run', 'vmova_b_mem_run', 'vpaddd_rm_run',
        'mulx64_exec_run', 'mulx32_exec_run', 'shx64_exec_run', 'shx32_exec_run',
        'rorx64_exec_run', 'rorx32_exec_run', 'sse_load_mem_run', 'sse_store_mem_run',
        'paddd_mem_run', 'pshufd_mem_run_k', 'vex3_decode_sib_run3', 'vex3_decode_run3']
t = open(sys.argv[1]).read()
t = t.replace('.avx .W64', '.avx .W32')
t = re.sub(r'\.regular \.W64 (\.W64|\.W32|w)', r'.regular .W32 \1', t)
t = t.replace('_get_prefixes_adr pf = 0 ∧', '_get_prefixes_adr pf = 0x67#8 ∧')
t = t.replace('x86_effective_addr .Mode_64bit false', 'x86_effective_addr .Mode_64bit true')
t = re.sub(r'\bkrAddrAny\b', 'krAddrAny32', t)
t = re.sub(r'\bdecode_vex_m\b', 'decode_vex_m67', t)
t = t.replace('(hsh : GShape L ad (Enc.vexPrefix', '(hnr : A.base ≠ some .rip)\n    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix')
t = re.sub(r'have (hPl|hbl) : \(Enc\.vexPrefix', r'have \1 : ([0x67] ++ Enc.vexPrefix', t)
t = t.replace(').length ≤ 4 := by', ').length ≤ 5 := by')
t = re.sub(r' A (\[\]|\(Enc\.leBytes v 1\)) bs\)\s*\(hpa : ad\.toBitVec = pc\)',
           r'\n      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) \1 bs)', t)
t = re.sub(r' A \[\] bs\) \(hpa : ad\.toBitVec = pc\)',
           '\n      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs)', t)
t = re.sub(r'operand_any h hrip hpa hsh hb hc \(bits_of_int (d|dc)\.rex 8\) hB hX hok hregs',
           r'operand_any32 h hrip hsh hb hc (bits_of_int \1.rex 8) hB hX hok hnr hregs', t)
t = t.replace('⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩',
              '⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩')
t = re.sub(r'hea _ \(?[0-9a-z#_ ]+\)? rfl rfl', 'hea _ rfl', t)
t = t.replace('hok hsh (by rw [hpc]; rfl)', 'hok hnr hsh')
for r in RUNS:
    t = re.sub(r'\b' + r + r'\b', r + '67', t)
t = re.sub(r'\benc_(vex|sse)MemAny\b', r'enc_\g<1>MemAny32', t)
t = re.sub(r'\b(?!AddrAny\b|enc_vexMemAny|enc_sseMemAny)(\w+)Any\b', r'\g<1>32', t)
print(t, end='')
