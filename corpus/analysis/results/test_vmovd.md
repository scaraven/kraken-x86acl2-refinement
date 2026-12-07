# test_vmovd

source: `kraken-examples/asm_tests/test_vmovd.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vmovd.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 12 |
| Kraken parses+semantics, upstream 566929d1 | 12/12 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 12/12 (100.0%) |
| x86isa slice | 8/12 (66.7%) |
| Supported (upstream ∧ slice) | 8/12 (66.7%) |
| Supported (fork ∧ slice) | 8/12 (66.7%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vmovd.S | 1 | 12 | 8/12 (66.7%) | 8/12 (66.7%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `vmovd [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovd [mem,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovd [xmm,reg] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovd [xmm,mem] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vmovd.S` | core | 12 | 8 | 8 | 64 | {} |  |

## Mnemonic histogram

vmovd:4 vmovdqu:3 movq:2 subq:1 movl:1 addq:1

## Operand-form histogram (top 80)

- 3 × vmovdqu mem,ymm
- 1 × subq imm,reg
- 1 × movq imm,reg
- 1 × movl imm,mem
- 1 × vmovd reg,xmm
- 1 × vmovd mem,xmm
- 1 × vmovd xmm,reg
- 1 × vmovd xmm,mem
- 1 × movq mem,reg
- 1 × addq imm,reg
