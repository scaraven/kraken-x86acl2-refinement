# test_vmovq

source: `kraken-examples/asm_tests/test_vmovq.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vmovq.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 16 |
| Kraken parses+semantics, upstream 566929d1 | 16/16 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 16/16 (100.0%) |
| x86isa slice | 11/16 (68.8%) |
| Supported (upstream ∧ slice) | 11/16 (68.8%) |
| Supported (fork ∧ slice) | 11/16 (68.8%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vmovq.S | 1 | 16 | 11/16 (68.8%) | 11/16 (68.8%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `vmovq [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovq [mem,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovq [xmm,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovq [xmm,reg] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovq [xmm,mem] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vmovq.S` | core | 16 | 11 | 11 | 64 | {} |  |

## Mnemonic histogram

movq:5 vmovq:5 vmovdqu:4 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × vmovdqu mem,ymm
- 2 × movq imm,reg
- 2 × movq mem,reg
- 1 × subq imm,reg
- 1 × movq reg,mem
- 1 × vmovq reg,xmm
- 1 × vmovq mem,xmm
- 1 × vmovq xmm,xmm
- 1 × vmovq xmm,reg
- 1 × vmovq xmm,mem
- 1 × addq imm,reg
