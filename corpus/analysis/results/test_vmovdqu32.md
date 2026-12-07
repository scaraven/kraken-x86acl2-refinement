# test_vmovdqu32

source: `kraken-examples/asm_tests/test_vmovdqu32.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vmovdqu32.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 35 |
| Kraken parses+semantics, upstream 566929d1 | 35/35 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 35/35 (100.0%) |
| x86isa slice | 28/35 (80.0%) |
| Supported (upstream ∧ slice) | 28/35 (80.0%) |
| Supported (fork ∧ slice) | 28/35 (80.0%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vmovdqu32.S | 1 | 35 | 28/35 (80.0%) | 28/35 (80.0%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 3 × `vmovdqu32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [zmm,mem] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [mem,ymm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [mem,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vmovdqu32.S` | core | 35 | 28 | 28 | 256 | {} |  |

## Mnemonic histogram

movq:26 vmovdqu32:7 subq:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 3 × vmovdqu32 mem,zmm
- 1 × subq imm,reg
- 1 × vmovdqu32 zmm,mem
- 1 × vmovdqu32 zmm,zmm
- 1 × vmovdqu32 mem,ymm
- 1 × vmovdqu32 mem,xmm
- 1 × movq mem,reg
- 1 × addq imm,reg
