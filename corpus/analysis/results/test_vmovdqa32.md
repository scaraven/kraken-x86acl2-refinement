# test_vmovdqa32

source: `kraken-examples/asm_tests/test_vmovdqa32.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vmovdqa32.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 33 |
| Kraken parses+semantics, upstream 566929d1 | 33/33 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 33/33 (100.0%) |
| x86isa slice | 28/33 (84.8%) |
| Supported (upstream ∧ slice) | 28/33 (84.8%) |
| Supported (fork ∧ slice) | 28/33 (84.8%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vmovdqa32.S | 1 | 33 | 28/33 (84.8%) | 28/33 (84.8%) | 0/1 | alignment-checked SSE/AVX memory access: 4 |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `vmovdqa32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqa32 [zmm,mem] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqa32 [mem,ymm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqa32 [mem,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqa32 [zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vmovdqa32.S` | core | 33 | 28 | 28 | 256 | {} | alignment-checked SSE/AVX memory access: 4 |

## Mnemonic histogram

movq:26 vmovdqa32:5 subq:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 1 × subq imm,reg
- 1 × vmovdqa32 mem,zmm
- 1 × vmovdqa32 zmm,mem
- 1 × vmovdqa32 mem,ymm
- 1 × vmovdqa32 mem,xmm
- 1 × vmovdqa32 zmm,zmm
- 1 × movq mem,reg
- 1 × addq imm,reg
