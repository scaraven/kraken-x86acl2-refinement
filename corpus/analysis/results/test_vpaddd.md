# test_vpaddd

source: `kraken-examples/asm_tests/test_vpaddd.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vpaddd.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 35 |
| Kraken parses+semantics, upstream 566929d1 | 35/35 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 35/35 (100.0%) |
| x86isa slice | 30/35 (85.7%) |
| Supported (upstream ∧ slice) | 30/35 (85.7%) |
| Supported (fork ∧ slice) | 30/35 (85.7%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vpaddd.S | 1 | 35 | 30/35 (85.7%) | 30/35 (85.7%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 2 × `vmovdqu32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpaddd [zmm,zmm,zmm] X:EVEX/zmm form`
- 1 × `vpaddd [mem,zmm,zmm] X:EVEX/zmm form`
- 1 × `vmovdqu32 [zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vpaddd.S` | core | 35 | 30 | 30 | 256 | {} |  |

## Mnemonic histogram

movq:25 vpaddd:5 vmovdqu32:3 subq:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 2 × vmovdqu32 mem,zmm
- 2 × vpaddd xmm,xmm,xmm
- 1 × subq imm,reg
- 1 × vpaddd zmm,zmm,zmm
- 1 × vpaddd mem,zmm,zmm
- 1 × vpaddd ymm,ymm,ymm
- 1 × vmovdqu32 zmm,zmm
- 1 × addq imm,reg
