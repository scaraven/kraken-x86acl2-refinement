# test_vpsrld

source: `kraken-examples/asm_tests/test_vpsrld.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vpsrld.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 36 |
| Kraken parses+semantics, upstream 566929d1 | 36/36 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 36/36 (100.0%) |
| x86isa slice | 27/36 (75.0%) |
| Supported (upstream ∧ slice) | 27/36 (75.0%) |
| Supported (fork ∧ slice) | 27/36 (75.0%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vpsrld.S | 1 | 36 | 27/36 (75.0%) | 27/36 (75.0%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 5 × `vpsrld [imm,zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpsrld [imm,mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpsrld [imm,ymm,ymm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpsrld [imm,xmm,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vpsrld.S` | core | 36 | 27 | 27 | 256 | {} |  |

## Mnemonic histogram

movq:25 vpsrld:8 subq:1 vmovdqu32:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 5 × vpsrld imm,zmm,zmm
- 1 × subq imm,reg
- 1 × vmovdqu32 mem,zmm
- 1 × vpsrld imm,mem,zmm
- 1 × vpsrld imm,ymm,ymm
- 1 × vpsrld imm,xmm,xmm
- 1 × addq imm,reg
