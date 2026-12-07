# test_vpternlogd

source: `kraken-examples/asm_tests/test_vpternlogd.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vpternlogd.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 44 |
| Kraken parses+semantics, upstream 566929d1 | 44/44 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 44/44 (100.0%) |
| x86isa slice | 27/44 (61.4%) |
| Supported (upstream ∧ slice) | 27/44 (61.4%) |
| Supported (fork ∧ slice) | 27/44 (61.4%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vpternlogd.S | 1 | 44 | 27/44 (61.4%) | 27/44 (61.4%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 7 × `vmovdqu32 [zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpternlogd [imm,zmm,zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 3 × `vmovdqu32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpternlogd [imm,mem,zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpternlogd [imm,ymm,ymm,ymm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpternlogd [imm,xmm,xmm,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vpternlogd.S` | core | 44 | 27 | 27 | 256 | {} |  |

## Mnemonic histogram

movq:25 vmovdqu32:10 vpternlogd:7 subq:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 7 × vmovdqu32 zmm,zmm
- 4 × vpternlogd imm,zmm,zmm,zmm
- 3 × vmovdqu32 mem,zmm
- 1 × subq imm,reg
- 1 × vpternlogd imm,mem,zmm,zmm
- 1 × vpternlogd imm,ymm,ymm,ymm
- 1 × vpternlogd imm,xmm,xmm,xmm
- 1 × addq imm,reg
