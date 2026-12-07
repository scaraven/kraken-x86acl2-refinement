# test_vprord

source: `kraken-examples/asm_tests/test_vprord.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vprord.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 35 |
| Kraken parses+semantics, upstream 566929d1 | 35/35 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 35/35 (100.0%) |
| x86isa slice | 27/35 (77.1%) |
| Supported (upstream ∧ slice) | 27/35 (77.1%) |
| Supported (fork ∧ slice) | 27/35 (77.1%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vprord.S | 1 | 35 | 27/35 (77.1%) | 27/35 (77.1%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 4 × `vprord [imm,zmm,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vmovdqu32 [mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vprord [imm,mem,zmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vprord [imm,ymm,ymm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vprord [imm,xmm,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vprord.S` | core | 35 | 27 | 27 | 256 | {} |  |

## Mnemonic histogram

movq:25 vprord:7 subq:1 vmovdqu32:1 addq:1

## Operand-form histogram (top 80)

- 16 × movq reg,mem
- 9 × movq imm,reg
- 4 × vprord imm,zmm,zmm
- 1 × subq imm,reg
- 1 × vmovdqu32 mem,zmm
- 1 × vprord imm,mem,zmm
- 1 × vprord imm,ymm,ymm
- 1 × vprord imm,xmm,xmm
- 1 × addq imm,reg
