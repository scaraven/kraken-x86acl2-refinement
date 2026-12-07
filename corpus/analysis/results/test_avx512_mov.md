# test_avx512_mov

source: `kraken-examples/asm_tests/test_avx512_mov.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_avx512_mov.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 14 |
| Kraken parses+semantics, upstream 566929d1 | 14/14 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 14/14 (100.0%) |
| x86isa slice | 11/14 (78.6%) |
| Supported (upstream ∧ slice) | 11/14 (78.6%) |
| Supported (fork ∧ slice) | 11/14 (78.6%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_avx512_mov.S | 1 | 14 | 11/14 (78.6%) | 11/14 (78.6%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `vmovups [mem,zmm] X:EVEX/zmm form`
- 1 × `vmovups [zmm,zmm] X:EVEX/zmm form`
- 1 × `vmovups [zmm,mem] X:EVEX/zmm form`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_avx512_mov.S` | core | 14 | 11 | 11 | 128 | {} |  |

## Mnemonic histogram

movq:9 vmovups:3 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq imm,reg
- 4 × movq reg,mem
- 1 × subq imm,reg
- 1 × vmovups mem,zmm
- 1 × vmovups zmm,zmm
- 1 × vmovups zmm,mem
- 1 × movq mem,reg
- 1 × addq imm,reg
