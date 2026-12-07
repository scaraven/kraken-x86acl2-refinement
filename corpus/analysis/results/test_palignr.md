# test_palignr

source: `kraken-examples/asm_tests/test_palignr.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_palignr.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 19 |
| Kraken parses+semantics, upstream 566929d1 | 19/19 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 19/19 (100.0%) |
| x86isa slice | 15/19 (78.9%) |
| Supported (upstream ∧ slice) | 15/19 (78.9%) |
| Supported (fork ∧ slice) | 15/19 (78.9%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_palignr.S | 1 | 19 | 15/19 (78.9%) | 15/19 (78.9%) | 0/1 | alignment-checked SSE/AVX memory access: 5 |

## Instructions outside Supported in core functions (count, form, reason)

- 3 × `palignr [imm,xmm,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`
- 1 × `palignr [imm,mem,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_palignr.S` | core | 19 | 15 | 15 | 32 | {} | alignment-checked SSE/AVX memory access: 5 |

## Mnemonic histogram

movq:8 movdqa:5 palignr:4 subq:1 addq:1

## Operand-form histogram (top 80)

- 5 × movdqa mem,xmm
- 4 × movq imm,reg
- 4 × movq reg,mem
- 3 × palignr imm,xmm,xmm
- 1 × subq imm,reg
- 1 × palignr imm,mem,xmm
- 1 × addq imm,reg
