# test_pshufb

source: `kraken-examples/asm_tests/test_pshufb.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_pshufb.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 15 |
| Kraken parses+semantics, upstream 566929d1 | 15/15 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 15/15 (100.0%) |
| x86isa slice | 13/15 (86.7%) |
| Supported (upstream ∧ slice) | 13/15 (86.7%) |
| Supported (fork ∧ slice) | 13/15 (86.7%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_pshufb.S | 1 | 15 | 13/15 (86.7%) | 13/15 (86.7%) | 0/1 | alignment-checked SSE/AVX memory access: 3 |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `pshufb [xmm,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`
- 1 × `pshufb [mem,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_pshufb.S` | core | 15 | 13 | 13 | 32 | {} | alignment-checked SSE/AVX memory access: 3 |

## Mnemonic histogram

movq:8 movdqa:3 pshufb:2 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq imm,reg
- 4 × movq reg,mem
- 3 × movdqa mem,xmm
- 1 × subq imm,reg
- 1 × pshufb xmm,xmm
- 1 × pshufb mem,xmm
- 1 × addq imm,reg
