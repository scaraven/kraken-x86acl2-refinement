# test_pblendw

source: `kraken-examples/asm_tests/test_pblendw.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_pblendw.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 15 |
| Kraken parses+semantics, upstream 566929d1 | 15/15 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 15/15 (100.0%) |
| x86isa slice | 12/15 (80.0%) |
| Supported (upstream ∧ slice) | 12/15 (80.0%) |
| Supported (fork ∧ slice) | 12/15 (80.0%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_pblendw.S | 1 | 15 | 12/15 (80.0%) | 12/15 (80.0%) | 0/1 | alignment-checked SSE/AVX memory access: 4 |

## Instructions outside Supported in core functions (count, form, reason)

- 2 × `pblendw [imm,xmm,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`
- 1 × `pblendw [imm,mem,xmm] X:three-byte 0F 38/0F 3A (absent from x86isa / stubbed)`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_pblendw.S` | core | 15 | 12 | 12 | 32 | {} | alignment-checked SSE/AVX memory access: 4 |

## Mnemonic histogram

movq:6 movdqa:4 pblendw:3 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq reg,mem
- 4 × movdqa mem,xmm
- 2 × movq imm,reg
- 2 × pblendw imm,xmm,xmm
- 1 × subq imm,reg
- 1 × pblendw imm,mem,xmm
- 1 × addq imm,reg
