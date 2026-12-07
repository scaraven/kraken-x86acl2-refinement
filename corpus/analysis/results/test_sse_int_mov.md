# test_sse_int_mov

source: `kraken-examples/asm_tests/test_sse_int_mov.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_sse_int_mov.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 15 |
| Kraken parses+semantics, upstream 566929d1 | 15/15 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 15/15 (100.0%) |
| x86isa slice | 15/15 (100.0%) |
| Supported (upstream ∧ slice) | 15/15 (100.0%) |
| Supported (fork ∧ slice) | 15/15 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_sse_int_mov.S | 1 | 15 | 15/15 (100.0%) | 15/15 (100.0%) | 1/1 | alignment-checked SSE/AVX memory access: 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_sse_int_mov.S` | core | 15 | 15 | 15 | 64 | {} | alignment-checked SSE/AVX memory access: 2 |

## Mnemonic histogram

movq:8 movdqa:3 movdqu:2 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq mem,reg
- 2 × movq imm,reg
- 2 × movq reg,mem
- 1 × subq imm,reg
- 1 × movdqa mem,xmm
- 1 × movdqu mem,xmm
- 1 × movdqa xmm,mem
- 1 × movdqu xmm,mem
- 1 × movdqa xmm,xmm
- 1 × addq imm,reg
