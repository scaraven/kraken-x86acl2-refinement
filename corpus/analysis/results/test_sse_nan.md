# test_sse_nan

source: `kraken-examples/asm_tests/test_sse_nan.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_sse_nan.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 17 |
| Kraken parses+semantics, upstream 566929d1 | 17/17 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 17/17 (100.0%) |
| x86isa slice | 14/17 (82.4%) |
| Supported (upstream ∧ slice) | 14/17 (82.4%) |
| Supported (fork ∧ slice) | 14/17 (82.4%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_sse_nan.S | 1 | 17 | 14/17 (82.4%) | 14/17 (82.4%) | 0/1 | alignment-checked SSE/AVX memory access: 4 |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `addps [xmm,xmm] X:SSE FP arithmetic: needs ACL2 RTL, stubbed`
- 1 × `subps [xmm,xmm] X:SSE FP arithmetic: needs ACL2 RTL, stubbed`
- 1 × `addps [mem,xmm] X:SSE FP arithmetic: needs ACL2 RTL, stubbed`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_sse_nan.S` | core | 17 | 14 | 14 | 32 | {} | alignment-checked SSE/AVX memory access: 4 |

## Mnemonic histogram

movl:8 movaps:4 addps:2 subq:1 subps:1 addq:1

## Operand-form histogram (top 80)

- 8 × movl imm,mem
- 4 × movaps mem,xmm
- 1 × subq imm,reg
- 1 × addps xmm,xmm
- 1 × subps xmm,xmm
- 1 × addps mem,xmm
- 1 × addq imm,reg
