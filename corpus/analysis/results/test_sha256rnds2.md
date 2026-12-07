# test_sha256rnds2

source: `kraken-examples/asm_tests/test_sha256rnds2.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_sha256rnds2.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 20 |
| Kraken parses+semantics, upstream 566929d1 | 20/20 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 20/20 (100.0%) |
| x86isa slice | 18/20 (90.0%) |
| Supported (upstream ∧ slice) | 18/20 (90.0%) |
| Supported (fork ∧ slice) | 18/20 (90.0%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_sha256rnds2.S | 1 | 20 | 18/20 (90.0%) | 18/20 (90.0%) | 0/1 | alignment-checked SSE/AVX memory access: 4 |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `sha256rnds2 [xmm,xmm] X:SHA extensions: absent from x86isa`
- 1 × `sha256rnds2 [mem,xmm] X:SHA extensions: absent from x86isa`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_sha256rnds2.S` | core | 20 | 18 | 18 | 48 | {} | alignment-checked SSE/AVX memory access: 4 |

## Mnemonic histogram

movq:12 movdqa:4 sha256rnds2:2 subq:1 addq:1

## Operand-form histogram (top 80)

- 6 × movq imm,reg
- 6 × movq reg,mem
- 4 × movdqa mem,xmm
- 1 × subq imm,reg
- 1 × sha256rnds2 xmm,xmm
- 1 × sha256rnds2 mem,xmm
- 1 × addq imm,reg
