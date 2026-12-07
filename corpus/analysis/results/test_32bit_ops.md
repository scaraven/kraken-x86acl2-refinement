# test_32bit_ops

source: `kraken-examples/asm_tests/test_32bit_ops.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_32bit_ops.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 27 |
| Kraken parses+semantics, upstream 566929d1 | 27/27 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 27/27 (100.0%) |
| x86isa slice | 27/27 (100.0%) |
| Supported (upstream ∧ slice) | 27/27 (100.0%) |
| Supported (fork ∧ slice) | 27/27 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_32bit_ops.S | 1 | 27 | 27/27 (100.0%) | 27/27 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_32bit_ops.S` | core | 27 | 27 | 27 | 0 | {} |  |

## Mnemonic histogram

movl:12 addl:2 movq:2 xorl:2 subl:1 andl:1 orl:1 negl:1 notl:1 decl:1 leal:1 cmpl:1 shll:1

## Operand-form histogram (top 80)

- 12 × movl imm,reg
- 2 × movq imm,reg
- 1 × addl reg,reg
- 1 × addl imm,reg
- 1 × subl imm,reg
- 1 × xorl imm,reg
- 1 × xorl reg,reg
- 1 × andl imm,reg
- 1 × orl imm,reg
- 1 × negl reg
- 1 × notl reg
- 1 × decl reg
- 1 × leal mem,reg
- 1 × cmpl imm,reg
- 1 × shll imm,reg
