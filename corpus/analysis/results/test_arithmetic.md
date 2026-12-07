# test_arithmetic

source: `kraken-examples/asm_tests/test_arithmetic.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_arithmetic.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 29 |
| Kraken parses+semantics, upstream 566929d1 | 29/29 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 29/29 (100.0%) |
| x86isa slice | 27/29 (93.1%) |
| Supported (upstream ∧ slice) | 27/29 (93.1%) |
| Supported (fork ∧ slice) | 27/29 (93.1%) |
| core functions fully Supported (upstream) | 0/1 (0.0%) |
| core functions fully Supported (fork) | 0/1 (0.0%) |
| ... and free of hard R blockers (fork) | 0/1 (0.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_arithmetic.S | 1 | 29 | 27/29 (93.1%) | 27/29 (93.1%) | 0/1 |  |

## Instructions outside Supported in core functions (count, form, reason)

- 1 × `adcxq [reg,reg] X:legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub`
- 1 × `adoxq [reg,reg] X:legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_arithmetic.S` | core | 29 | 27 | 27 | 0 | {} |  |

## Mnemonic histogram

movq:13 addq:3 xorq:3 subq:2 adcq:1 negq:1 decq:1 sbbq:1 adcxq:1 adoxq:1 mulxq:1 cmpq:1

## Operand-form histogram (top 80)

- 13 × movq imm,reg
- 3 × addq imm,reg
- 3 × xorq reg,reg
- 2 × subq imm,reg
- 1 × adcq imm,reg
- 1 × negq reg
- 1 × decq reg
- 1 × sbbq imm,reg
- 1 × adcxq reg,reg
- 1 × adoxq reg,reg
- 1 × mulxq reg,reg,reg
- 1 × cmpq imm,reg
