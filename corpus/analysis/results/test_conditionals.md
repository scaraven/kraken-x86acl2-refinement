# test_conditionals

source: `kraken-examples/asm_tests/test_conditionals.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_conditionals.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 17 |
| Kraken parses+semantics, upstream 566929d1 | 17/17 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 17/17 (100.0%) |
| x86isa slice | 17/17 (100.0%) |
| Supported (upstream ∧ slice) | 17/17 (100.0%) |
| Supported (fork ∧ slice) | 17/17 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_conditionals.S | 1 | 17 | 17/17 (100.0%) | 17/17 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_conditionals.S` | core | 17 | 17 | 17 | 0 | {} |  |

## Mnemonic histogram

movq:10 addq:2 setc:2 testq:1 xorq:1 setnc:1

## Operand-form histogram (top 80)

- 10 × movq imm,reg
- 2 × addq imm,reg
- 2 × setc reg
- 1 × testq reg,reg
- 1 × xorq reg,reg
- 1 × setnc reg
