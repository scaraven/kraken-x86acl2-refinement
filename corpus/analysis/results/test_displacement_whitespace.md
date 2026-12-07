# test_displacement_whitespace

source: `kraken-examples/asm_tests/test_displacement_whitespace.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_displacement_whitespace.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 10 |
| Kraken parses+semantics, upstream 566929d1 | 10/10 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 10/10 (100.0%) |
| x86isa slice | 10/10 (100.0%) |
| Supported (upstream ∧ slice) | 10/10 (100.0%) |
| Supported (fork ∧ slice) | 10/10 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_displacement_whitespace.S | 1 | 10 | 10/10 (100.0%) | 10/10 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_displacement_whitespace.S` | core | 10 | 10 | 10 | 0 | {} |  |

## Mnemonic histogram

leaq:6 movq:4

## Operand-form histogram (top 80)

- 6 × leaq mem,reg
- 4 × movq imm,reg
