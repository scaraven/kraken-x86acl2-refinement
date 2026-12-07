# test_lea_addr32

source: `kraken-examples/asm_tests/test_lea_addr32.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_lea_addr32.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 13 |
| Kraken parses+semantics, upstream 566929d1 | 13/13 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 13/13 (100.0%) |
| x86isa slice | 13/13 (100.0%) |
| Supported (upstream ∧ slice) | 13/13 (100.0%) |
| Supported (fork ∧ slice) | 13/13 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_lea_addr32.S | 1 | 13 | 13/13 (100.0%) | 13/13 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_lea_addr32.S` | core | 13 | 13 | 13 | 0 | {} |  |

## Mnemonic histogram

leaq:12 movl:1

## Operand-form histogram (top 80)

- 12 × leaq mem,reg
- 1 × movl imm,reg
