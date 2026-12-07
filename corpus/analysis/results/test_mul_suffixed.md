# test_mul_suffixed

source: `kraken-examples/asm_tests/test_mul_suffixed.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_mul_suffixed.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 24 |
| Kraken parses+semantics, upstream 566929d1 | 24/24 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 24/24 (100.0%) |
| x86isa slice | 24/24 (100.0%) |
| Supported (upstream ∧ slice) | 24/24 (100.0%) |
| Supported (fork ∧ slice) | 24/24 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_mul_suffixed.S | 1 | 24 | 24/24 (100.0%) | 24/24 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_mul_suffixed.S` | core | 24 | 24 | 24 | 0 | {} |  |

## Mnemonic histogram

movq:18 mulq:2 movl:2 mull:1 mul:1

## Operand-form histogram (top 80)

- 12 × movq reg,reg
- 6 × movq imm,reg
- 2 × mulq reg
- 2 × movl imm,reg
- 1 × mull reg
- 1 × mul reg
