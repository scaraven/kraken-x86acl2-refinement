# test_zero_extend

source: `kraken-examples/asm_tests/test_zero_extend.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_zero_extend.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 12 |
| Kraken parses+semantics, upstream 566929d1 | 12/12 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 12/12 (100.0%) |
| x86isa slice | 12/12 (100.0%) |
| Supported (upstream ∧ slice) | 12/12 (100.0%) |
| Supported (fork ∧ slice) | 12/12 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_zero_extend.S | 1 | 12 | 12/12 (100.0%) | 12/12 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_zero_extend.S` | core | 12 | 12 | 12 | 0 | {} |  |

## Mnemonic histogram

movq:8 movzbl:2 movzwl:1 movzbq:1

## Operand-form histogram (top 80)

- 8 × movq imm,reg
- 2 × movzbl reg,reg
- 1 × movzwl reg,reg
- 1 × movzbq reg,reg
