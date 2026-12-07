# test_condition_codes

source: `kraken-examples/asm_tests/test_condition_codes.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_condition_codes.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 19 |
| Kraken parses+semantics, upstream 566929d1 | 19/19 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 19/19 (100.0%) |
| x86isa slice | 19/19 (100.0%) |
| Supported (upstream ∧ slice) | 19/19 (100.0%) |
| Supported (fork ∧ slice) | 19/19 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_condition_codes.S | 1 | 19 | 19/19 (100.0%) | 19/19 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_condition_codes.S` | core | 19 | 19 | 19 | 0 | {} |  |

## Mnemonic histogram

movq:4 cmpq:4 addq:4 jmp:3 jl:2 jle:2

## Operand-form histogram (top 80)

- 4 × movq imm,reg
- 4 × cmpq reg,reg
- 4 × addq imm,reg
- 3 × jmp label
- 2 × jl label
- 2 × jle label
