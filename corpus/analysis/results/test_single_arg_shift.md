# test_single_arg_shift

source: `kraken-examples/asm_tests/test_single_arg_shift.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_single_arg_shift.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 21 |
| Kraken parses+semantics, upstream 566929d1 | 21/21 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 21/21 (100.0%) |
| x86isa slice | 21/21 (100.0%) |
| Supported (upstream ∧ slice) | 21/21 (100.0%) |
| Supported (fork ∧ slice) | 21/21 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_single_arg_shift.S | 1 | 21 | 21/21 (100.0%) | 21/21 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_single_arg_shift.S` | core | 21 | 21 | 21 | 0 | {} |  |

## Mnemonic histogram

movq:9 shrq:2 shlq:1 sarq:1 salq:1 rolq:1 rorq:1 movl:1 shrl:1 shr:1 rol:1 addq:1

## Operand-form histogram (top 80)

- 9 × movq imm,reg
- 1 × shrq reg
- 1 × shlq reg
- 1 × sarq reg
- 1 × salq reg
- 1 × rolq reg
- 1 × rorq reg
- 1 × movl imm,reg
- 1 × shrl reg
- 1 × shr reg
- 1 × rol reg
- 1 × shrq imm,reg
- 1 × addq imm,reg
