# test_rsp_absolute

source: `kraken-examples/asm_tests/test_rsp_absolute.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rsp_absolute.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 6 |
| Kraken parses+semantics, upstream 566929d1 | 6/6 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 6/6 (100.0%) |
| x86isa slice | 6/6 (100.0%) |
| Supported (upstream ∧ slice) | 6/6 (100.0%) |
| Supported (fork ∧ slice) | 6/6 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rsp_absolute.S | 1 | 6 | 6/6 (100.0%) | 6/6 (100.0%) | 1/1 | red zone (negative offset from %rsp): 1 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rsp_absolute.S` | core | 6 | 6 | 6 | 24 | {} | red zone (negative offset from %rsp): 1 |

## Mnemonic histogram

movq:4 pushq:1 subq:1

## Operand-form histogram (top 80)

- 2 × movq reg,reg
- 2 × movq mem,reg
- 1 × pushq imm
- 1 × subq imm,reg
