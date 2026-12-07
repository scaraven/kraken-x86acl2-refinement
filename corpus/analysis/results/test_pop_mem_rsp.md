# test_pop_mem_rsp

source: `kraken-examples/asm_tests/test_pop_mem_rsp.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_pop_mem_rsp.S, panic entries not entered) | 1 |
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
| test_pop_mem_rsp.S | 1 | 12 | 12/12 (100.0%) | 12/12 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_pop_mem_rsp.S` | core | 12 | 12 | 12 | 0 | {} |  |

## Mnemonic histogram

mov:2 pushq:2 popq:2 movq:2 sub:2 xor:2

## Operand-form histogram (top 80)

- 2 × mov reg,reg
- 2 × pushq reg
- 2 × movq mem,reg
- 2 × sub reg,reg
- 2 × xor reg,reg
- 1 × popq mem
- 1 × popq reg
