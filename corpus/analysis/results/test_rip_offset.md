# test_rip_offset

source: `kraken-examples/asm_tests/test_rip_offset.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rip_offset.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 4 |
| Kraken parses+semantics, upstream 566929d1 | 4/4 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 4/4 (100.0%) |
| x86isa slice | 4/4 (100.0%) |
| Supported (upstream ∧ slice) | 4/4 (100.0%) |
| Supported (fork ∧ slice) | 4/4 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rip_offset.S | 1 | 4 | 4/4 (100.0%) | 4/4 (100.0%) | 1/1 | function address taken (lea fn(%rip)): 1 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rip_offset.S` | core | 4 | 4 | 4 | 0 | {'pc': 1, '.text': 1} | function address taken (lea fn(%rip)): 1 |

## Mnemonic histogram

lea:2 subq:1 movl:1

## Operand-form histogram (top 80)

- 2 × lea mem-rip,reg
- 1 × subq reg,reg
- 1 × movl imm,reg
