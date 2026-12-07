# test_sar_large_count

source: `kraken-examples/asm_tests/test_sar_large_count.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_sar_large_count.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 86 |
| Kraken parses+semantics, upstream 566929d1 | 86/86 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 86/86 (100.0%) |
| x86isa slice | 86/86 (100.0%) |
| Supported (upstream ∧ slice) | 86/86 (100.0%) |
| Supported (fork ∧ slice) | 86/86 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_sar_large_count.S | 1 | 86 | 86/86 (100.0%) | 86/86 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_sar_large_count.S` | core | 86 | 86 | 86 | 0 | {} |  |

## Mnemonic histogram

movb:24 rclq:24 movw:13 sarw:13 sarb:12

## Operand-form histogram (top 80)

- 24 × movb imm,reg
- 24 × rclq imm,reg
- 13 × movw imm,reg
- 7 × sarw imm,reg
- 6 × sarb imm,reg
- 6 × sarb reg,reg
- 6 × sarw reg,reg
