# test_df_cld_std

source: `kraken-examples/asm_tests/test_df_cld_std.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_df_cld_std.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 5 |
| Kraken parses+semantics, upstream 566929d1 | 5/5 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 5/5 (100.0%) |
| x86isa slice | 5/5 (100.0%) |
| Supported (upstream ∧ slice) | 5/5 (100.0%) |
| Supported (fork ∧ slice) | 5/5 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_df_cld_std.S | 1 | 5 | 5/5 (100.0%) | 5/5 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_df_cld_std.S` | core | 5 | 5 | 5 | 0 | {} |  |

## Mnemonic histogram

std:2 movq:1 subq:1 cld:1

## Operand-form histogram (top 80)

- 2 × std 
- 1 × movq imm,reg
- 1 × subq imm,reg
- 1 × cld 
