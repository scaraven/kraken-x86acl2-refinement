# TacticsTests__kprologueTestProgram

source: `kraken-examples/TacticsTests__kprologueTestProgram.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from TacticsTests__kprologueTestProgram.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 1 |
| Kraken parses+semantics, upstream 566929d1 | 1/1 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 1/1 (100.0%) |
| x86isa slice | 1/1 (100.0%) |
| Supported (upstream ∧ slice) | 1/1 (100.0%) |
| Supported (fork ∧ slice) | 1/1 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| TacticsTests__kprologueTestProgram.s | 1 | 1 | 1/1 (100.0%) | 1/1 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `TacticsTests__kprologueTestProgram.s` | core | 1 | 1 | 1 | 0 | {} |  |

## Mnemonic histogram

mov:1

## Operand-form histogram (top 80)

- 1 × mov imm,reg
