# TacticsTests__kstepLabelProgram

source: `kraken-examples/TacticsTests__kstepLabelProgram.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from TacticsTests__kstepLabelProgram.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 2 |
| Kraken parses+semantics, upstream 566929d1 | 2/2 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 2/2 (100.0%) |
| x86isa slice | 2/2 (100.0%) |
| Supported (upstream ∧ slice) | 2/2 (100.0%) |
| Supported (fork ∧ slice) | 2/2 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| TacticsTests__kstepLabelProgram.s | 1 | 2 | 2/2 (100.0%) | 2/2 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `TacticsTests__kstepLabelProgram.s` | core | 2 | 2 | 2 | 0 | {} |  |

## Mnemonic histogram

mov:2

## Operand-form histogram (top 80)

- 2 × mov imm,reg
