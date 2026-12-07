# Examples_Examples__p4

source: `kraken-examples/Examples_Examples__p4.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Examples__p4.s, panic entries not entered) | 1 |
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
| Examples_Examples__p4.s | 1 | 2 | 2/2 (100.0%) | 2/2 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Examples__p4.s` | core | 2 | 2 | 2 | 0 | {} |  |

## Mnemonic histogram

mov:1 dec:1

## Operand-form histogram (top 80)

- 1 × mov imm,reg
- 1 × dec reg
