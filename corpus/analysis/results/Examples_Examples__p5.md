# Examples_Examples__p5

source: `kraken-examples/Examples_Examples__p5.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Examples__p5.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 3 |
| Kraken parses+semantics, upstream 566929d1 | 3/3 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 3/3 (100.0%) |
| x86isa slice | 3/3 (100.0%) |
| Supported (upstream ∧ slice) | 3/3 (100.0%) |
| Supported (fork ∧ slice) | 3/3 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_Examples__p5.s | 1 | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Examples__p5.s` | core | 3 | 3 | 3 | 0 | {} |  |

## Mnemonic histogram

dec:2 mov:1

## Operand-form histogram (top 80)

- 2 × dec reg
- 1 × mov imm,reg
