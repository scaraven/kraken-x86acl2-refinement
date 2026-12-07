# Examples_Examples__p7

source: `kraken-examples/Examples_Examples__p7.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Examples__p7.s, panic entries not entered) | 1 |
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
| Examples_Examples__p7.s | 1 | 4 | 4/4 (100.0%) | 4/4 (100.0%) | 1/1 | RIP-relative read of a label in .text (data directive in code): 1 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Examples__p7.s` | core | 4 | 4 | 4 | 0 | {'.text': 1} | RIP-relative read of a label in .text (data directive in code): 1 |

## Mnemonic histogram

nop:2 movl:1 jmp:1

## Operand-form histogram (top 80)

- 2 × nop mem-abs
- 1 × movl mem-rip,reg
- 1 × jmp label
