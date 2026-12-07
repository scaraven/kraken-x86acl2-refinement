# Examples_Examples__p3

source: `kraken-examples/Examples_Examples__p3.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Examples__p3.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 7 |
| Kraken parses+semantics, upstream 566929d1 | 7/7 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 7/7 (100.0%) |
| x86isa slice | 7/7 (100.0%) |
| Supported (upstream ∧ slice) | 7/7 (100.0%) |
| Supported (fork ∧ slice) | 7/7 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_Examples__p3.s | 1 | 7 | 7/7 (100.0%) | 7/7 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Examples__p3.s` | core | 7 | 7 | 7 | 0 | {} |  |

## Mnemonic histogram

sub:2 mov:1 jz:1 mulx:1 jmp:1 nop:1

## Operand-form histogram (top 80)

- 2 × sub imm,reg
- 1 × mov imm,reg
- 1 × jz label
- 1 × mulx reg,reg,reg
- 1 × jmp label
- 1 × nop 
