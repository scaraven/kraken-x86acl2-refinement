# Examples_CallConv_SysVInc__prog

source: `kraken-examples/Examples_CallConv_SysVInc__prog.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_CallConv_SysVInc__prog.s, panic entries not entered) | 1 |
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
| Examples_CallConv_SysVInc__prog.s | 1 | 7 | 7/7 (100.0%) | 7/7 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_CallConv_SysVInc__prog.s` | core | 7 | 7 | 7 | 8 | {} |  |

## Mnemonic histogram

addq:2 ret:2 movq:1 subq:1 call:1

## Operand-form histogram (top 80)

- 2 × addq imm,reg
- 2 × ret 
- 1 × movq reg,reg
- 1 × subq imm,reg
- 1 × call label
