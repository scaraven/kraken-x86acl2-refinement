# Examples_CallConv_Win64Inc__prog

source: `kraken-examples/Examples_CallConv_Win64Inc__prog.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_CallConv_Win64Inc__prog.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 8 |
| Kraken parses+semantics, upstream 566929d1 | 8/8 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 8/8 (100.0%) |
| x86isa slice | 8/8 (100.0%) |
| Supported (upstream ∧ slice) | 8/8 (100.0%) |
| Supported (fork ∧ slice) | 8/8 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_CallConv_Win64Inc__prog.s | 1 | 8 | 8/8 (100.0%) | 8/8 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_CallConv_Win64Inc__prog.s` | core | 8 | 8 | 8 | 40 | {} |  |

## Mnemonic histogram

movq:2 addq:2 ret:2 subq:1 call:1

## Operand-form histogram (top 80)

- 2 × addq imm,reg
- 2 × ret 
- 1 × movq reg,mem
- 1 × movq mem,reg
- 1 × subq imm,reg
- 1 × call label
