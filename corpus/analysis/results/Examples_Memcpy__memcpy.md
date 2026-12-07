# Examples_Memcpy__memcpy

source: `kraken-examples/Examples_Memcpy__memcpy.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Memcpy__memcpy.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 10 |
| Kraken parses+semantics, upstream 566929d1 | 10/10 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 10/10 (100.0%) |
| x86isa slice | 10/10 (100.0%) |
| Supported (upstream ∧ slice) | 10/10 (100.0%) |
| Supported (fork ∧ slice) | 10/10 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_Memcpy__memcpy.s | 1 | 10 | 10/10 (100.0%) | 10/10 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Memcpy__memcpy.s` | core | 10 | 10 | 10 | 0 | {} |  |

## Mnemonic histogram

subq:2 movb:2 addq:2 movq:1 jz:1 jnz:1 ret:1

## Operand-form histogram (top 80)

- 2 × subq imm,reg
- 2 × addq imm,reg
- 1 × movq reg,reg
- 1 × jz label
- 1 × movb mem,reg
- 1 × movb reg,mem
- 1 × jnz label
- 1 × ret 
