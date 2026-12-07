# Examples_Examples__dynamic_stack_example

source: `kraken-examples/Examples_Examples__dynamic_stack_example.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_Examples__dynamic_stack_example.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 9 |
| Kraken parses+semantics, upstream 566929d1 | 9/9 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 9/9 (100.0%) |
| x86isa slice | 9/9 (100.0%) |
| Supported (upstream ∧ slice) | 9/9 (100.0%) |
| Supported (fork ∧ slice) | 9/9 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_Examples__dynamic_stack_example.s | 1 | 9 | 9/9 (100.0%) | 9/9 (100.0%) | 1/1 | red zone (negative offset from %rsp): 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_Examples__dynamic_stack_example.s` | core | 9 | 9 | 9 | 0 | {} | red zone (negative offset from %rsp): 2 |

## Mnemonic histogram

movq:8 leaq:1

## Operand-form histogram (top 80)

- 2 × movq reg,reg
- 2 × movq imm,reg
- 2 × movq mem,reg
- 1 × movq imm,mem
- 1 × leaq mem,reg
- 1 × movq reg,mem
