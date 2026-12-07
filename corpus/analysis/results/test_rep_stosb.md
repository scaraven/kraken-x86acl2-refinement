# test_rep_stosb

source: `kraken-examples/asm_tests/test_rep_stosb.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rep_stosb.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 25 |
| Kraken parses+semantics, upstream 566929d1 | 25/25 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 25/25 (100.0%) |
| x86isa slice | 25/25 (100.0%) |
| Supported (upstream ∧ slice) | 25/25 (100.0%) |
| Supported (fork ∧ slice) | 25/25 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rep_stosb.S | 1 | 25 | 25/25 (100.0%) | 25/25 (100.0%) | 1/1 | rep string instruction (x86isa: one iteration per step): 3 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rep_stosb.S` | core | 25 | 25 | 25 | 64 | {} | rep string instruction (x86isa: one iteration per step): 3 |

## Mnemonic histogram

movq:14 subq:3 leaq:3 rep stosb:2 stosq:1 rep stosw:1 addq:1

## Operand-form histogram (top 80)

- 5 × movq mem,reg
- 4 × movq imm,mem
- 4 × movq imm,reg
- 3 × leaq mem,reg
- 2 × rep stosb 
- 2 × subq reg,reg
- 1 × subq imm,reg
- 1 × movq reg,reg
- 1 × stosq 
- 1 × rep stosw 
- 1 × addq imm,reg
