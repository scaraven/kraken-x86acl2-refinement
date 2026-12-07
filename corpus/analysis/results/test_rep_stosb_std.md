# test_rep_stosb_std

source: `kraken-examples/asm_tests/test_rep_stosb_std.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rep_stosb_std.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 21 |
| Kraken parses+semantics, upstream 566929d1 | 21/21 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 21/21 (100.0%) |
| x86isa slice | 21/21 (100.0%) |
| Supported (upstream ∧ slice) | 21/21 (100.0%) |
| Supported (fork ∧ slice) | 21/21 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rep_stosb_std.S | 1 | 21 | 21/21 (100.0%) | 21/21 (100.0%) | 1/1 | rep string instruction (x86isa: one iteration per step): 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rep_stosb_std.S` | core | 21 | 21 | 21 | 64 | {} | rep string instruction (x86isa: one iteration per step): 2 |

## Mnemonic histogram

movq:11 subq:2 leaq:2 std:1 rep stosb:1 stosq:1 rep stosw:1 cld:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq imm,mem
- 4 × movq mem,reg
- 3 × movq imm,reg
- 2 × leaq mem,reg
- 1 × subq imm,reg
- 1 × std 
- 1 × rep stosb 
- 1 × stosq 
- 1 × rep stosw 
- 1 × cld 
- 1 × subq reg,reg
- 1 × addq imm,reg
