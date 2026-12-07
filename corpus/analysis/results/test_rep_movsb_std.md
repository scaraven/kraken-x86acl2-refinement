# test_rep_movsb_std

source: `kraken-examples/asm_tests/test_rep_movsb_std.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rep_movsb_std.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 27 |
| Kraken parses+semantics, upstream 566929d1 | 27/27 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 27/27 (100.0%) |
| x86isa slice | 27/27 (100.0%) |
| Supported (upstream ∧ slice) | 27/27 (100.0%) |
| Supported (fork ∧ slice) | 27/27 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rep_movsb_std.S | 1 | 27 | 27/27 (100.0%) | 27/27 (100.0%) | 1/1 | rep string instruction (x86isa: one iteration per step): 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rep_movsb_std.S` | core | 27 | 27 | 27 | 64 | {} | rep string instruction (x86isa: one iteration per step): 2 |

## Mnemonic histogram

movq:12 leaq:6 subq:3 rep movsb:2 std:1 movsq:1 cld:1 addq:1

## Operand-form histogram (top 80)

- 6 × leaq mem,reg
- 4 × movq imm,reg
- 4 × movq mem,reg
- 2 × movq reg,mem
- 2 × movq imm,mem
- 2 × rep movsb 
- 2 × subq reg,reg
- 1 × subq imm,reg
- 1 × std 
- 1 × movsq 
- 1 × cld 
- 1 × addq imm,reg
