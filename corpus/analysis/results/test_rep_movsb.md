# test_rep_movsb

source: `kraken-examples/asm_tests/test_rep_movsb.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_rep_movsb.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 33 |
| Kraken parses+semantics, upstream 566929d1 | 33/33 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 33/33 (100.0%) |
| x86isa slice | 33/33 (100.0%) |
| Supported (upstream ∧ slice) | 33/33 (100.0%) |
| Supported (fork ∧ slice) | 33/33 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_rep_movsb.S | 1 | 33 | 33/33 (100.0%) | 33/33 (100.0%) | 1/1 | rep string instruction (x86isa: one iteration per step): 3 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_rep_movsb.S` | core | 33 | 33 | 33 | 64 | {} | rep string instruction (x86isa: one iteration per step): 3 |

## Mnemonic histogram

movq:15 leaq:8 subq:5 rep movsb:3 movsq:1 addq:1

## Operand-form histogram (top 80)

- 8 × leaq mem,reg
- 5 × movq imm,reg
- 5 × movq mem,reg
- 4 × subq reg,reg
- 3 × rep movsb 
- 2 × movq reg,mem
- 2 × movq reg,reg
- 1 × subq imm,reg
- 1 × movq imm,mem
- 1 × movsq 
- 1 × addq imm,reg
