# test_symbol_operands

source: `kraken-examples/asm_tests/test_symbol_operands.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_symbol_operands.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 18 |
| Kraken parses+semantics, upstream 566929d1 | 18/18 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 18/18 (100.0%) |
| x86isa slice | 18/18 (100.0%) |
| Supported (upstream ∧ slice) | 18/18 (100.0%) |
| Supported (fork ∧ slice) | 18/18 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_symbol_operands.S | 1 | 18 | 18/18 (100.0%) | 18/18 (100.0%) | 1/1 | absolute address (sym as disp/imm): 5; function address taken (lea fn(%rip)): 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_symbol_operands.S` | core | 18 | 18 | 18 | 0 | {'.text': 2} | absolute address (sym as disp/imm): 5; function address taken (lea fn(%rip)): 2 |

## Mnemonic histogram

movq:4 subq:4 leaq:3 pushq:2 popq:2 movl:2 cmpq:1

## Operand-form histogram (top 80)

- 3 × subq reg,reg
- 2 × leaq mem-rip,reg
- 2 × pushq imm
- 2 × movq mem-sym+reg,reg
- 2 × popq reg
- 2 × movl imm,reg
- 1 × movq imm-sym,reg
- 1 × leaq mem-abs-sym,reg
- 1 × movq reg,reg
- 1 × subq imm-sym,reg
- 1 × cmpq reg,reg
