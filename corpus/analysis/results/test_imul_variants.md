# test_imul_variants

source: `kraken-examples/asm_tests/test_imul_variants.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_imul_variants.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 40 |
| Kraken parses+semantics, upstream 566929d1 | 40/40 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 40/40 (100.0%) |
| x86isa slice | 40/40 (100.0%) |
| Supported (upstream ∧ slice) | 40/40 (100.0%) |
| Supported (fork ∧ slice) | 40/40 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_imul_variants.S | 1 | 40 | 40/40 (100.0%) | 40/40 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_imul_variants.S` | core | 40 | 40 | 40 | 0 | {} |  |

## Mnemonic histogram

movq:14 imul:7 xorq:5 imulq:3 setc:3 movb:2 movw:2 movl:2 subq:2

## Operand-form histogram (top 80)

- 10 × movq imm,reg
- 5 × xorq reg,reg
- 4 × imul reg
- 3 × setc reg
- 2 × movb imm,reg
- 2 × movw imm,reg
- 2 × movl imm,reg
- 2 × movq reg,reg
- 2 × subq imm,reg
- 2 × movq imm,mem
- 1 × imulq reg,reg
- 1 × imulq imm,reg,reg
- 1 × imul reg,reg
- 1 × imulq reg
- 1 × imul mem,reg
- 1 × imul imm,mem,reg
