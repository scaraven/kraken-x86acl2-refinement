# test_vmovdqu

source: `kraken-examples/asm_tests/test_vmovdqu.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vmovdqu.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 16 |
| Kraken parses+semantics, upstream 566929d1 | 16/16 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 16/16 (100.0%) |
| x86isa slice | 16/16 (100.0%) |
| Supported (upstream ∧ slice) | 16/16 (100.0%) |
| Supported (fork ∧ slice) | 16/16 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_vmovdqu.S | 1 | 16 | 16/16 (100.0%) | 16/16 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vmovdqu.S` | core | 16 | 16 | 16 | 96 | {} |  |

## Mnemonic histogram

movq:8 vmovdqu:6 subq:1 addq:1

## Operand-form histogram (top 80)

- 4 × movq mem,reg
- 2 × vmovdqu mem,ymm
- 2 × movq imm,reg
- 2 × movq reg,mem
- 1 × subq imm,reg
- 1 × vmovdqu mem,xmm
- 1 × vmovdqu ymm,ymm
- 1 × vmovdqu xmm,xmm
- 1 × vmovdqu ymm,mem
- 1 × addq imm,reg
