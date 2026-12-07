# test_vzeroupper

source: `kraken-examples/asm_tests/test_vzeroupper.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_vzeroupper.S, panic entries not entered) | 1 |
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
| test_vzeroupper.S | 1 | 9 | 9/9 (100.0%) | 9/9 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_vzeroupper.S` | core | 9 | 9 | 9 | 64 | {} |  |

## Mnemonic histogram

vmovdqu:4 movq:2 subq:1 vzeroupper:1 addq:1

## Operand-form histogram (top 80)

- 4 × vmovdqu mem,ymm
- 1 × subq imm,reg
- 1 × movq imm,reg
- 1 × movq reg,mem
- 1 × vzeroupper 
- 1 × addq imm,reg
