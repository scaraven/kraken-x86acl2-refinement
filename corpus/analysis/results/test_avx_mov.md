# test_avx_mov

source: `kraken-examples/asm_tests/test_avx_mov.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_avx_mov.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 34 |
| Kraken parses+semantics, upstream 566929d1 | 34/34 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 34/34 (100.0%) |
| x86isa slice | 34/34 (100.0%) |
| Supported (upstream ∧ slice) | 34/34 (100.0%) |
| Supported (fork ∧ slice) | 34/34 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_avx_mov.S | 1 | 34 | 34/34 (100.0%) | 34/34 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_avx_mov.S` | core | 34 | 34 | 34 | 0 | {} |  |

## Mnemonic histogram

pushq:14 movq:8 popq:6 vmovups:4 movups:2

## Operand-form histogram (top 80)

- 8 × pushq imm
- 8 × movq mem,reg
- 6 × pushq reg
- 6 × popq reg
- 1 × movups mem,xmm
- 1 × movups xmm,mem
- 1 × vmovups mem,xmm
- 1 × vmovups xmm,mem
- 1 × vmovups mem,ymm
- 1 × vmovups ymm,mem
