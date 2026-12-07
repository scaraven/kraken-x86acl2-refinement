# test_shift_zero_count

source: `kraken-examples/asm_tests/test_shift_zero_count.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_shift_zero_count.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 15 |
| Kraken parses+semantics, upstream 566929d1 | 15/15 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 15/15 (100.0%) |
| x86isa slice | 15/15 (100.0%) |
| Supported (upstream ∧ slice) | 15/15 (100.0%) |
| Supported (fork ∧ slice) | 15/15 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_shift_zero_count.S | 1 | 15 | 15/15 (100.0%) | 15/15 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_shift_zero_count.S` | core | 15 | 15 | 15 | 0 | {} |  |

## Mnemonic histogram

movq:6 movabsq:1 movl:1 shll:1 shrl:1 sarl:1 roll:1 rorl:1 shldl:1 shrdl:1

## Operand-form histogram (top 80)

- 6 × movq reg,reg
- 1 × movabsq imm,reg
- 1 × movl imm,reg
- 1 × shll imm,reg
- 1 × shrl reg,reg
- 1 × sarl imm,reg
- 1 × roll reg,reg
- 1 × rorl imm,reg
- 1 × shldl imm,reg,reg
- 1 × shrdl reg,reg,reg
