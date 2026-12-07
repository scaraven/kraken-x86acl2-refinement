# test_shifts

source: `kraken-examples/asm_tests/test_shifts.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_shifts.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 22 |
| Kraken parses+semantics, upstream 566929d1 | 22/22 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 22/22 (100.0%) |
| x86isa slice | 22/22 (100.0%) |
| Supported (upstream ∧ slice) | 22/22 (100.0%) |
| Supported (fork ∧ slice) | 22/22 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_shifts.S | 1 | 22 | 22/22 (100.0%) | 22/22 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_shifts.S` | core | 22 | 22 | 22 | 0 | {} |  |

## Mnemonic histogram

movq:9 movl:3 shlq:1 shrq:1 sarq:1 rolq:1 rorq:1 shldq:1 shrdq:1 shrl:1 roll:1 rorl:1

## Operand-form histogram (top 80)

- 9 × movq imm,reg
- 3 × movl imm,reg
- 1 × shlq imm,reg
- 1 × shrq imm,reg
- 1 × sarq imm,reg
- 1 × rolq imm,reg
- 1 × rorq imm,reg
- 1 × shldq imm,reg,reg
- 1 × shrdq imm,reg,reg
- 1 × shrl imm,reg
- 1 × roll imm,reg
- 1 × rorl imm,reg
