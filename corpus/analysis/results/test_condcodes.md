# test_condcodes

source: `kraken-examples/asm_tests/test_condcodes.S`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from test_condcodes.S, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 62 |
| Kraken parses+semantics, upstream 566929d1 | 62/62 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 62/62 (100.0%) |
| x86isa slice | 62/62 (100.0%) |
| Supported (upstream ∧ slice) | 62/62 (100.0%) |
| Supported (fork ∧ slice) | 62/62 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| test_condcodes.S | 1 | 62 | 62/62 (100.0%) | 62/62 (100.0%) | 1/1 |  |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `test_condcodes.S` | core | 62 | 62 | 62 | 0 | {} |  |

## Mnemonic histogram

movq:24 addq:4 cmpq:3 setge:3 setg:3 seto:2 setno:2 cmovo:2 cmovno:2 subq:2 sets:2 cmovs:2 cmovns:2 setp:2 setnp:2 cmovge:2 cmovg:2 setns:1

## Operand-form histogram (top 80)

- 24 × movq imm,reg
- 4 × addq imm,reg
- 3 × setge reg
- 3 × setg reg
- 2 × seto reg
- 2 × setno reg
- 2 × cmovo reg,reg
- 2 × cmovno reg,reg
- 2 × subq imm,reg
- 2 × sets reg
- 2 × cmovs reg,reg
- 2 × cmovns reg,reg
- 2 × setp reg
- 2 × setnp reg
- 2 × cmovge reg,reg
- 2 × cmovg reg,reg
- 2 × cmpq imm,reg
- 1 × setns reg
- 1 × cmpq reg,reg
