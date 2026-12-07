# Examples_CallConv_Win64Spill__prog

source: `kraken-examples/Examples_CallConv_Win64Spill__prog.s`

| metric | value |
|---|---|
| functions in file | 1 |
| core functions (reachable from Examples_CallConv_Win64Spill__prog.s, panic entries not entered) | 1 |
| instructions in core functions (all rows below count core functions only) | 5 |
| Kraken parses+semantics, upstream 566929d1 | 5/5 (100.0%) |
| Kraken parses+semantics, fork 6930e39 | 5/5 (100.0%) |
| x86isa slice | 5/5 (100.0%) |
| Supported (upstream ∧ slice) | 5/5 (100.0%) |
| Supported (fork ∧ slice) | 5/5 (100.0%) |
| core functions fully Supported (upstream) | 1/1 (100.0%) |
| core functions fully Supported (fork) | 1/1 (100.0%) |
| ... and free of hard R blockers (fork) | 1/1 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| Examples_CallConv_Win64Spill__prog.s | 1 | 5 | 5/5 (100.0%) | 5/5 (100.0%) | 1/1 | alignment-checked SSE/AVX memory access: 2 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `Examples_CallConv_Win64Spill__prog.s` | core | 5 | 5 | 5 | 24 | {} | alignment-checked SSE/AVX memory access: 2 |

## Mnemonic histogram

movaps:2 subq:1 addq:1 ret:1

## Operand-form histogram (top 80)

- 1 × subq imm,reg
- 1 × movaps xmm,mem
- 1 × movaps mem,xmm
- 1 × addq imm,reg
- 1 × ret 
