# da-faithful

source: `asm/da-faithful.s`

| metric | value |
|---|---|
| functions in file | 14 |
| core functions (reachable from da_verify_cell, panic entries not entered) | 5 |
| instructions in core functions (all rows below count core functions only) | 1568 |
| Kraken parses+semantics, upstream 566929d1 | 1565/1568 (99.8%) |
| Kraken parses+semantics, fork 6930e39 | 1568/1568 (100.0%) |
| x86isa slice | 1568/1568 (100.0%) |
| Supported (upstream ∧ slice) | 1565/1568 (99.8%) |
| Supported (fork ∧ slice) | 1568/1568 (100.0%) |
| core functions fully Supported (upstream) | 4/5 (80.0%) |
| core functions fully Supported (fork) | 5/5 (100.0%) |
| ... and free of hard R blockers (fork) | 5/5 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.bss._RNvNtCslh6cf4hIgpZ_2da4bump5ARENA': 1, '.rodata': 1} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| da_verify_cell | 5 | 1568 | 1568/1568 (100.0%) | 1565/1568 (99.8%) | 5/5 | RIP-relative data reference into bss: 1; RIP-relative data reference into rodata: 2; indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 7; red zone (negative offset from %rsp): 115 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `da_verify_cell` | core | 724 | 724 | 724 | 128 | {'.bss._RNvNtCslh6cf4hIgpZ_2da4bump5ARENA,"aw",@nobits': 1} | RIP-relative data reference into bss: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak2568keccak_f` | core | 614 | 614 | 614 | 112 | {'.rodata..Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 1; red zone (negative offset from %rsp): 115 |
| `WgnAaH_9keccak25615hash_from_state` | core | 181 | 181 | 178 | 440 | {} | indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 1 |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `memset` | core | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `memmove` | n | 21 | 21 | 21 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `bcmp` | n | 14 | 14 | 14 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `fGHjzWXRav_7___rustc25___rdl_alloc_error_handler` | panic | 3 | 3 | 3 | 0 | {} |  |
| `I5f8_5alloc7raw_vec12handle_error` | panic | 3 | 3 | 3 | 0 | {} |  |
| `I5f8_5alloc5alloc18handle_alloc_error` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking18panic_nounwind_fmt` | panic | 3 | 3 | 3 | 0 | {} |  |
| `fGHjzWXRav_7___rustc17rust_begin_unwind` | panic | 2 | 0 | 0 | 0 | {} | ud2 trap (panic/abort path): 2 |
| `fGHjzWXRav_7___rustc26___rust_alloc_error_handler` | panic | 2 | 2 | 2 | 0 | {} |  |
| `memcmp` | n | 1 | 1 | 0 | 0 | {} | indirect call/jmp through GOT: 1 |

## Mnemonic histogram

movq:862 xorq:206 rolq:58 jne:53 notq:50 andq:50 leaq:46 movzbl:38 cmpb:33 callq:25 movl:25 pushq:22 popq:17 jmp:17 cmpq:15 xorl:14 testb:13 addq:11 je:10 retq:8 testq:7 movb:5 incq:4 subq:4 jb:3 orl:3 ud2:2 subl:2 setae:2 orb:2 imulq:2 xorb:2 seta:1 jae:1 jbe:1 decq:1 movabsq:1 shrq:1 shll:1 leal:1 jmpq:1

## Operand-form histogram (top 80)

- 395 × movq mem,reg
- 364 × movq reg,mem
- 147 × xorq reg,reg
- 88 × movq reg,reg
- 53 × jne label
- 50 × notq reg
- 50 × andq reg,reg
- 46 × rolq imm,reg
- 43 × leaq mem,reg
- 37 × movzbl mem,reg
- 37 × xorq mem,reg
- 32 × cmpb mem,reg
- 22 × pushq reg
- 22 × callq label
- 22 × xorq reg,mem
- 19 × movl imm,reg
- 17 × popq reg
- 17 × jmp label
- 15 × movq imm,mem
- 14 × xorl reg,reg
- 13 × testb imm,reg
- 12 × rolq reg
- 10 × je label
- 10 × addq imm,reg
- 9 × cmpq reg,reg
- 8 × retq 
- 7 × testq reg,reg
- 6 × cmpq imm,reg
- 6 × movl reg,reg
- 5 × movb reg,mem
- 4 × incq reg
- 3 × subq imm,reg
- 3 × leaq mem-rip,reg
- 3 × jb label
- 3 × orl reg,reg
- 3 × callq ind-mem-got
- 2 × ud2 
- 2 × subl reg,reg
- 2 × setae reg
- 2 × orb reg,reg
- 2 × imulq reg,reg
- 2 × xorb imm,mem
- 1 × cmpb reg,reg
- 1 × seta reg
- 1 × addq reg,reg
- 1 × jae label
- 1 × jbe label
- 1 × decq reg
- 1 × movzbl reg,reg
- 1 × movabsq imm,reg
- 1 × shrq imm,reg
- 1 × shll imm,reg
- 1 × leal mem,reg
- 1 × subq reg,reg
- 1 × jmpq ind-mem-got
