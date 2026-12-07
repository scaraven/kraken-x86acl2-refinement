# signatures-faithful

source: `asm/signatures-faithful.s`

| metric | value |
|---|---|
| functions in file | 14 |
| core functions (reachable from xmss_verify, sphincs_verify, panic entries not entered) | 9 |
| instructions in core functions (all rows below count core functions only) | 4003 |
| Kraken parses+semantics, upstream 566929d1 | 3884/4003 (97.0%) |
| Kraken parses+semantics, fork 6930e39 | 4003/4003 (100.0%) |
| x86isa slice | 4003/4003 (100.0%) |
| Supported (upstream ∧ slice) | 3884/4003 (97.0%) |
| Supported (fork ∧ slice) | 4003/4003 (100.0%) |
| core functions fully Supported (upstream) | 3/9 (33.3%) |
| core functions fully Supported (fork) | 9/9 (100.0%) |
| ... and free of hard R blockers (fork) | 9/9 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.rodata': 2} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| xmss_verify | 8 | 1803 | 1803/1803 (100.0%) | 1772/1803 (98.3%) | 8/8 | GOT slot load (sym@GOTPCREL): 8; RIP-relative data reference into rodata: 2; indirect call/jmp (register/memory): 12; indirect call/jmp through GOT: 11; kraken .align pseudo-instruction (nopalign): 16; red zone (negative offset from %rsp): 115 |
| sphincs_verify | 6 | 3047 | 3047/3047 (100.0%) | 2953/3047 (96.9%) | 6/6 | GOT slot load (sym@GOTPCREL): 23; RIP-relative data reference into rodata: 4; indirect call/jmp (register/memory): 55; indirect call/jmp through GOT: 9; kraken .align pseudo-instruction (nopalign): 22; red zone (negative offset from %rsp): 115 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `sphincs_verify` | core | 2200 | 2200 | 2112 | 4096 | {'.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits': 2} | GOT slot load (sym@GOTPCREL): 21; RIP-relative data reference into rodata: 2; indirect call/jmp (register/memory): 54; indirect call/jmp through GOT: 6; kraken .align pseudo-instruction (nopalign): 16 |
| `WgnAaH_9keccak2568keccak_f` | core | 614 | 614 | 614 | 112 | {'.rodata..Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 1; red zone (negative offset from %rsp): 115 |
| `Pyp4CbMBld_9lean_xmss4wots9wots_leaf` | core | 563 | 563 | 547 | 3304 | {} | GOT slot load (sym@GOTPCREL): 5; indirect call/jmp (register/memory): 9; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 7 |
| `xmss_verify` | core | 212 | 212 | 207 | 3288 | {} | indirect call/jmp through GOT: 5; kraken .align pseudo-instruction (nopalign): 2 |
| `Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read` | core | 181 | 181 | 177 | 1880 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher6update` | core | 102 | 102 | 99 | 56 | {} | GOT slot load (sym@GOTPCREL): 2; indirect call/jmp (register/memory): 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher8finalize` | core | 82 | 82 | 79 | 344 | {} | indirect call/jmp through GOT: 3 |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `memset` | core | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core9panicking9panic_fmt` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core5slice5index16slice_index_fail` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking5panic` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core6option13unwrap_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `fGHjzWXRav_7___rustc17rust_begin_unwind` | panic | 2 | 0 | 0 | 0 | {} | ud2 trap (panic/abort path): 2 |

## Mnemonic histogram

movq:1756 xorq:482 movl:228 leaq:220 callq:164 addq:138 cmpq:95 movzbl:89 movb:83 andq:66 xorl:64 rolq:58 notq:50 pushq:48 popq:40 jne:37 je:36 shrq:36 subq:32 jmp:28 xorb:17 testq:16 jae:15 jb:12 bswapl:12 andb:12 incq:11 shlq:11 shll:10 cmovbq:10 cmoveq:10 retq:9 orl:8 movabsq:8 testb:6 imulq:6 btl:6 setb:6 orb:6 andl:6 movw:6 addb:5 addl:5 leal:5 shlb:4 notb:4 bswapq:4 shrdq:4 shrl:4 shrb:3 testl:3 ud2:2 setne:2 ja:2 orq:2 sete:2 cmpb:2 jbe:2 btq:1 cmovaeq:1 subb:1 cmovel:1 notl:1 cmovneq:1 cmpl:1 incb:1 movzwl:1

## Operand-form histogram (top 80)

- 827 × movq mem,reg
- 515 × movq reg,mem
- 352 × movq reg,reg
- 308 × xorq reg,mem
- 215 × leaq mem,reg
- 147 × xorq reg,reg
- 137 × movl imm,reg
- 94 × addq reg,reg
- 81 × callq label
- 80 × movzbl mem,reg
- 76 × movb reg,mem
- 69 × cmpq imm,reg
- 66 × callq ind-reg
- 64 × xorl reg,reg
- 64 × andq reg,reg
- 50 × notq reg
- 48 × pushq reg
- 46 × rolq imm,reg
- 42 × addq imm,reg
- 40 × popq reg
- 37 × jne label
- 36 × je label
- 35 × movl reg,mem
- 32 × movq imm,mem
- 29 × movq mem-got,reg
- 28 × jmp label
- 27 × xorq mem,reg
- 26 × movl reg,reg
- 24 × cmpq reg,reg
- 23 × shrq imm,reg
- 20 × subq reg,reg
- 17 × callq ind-mem-got
- 17 × movl mem,reg
- 16 × testq reg,reg
- 15 × jae label
- 13 × movl imm,mem
- 12 × jb label
- 12 × subq imm,reg
- 12 × bswapl reg
- 12 × andb imm,reg
- 12 × rolq reg
- 11 × incq reg
- 11 × shrq reg,reg
- 10 × cmovbq reg,reg
- 10 × xorb imm,mem
- 10 × cmoveq reg,reg
- 9 × retq 
- 9 × movzbl reg,reg
- 9 × shll imm,reg
- 8 × movabsq imm,reg
- 7 × orl reg,reg
- 7 × xorb imm,reg
- 7 × shlq imm,reg
- 6 × testb imm,reg
- 6 × btl reg,reg
- 6 × setb reg
- 6 × orb reg,reg
- 6 × movb imm,mem
- 5 × imulq reg,reg
- 5 × andl imm,reg
- 5 × addl reg,reg
- 5 × leal mem,reg
- 5 × movw reg,mem
- 4 × addb reg,reg
- 4 × shlb imm,reg
- 4 × notb reg
- 4 × bswapq reg
- 4 × leaq mem-rip,reg
- 4 × shlq reg,reg
- 4 × shrdq reg,reg,reg
- 4 × shrl imm,reg
- 3 × shrb reg,reg
- 3 × testl reg,reg
- 2 × ud2 
- 2 × addq mem,reg
- 2 × setne reg
- 2 × ja label
- 2 × orq reg,reg
- 2 × sete reg
- 2 × cmpb imm,mem
