# signatures-sse

source: `asm/signatures-sse.s`

| metric | value |
|---|---|
| functions in file | 14 |
| core functions (reachable from xmss_verify, sphincs_verify, panic entries not entered) | 9 |
| instructions in core functions (all rows below count core functions only) | 3908 |
| Kraken parses+semantics, upstream 566929d1 | 3222/3908 (82.4%) |
| Kraken parses+semantics, fork 6930e39 | 3321/3908 (85.0%) |
| x86isa slice | 3696/3908 (94.6%) |
| Supported (upstream ∧ slice) | 3222/3908 (82.4%) |
| Supported (fork ∧ slice) | 3321/3908 (85.0%) |
| core functions fully Supported (upstream) | 3/9 (33.3%) |
| core functions fully Supported (fork) | 5/9 (55.6%) |
| ... and free of hard R blockers (fork) | 5/9 (55.6%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.rodata.cst16': 9, '.rodata': 2} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| xmss_verify | 8 | 1901 | 1696/1901 (89.2%) | 1674/1901 (88.1%) | 5/8 | GOT slot load (sym@GOTPCREL): 3; RIP-relative data reference into rodata: 6; alignment-checked SSE/AVX memory access: 114; indirect call/jmp (register/memory): 8; indirect call/jmp through GOT: 11; kraken .align pseudo-instruction (nopalign): 15; red zone (negative offset from %rsp): 115 |
| sphincs_verify | 6 | 2827 | 2428/2827 (85.9%) | 2347/2827 (83.0%) | 3/6 | GOT slot load (sym@GOTPCREL): 14; RIP-relative data reference into rodata: 15; alignment-checked SSE/AVX memory access: 270; indirect call/jmp (register/memory): 44; indirect call/jmp through GOT: 16; kraken .align pseudo-instruction (nopalign): 21; red zone (negative offset from %rsp): 115 |

## Instructions outside Supported in core functions (count, form, reason)

- 89 × `xorps [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 58 × `punpcklbw [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 47 × `pxor [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 37 × `movq [reg,xmm] K-fork:parse error: <input>:1:12: expected x64_reg_name; K-up`
- 35 × `psrlq [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 33 × `por [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 31 × `pand [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 31 × `movd [reg,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 29 × `paddq [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 26 × `pandn [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 25 × `punpckldq [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 19 × `punpckhdq [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 11 × `movq [reg,xmm] K-fork:parse error: <input>:1:11: expected x64_reg_name; K-up`
- 11 × `pslld [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 11 × `psllq [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 11 × `pslldq [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 9 × `xorps [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 8 × `psrld [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 8 × `punpckhwd [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 7 × `punpcklwd [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 6 × `pxor [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 6 × `punpcklbw [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 5 × `movapd [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `movsd [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `movapd [xmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `andpd [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `punpckhbw [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 3 × `pand [mem-rip,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `psrldq [imm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 3 × `punpcklqdq [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 1 × `movapd [mem-rip,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 1 × `movapd [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 1 × `movss [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 1 × `psadbw [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 1 × `movd [xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 1 × `movq [xmm,reg] K-fork:parse error: <input>:1:6: expected x64_reg_name; K-up`
- 1 × `pcmpeqb [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:not defined/dispatched: ['x86_pcmpeqb_pcmpeqw_pcmpeqd_sse']`
- 1 × `pmovmskb [xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:SSE integer op stubbed in the slice (auxiliary.sail)`
- 1 × `movq [xmm,mem] K-fork:parse error: <input>:1:6: expected x64_reg_name; K-up`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `sphincs_verify` | core | 2007 | 1625 | 1548 | 4096 | {'.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits': 2, '.rodata.cst16,"aM",@progbits,16': 11} | GOT slot load (sym@GOTPCREL): 13; RIP-relative data reference into rodata: 13; alignment-checked SSE/AVX memory access: 244; indirect call/jmp (register/memory): 43; indirect call/jmp through GOT: 14; kraken .align pseudo-instruction (nopalign): 15 |
| `Pyp4CbMBld_9lean_xmss4wots9wots_leaf` | core | 736 | 548 | 538 | 3272 | {'.rodata.cst16,"aM",@progbits,16': 4} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into rodata: 4; alignment-checked SSE/AVX memory access: 63; indirect call/jmp (register/memory): 5; indirect call/jmp through GOT: 4; kraken .align pseudo-instruction (nopalign): 6 |
| `WgnAaH_9keccak2568keccak_f` | core | 614 | 614 | 614 | 112 | {'.rodata..Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 1; red zone (negative offset from %rsp): 115 |
| `xmss_verify` | core | 202 | 202 | 198 | 3288 | {} | alignment-checked SSE/AVX memory access: 9; indirect call/jmp through GOT: 4; kraken .align pseudo-instruction (nopalign): 2 |
| `Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read` | core | 143 | 143 | 139 | 1880 | {} | GOT slot load (sym@GOTPCREL): 1; alignment-checked SSE/AVX memory access: 16; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher6update` | core | 86 | 78 | 76 | 0 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher8finalize` | core | 71 | 62 | 60 | 344 | {} | alignment-checked SSE/AVX memory access: 26; indirect call/jmp through GOT: 2 |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `memset` | core | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core9panicking9panic_fmt` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core5slice5index16slice_index_fail` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking5panic` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core6option13unwrap_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `fGHjzWXRav_7___rustc17rust_begin_unwind` | panic | 2 | 0 | 0 | 0 | {} | ud2 trap (panic/abort path): 2 |

## Mnemonic histogram

movq:869 movl:224 movdqa:221 movaps:215 movups:208 leaq:192 xorq:192 callq:158 xorps:98 cmpq:93 addq:77 andq:66 punpcklbw:64 shrq:63 xorl:58 rolq:58 movdqu:55 pxor:53 notq:50 pushq:47 shrdq:44 popq:38 je:36 jne:35 psrlq:35 pshufd:35 pand:34 por:33 movd:32 subq:31 paddq:29 jmp:28 movzbl:26 pandn:26 punpckldq:25 punpckhdq:19 movb:17 testq:16 xorb:15 jae:15 incq:12 jb:12 bswapl:12 shlq:11 pslld:11 psllq:11 pslldq:11 movapd:11 shll:10 cmovbq:10 retq:9 andb:9 orl:8 movabsq:8 psrld:8 punpckhwd:8 addb:7 punpcklwd:7 imulq:6 btl:6 setb:6 orb:6 andl:6 cmoveq:6 addl:5 movw:5 shlb:4 notb:4 bswapq:4 movsd:4 andpd:4 punpckhbw:4 shrl:4 shrb:3 leal:3 psrldq:3 testl:3 punpcklqdq:3 ud2:2 testb:2 setne:2 ja:2 cmpl:2 sete:2 cmpb:2 jbe:2 btq:1 cmovaeq:1 subb:1 cmovel:1 notl:1 movss:1 psadbw:1 cmovneq:1 pcmpeqb:1 pmovmskb:1 orq:1 incb:1

## Operand-form histogram (top 80)

- 412 × movq reg,reg
- 191 × movq mem,reg
- 187 × leaq mem,reg
- 170 × movaps xmm,mem
- 164 × movups mem,xmm
- 162 × movq reg,mem
- 147 × xorq reg,reg
- 133 × movl imm,reg
- 103 × movdqa xmm,mem
- 89 × xorps mem,xmm
- 83 × movdqa xmm,xmm
- 82 × callq label
- 67 × cmpq imm,reg
- 64 × andq reg,reg
- 58 × xorl reg,reg
- 58 × punpcklbw xmm,xmm
- 54 × shrq imm,reg
- 51 × callq ind-reg
- 50 × notq reg
- 48 × movq reg,xmm
- 47 × pushq reg
- 47 × pxor mem,xmm
- 46 × rolq imm,reg
- 45 × movdqu mem,xmm
- 44 × movups xmm,mem
- 44 × movaps mem,xmm
- 44 × shrdq imm,reg,reg
- 38 × popq reg
- 37 × addq imm,reg
- 37 × movq imm,mem
- 37 × addq reg,reg
- 36 × je label
- 35 × jne label
- 35 × psrlq imm,xmm
- 35 × pshufd imm,xmm,xmm
- 34 × movl reg,mem
- 33 × por xmm,xmm
- 31 × pand xmm,xmm
- 31 × movd reg,xmm
- 29 × paddq xmm,xmm
- 28 × movl reg,reg
- 28 × jmp label
- 26 × pandn xmm,xmm
- 25 × callq ind-mem-got
- 25 × punpckldq xmm,xmm
- 25 × xorq mem,reg
- 24 × cmpq reg,reg
- 24 × movdqa mem,xmm
- 20 × xorq reg,mem
- 20 × subq reg,reg
- 19 × punpckhdq xmm,xmm
- 16 × testq reg,reg
- 16 × movzbl mem,reg
- 16 × movq mem-got,reg
- 16 × movl mem,reg
- 15 × jae label
- 13 × movl imm,mem
- 12 × incq reg
- 12 × jb label
- 12 × bswapl reg
- 12 × rolq reg
- 11 × subq imm,reg
- 11 × movdqa mem-rip,xmm
- 11 × pslld imm,xmm
- 11 × psllq imm,xmm
- 11 × pslldq imm,xmm
- 10 × movb reg,mem
- 10 × movzbl reg,reg
- 10 × cmovbq reg,reg
- 10 × movdqu xmm,mem
- 10 × xorb imm,mem
- 9 × retq 
- 9 × andb imm,reg
- 9 × shll imm,reg
- 9 × xorps xmm,xmm
- 8 × movabsq imm,reg
- 8 × psrld imm,xmm
- 8 × punpckhwd xmm,xmm
- 7 × orl reg,reg
- 7 × shrq reg,reg
