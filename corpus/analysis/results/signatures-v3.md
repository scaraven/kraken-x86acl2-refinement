# signatures-v3

source: `asm/signatures-v3.s`

| metric | value |
|---|---|
| functions in file | 14 |
| core functions (reachable from xmss_verify, sphincs_verify, panic entries not entered) | 8 |
| instructions in core functions (all rows below count core functions only) | 3565 |
| Kraken parses+semantics, upstream 566929d1 | 2748/3565 (77.1%) |
| Kraken parses+semantics, fork 6930e39 | 2807/3565 (78.7%) |
| x86isa slice | 3094/3565 (86.8%) |
| Supported (upstream ∧ slice) | 2640/3565 (74.1%) |
| Supported (fork ∧ slice) | 2699/3565 (75.7%) |
| core functions fully Supported (upstream) | 1/8 (12.5%) |
| core functions fully Supported (fork) | 1/8 (12.5%) |
| ... and free of hard R blockers (fork) | 1/8 (12.5%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.rodata.cst32': 7, '.rodata.cst8': 3, '.rodata.cst16': 24, '.rodata.cst4': 11, '.rodata': 2} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| xmss_verify | 7 | 1626 | 1312/1626 (80.7%) | 1299/1626 (79.9%) | 1/7 | GOT slot load (sym@GOTPCREL): 2; RIP-relative data reference into rodata: 6; alignment-checked SSE/AVX memory access: 27; indirect call/jmp (register/memory): 5; indirect call/jmp through GOT: 6; kraken .align pseudo-instruction (nopalign): 13; red zone (negative offset from %rsp): 100 |
| sphincs_verify | 5 | 2581 | 1912/2581 (74.1%) | 1863/2581 (72.2%) | 1/5 | GOT slot load (sym@GOTPCREL): 5; RIP-relative data reference into rodata: 34; alignment-checked SSE/AVX memory access: 73; indirect call/jmp (register/memory): 27; indirect call/jmp through GOT: 16; kraken .align pseudo-instruction (nopalign): 19; red zone (negative offset from %rsp): 100 |

## Instructions outside Supported in core functions (count, form, reason)

- 68 × `vmovq [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 60 × `vmovaps [xmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 58 × `rorxq [imm,reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 50 × `andnq [reg,reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 49 × `vpshufb [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 48 × `vpxor [mem,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 44 × `vpunpcklqdq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 31 × `vpsrlq [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 30 × `vpblendw [imm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 28 × `vmovd [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 26 × `vpand [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 24 × `vxorps [mem,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 19 × `vpblendd [imm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 18 × `vmovdqa [xmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 16 × `vpbroadcastd [mem-rip,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 16 × `vmovdqa [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 14 × `vpinsrb [imm,mem,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 14 × `vpaddb [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 14 × `vpaddq [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 12 × `movbel [reg,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub`
- 12 × `vpsrlw [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 12 × `vpblendvb [xmm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 12 × `vpxor [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 11 × `vxorps [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 11 × `vpinsrb [imm,reg,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 11 × `vpunpcklbw [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 10 × `vextracti128 [imm,ymm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vpmovzxbq [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vpmovzxwq [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 7 × `vpshufd [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 6 × `vpmovzxbw [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 6 × `vpunpcklqdq [mem,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 6 × `vmovaps [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 5 × `vmovq [xmm,reg] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 5 × `vpor [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 5 × `shrxq [reg,reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `vpsllw [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vinserti128 [imm,xmm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpextrb [imm,xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `popcntq [reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `vpaddq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `vpextrq [imm,xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 3 × `vpshufb [mem-rip,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 3 × `vpandn [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `vpsrlw [imm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 3 × `vpackuswb [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 3 × `vpor [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `vpand [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 3 × `shlxq [reg,reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 2 × `vpbroadcastq [mem-rip,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 2 × `vpmuludq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 2 × `vpaddq [mem-rip,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 2 × `vmovd [mem,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 2 × `vpmullw [mem-rip,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 2 × `movbeq [mem,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub`
- 2 × `vmovd [mem-rip,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 2 × `vpsrldq [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpbroadcastq [mem-rip,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpsllq [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 1 × `vpbroadcastq [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- ... 28 more forms

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `sphincs_verify` | core | 1939 | 1387 | 1341 | 4096 | {'.rodata.cst8,"aM",@progbits,8': 2, '.rodata.cst4,"aM",@progbits,4': 15, '.rodata.cst32,"aM",@progbits,32': 5, '.rodata.cst16,"aM",@progbits,16': 8, '.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits': 2} | GOT slot load (sym@GOTPCREL): 4; RIP-relative data reference into rodata: 32; alignment-checked SSE/AVX memory access: 73; indirect call/jmp (register/memory): 26; indirect call/jmp through GOT: 15; kraken .align pseudo-instruction (nopalign): 15 |
| `Pyp4CbMBld_9lean_xmss4wots9wots_leaf` | core | 617 | 447 | 441 | 3288 | {'.rodata.cst4,"aM",@progbits,4': 2, '.rodata.cst16,"aM",@progbits,16': 1, '.rodata.cst8,"aM",@progbits,8': 1} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into rodata: 4; alignment-checked SSE/AVX memory access: 6; indirect call/jmp (register/memory): 4; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 6 |
| `WgnAaH_9keccak2568keccak_f` | core | 483 | 375 | 375 | 104 | {'.rodata..Lanon.209791f2b50441c1ef053a8e1f45ad98.9,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 1; red zone (negative offset from %rsp): 100 |
| `xmss_verify` | core | 211 | 200 | 198 | 3304 | {} | alignment-checked SSE/AVX memory access: 5; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 2 |
| `Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read` | core | 156 | 140 | 138 | 1880 | {} | alignment-checked SSE/AVX memory access: 16; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher6update` | core | 67 | 63 | 61 | 0 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 1; kraken .align pseudo-instruction (nopalign): 1 |
| `WgnAaH_9keccak256NtB2_6Hasher8finalize` | core | 67 | 62 | 61 | 344 | {} | indirect call/jmp through GOT: 1 |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `memset` | n | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core9panicking9panic_fmt` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core5slice5index16slice_index_fail` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking5panic` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core6option13unwrap_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `fGHjzWXRav_7___rustc17rust_begin_unwind` | panic | 2 | 0 | 0 | 0 | {} | ud2 trap (panic/abort path): 2 |

## Mnemonic histogram

movq:676 vmovups:382 vmovdqu:219 xorq:192 movl:178 leaq:175 callq:133 cmpq:93 vmovq:75 addq:68 vmovaps:66 vpxor:62 shrdq:62 rorxq:58 vpshufb:52 vzeroupper:51 vpunpcklqdq:51 andnq:50 pushq:47 shrq:43 xorl:42 popq:38 je:36 jne:35 vxorps:35 vmovdqa:35 vmovd:33 vpsrlq:31 vpand:30 vpblendw:30 subq:29 jmp:28 vpinsrb:25 vpaddq:20 vpblendd:20 movb:17 vpbroadcastd:17 testq:16 vpsrlw:15 jae:15 vpaddb:14 jb:12 movbel:12 vpblendvb:12 incq:11 vpunpcklbw:11 movzbl:10 vextracti128:10 cmovbq:10 xorb:10 retq:9 vpmovzxbq:9 shll:9 vpmovzxwq:9 vpor:8 orl:7 vpmovzxbw:7 shlq:7 vpshufd:7 shrxq:6 cmoveq:6 andq:6 movabsq:5 vpmullw:5 movw:5 vpbroadcastq:4 leal:4 vpsllw:4 addl:4 addb:4 vinserti128:4 vpextrb:4 shrl:4 popcntq:4 vpextrq:3 vpandn:3 vpackuswb:3 movbeq:3 shlxq:3 testl:3 ud2:2 testb:2 imulq:2 vpmuludq:2 vpsllq:2 orb:2 andl:2 bswapq:2 setne:2 shlb:2 vpalignr:2 vpsrldq:2 bswapl:2 ja:2 sete:2 cmpb:2 jbe:2 movzwl:1 vpbroadcastb:1 btq:1 cmovaeq:1 subb:1 shlxl:1 cmovel:1 bzhil:1 vpmovzxdq:1 vpsadbw:1 vperm2i128:1 cmovneq:1 vptest:1 orq:1 cmpl:1 vpermq:1 andb:1 incb:1

## Operand-form histogram (top 80)

- 305 × movq reg,reg
- 176 × movq mem,reg
- 172 × vmovups ymm,mem
- 170 × leaq mem,reg
- 152 × movq reg,mem
- 152 × vmovdqu ymm,mem
- 147 × xorq reg,reg
- 110 × movl imm,reg
- 90 × vmovups mem,xmm
- 83 × vmovups mem,ymm
- 81 × callq label
- 68 × vmovq reg,xmm
- 67 × cmpq imm,reg
- 62 × shrdq imm,reg,reg
- 60 × vmovaps xmm,mem
- 58 × rorxq imm,reg,reg
- 55 × vmovdqu mem,ymm
- 51 × vzeroupper 
- 50 × andnq reg,reg,reg
- 49 × vpshufb xmm,xmm,xmm
- 48 × vpxor mem,ymm,ymm
- 47 × pushq reg
- 44 × vpunpcklqdq xmm,xmm,xmm
- 43 × shrq imm,reg
- 42 × xorl reg,reg
- 38 × popq reg
- 37 × movq imm,mem
- 37 × vmovups xmm,mem
- 36 × je label
- 35 × jne label
- 35 × addq imm,reg
- 31 × callq ind-reg
- 31 × vpsrlq imm,xmm,xmm
- 30 × addq reg,reg
- 30 × vpblendw imm,xmm,xmm,xmm
- 28 × jmp label
- 28 × vmovd reg,xmm
- 27 × xorq mem,reg
- 26 × vpand xmm,xmm,xmm
- 24 × cmpq reg,reg
- 24 × vxorps mem,ymm,ymm
- 23 × movl reg,mem
- 21 × callq ind-mem-got
- 19 × vpblendd imm,xmm,xmm,xmm
- 18 × xorq reg,mem
- 18 × subq reg,reg
- 18 × vmovdqa xmm,mem
- 17 × movl mem,reg
- 16 × testq reg,reg
- 16 × vpbroadcastd mem-rip,xmm
- 16 × vmovdqa mem,xmm
- 15 × movl reg,reg
- 15 × jae label
- 14 × vpinsrb imm,mem,xmm,xmm
- 14 × vpaddb xmm,xmm,xmm
- 14 × vpaddq ymm,ymm,ymm
- 13 × movl imm,mem
- 12 × jb label
- 12 × movbel reg,mem
- 12 × vpsrlw imm,xmm,xmm
- 12 × vpblendvb xmm,xmm,xmm,xmm
- 12 × vpxor xmm,xmm,xmm
- 11 × incq reg
- 11 × subq imm,reg
- 11 × vxorps xmm,xmm,xmm
- 11 × vpinsrb imm,reg,xmm,xmm
- 11 × vpunpcklbw xmm,xmm,xmm
- 10 × movb reg,mem
- 10 × vextracti128 imm,ymm,xmm
- 10 × cmovbq reg,reg
- 10 × xorb imm,mem
- 9 × retq 
- 9 × vpmovzxbq xmm,ymm
- 9 × shll imm,reg
- 9 × vpmovzxwq xmm,ymm
- 8 × vmovdqu xmm,mem
- 7 × movzbl mem,reg
- 7 × shlq imm,reg
- 7 × vpshufd imm,xmm,xmm
- 6 × orl reg,reg
