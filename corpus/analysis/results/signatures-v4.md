# signatures-v4

source: `asm/signatures-v4.s`

| metric | value |
|---|---|
| functions in file | 14 |
| core functions (reachable from xmss_verify, sphincs_verify, panic entries not entered) | 8 |
| instructions in core functions (all rows below count core functions only) | 3977 |
| Kraken parses+semantics, upstream 566929d1 | 2390/3977 (60.1%) |
| Kraken parses+semantics, fork 6930e39 | 2449/3977 (61.6%) |
| x86isa slice | 2548/3977 (64.1%) |
| Supported (upstream ∧ slice) | 2244/3977 (56.4%) |
| Supported (fork ∧ slice) | 2303/3977 (57.9%) |
| core functions fully Supported (upstream) | 1/8 (12.5%) |
| core functions fully Supported (fork) | 1/8 (12.5%) |
| ... and free of hard R blockers (fork) | 1/8 (12.5%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.rodata.cst32': 11, '.rodata.cst8': 22, '.rodata.cst16': 35, '.rodata.cst4': 20, '.rodata': 129} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| xmss_verify | 7 | 2047 | 945/2047 (46.2%) | 932/2047 (45.5%) | 1/7 | GOT slot load (sym@GOTPCREL): 2; RIP-relative data reference into rodata: 28; RIP-relative data reference into rodata,"a",@progbits: 128; alignment-checked SSE/AVX memory access: 33; indirect call/jmp (register/memory): 5; indirect call/jmp through GOT: 6; kraken .align pseudo-instruction (nopalign): 12 |
| sphincs_verify | 5 | 2985 | 1511/2985 (50.6%) | 1462/2985 (49.0%) | 1/5 | GOT slot load (sym@GOTPCREL): 5; RIP-relative data reference into rodata: 56; RIP-relative data reference into rodata,"a",@progbits: 124; alignment-checked SSE/AVX memory access: 76; indirect call/jmp (register/memory): 27; indirect call/jmp through GOT: 16; kraken .align pseudo-instruction (nopalign): 18 |

## Instructions outside Supported in core functions (count, form, reason)

- 301 × `vpternlogq [imm,zmm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 292 × `vpermq [zmm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 120 × `vprolvq [mem-rip,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 66 × `vmovq [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 60 × `vmovdqa64 [zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 58 × `vmovaps [xmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 48 × `vpxor [mem,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 44 × `vpxorq [zmm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 41 × `vpunpcklqdq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 40 × `vprolq [imm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 33 × `vmovd [reg,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 33 × `vpshufb [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 30 × `vpsrlq [imm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 27 × `vpinsrb [imm,mem,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 24 × `vxorps [mem,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 22 × `vpblendw [imm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 21 × `vpmovzxbw [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 19 × `vmovq [xmm,reg] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 18 × `vpextrq [imm,xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 17 × `vmovdqa [xmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 14 × `vmovdqa [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 13 × `vpblendd [imm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 12 × `movbel [reg,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub`
- 12 × `vpbroadcastd [mem-rip,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 12 × `vmovd [mem-rip,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 12 × `vmovq [mem-rip,xmm] X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 11 × `vxorps [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 11 × `vpxor [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 10 × `vpbroadcastq [mem-rip,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 10 × `vpaddq [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 10 × `vpsrlvw [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 10 × `vpmovwb [ymm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vpsrlq [imm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vextracti32x4 [imm,ymm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vpternlogq [imm,xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 9 × `vpaddb [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 8 × `vpmovqb [ymm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 8 × `vpermt2q [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 7 × `vpmovqb [xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 7 × `vpaddq [zmm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:EVEX/zmm form`
- 6 × `vpand [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 6 × `vextracti128 [imm,ymm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 6 × `vpmovzxwq [xmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 6 × `vmovaps [mem,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 5 × `shrxq [reg,reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 5 × `vinserti128 [imm,xmm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 5 × `vmovdqu64 [mem,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 5 × `vmovdqu64 [zmm,mem] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vmovdqa [mem-rip,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `vpandq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpmovzxbq [xmm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpaddq [xmm,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `vpunpcklqdq [mem,xmm,xmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vinserti32x4 [imm,xmm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpshufb [ymm,ymm,ymm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpextrb [imm,xmm,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vmovdqa64 [mem-rip,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `popcntq [reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 4 × `vinserti64x4 [imm,ymm,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- 4 × `vpshufb [mem-rip,zmm,zmm] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:AVX/AVX2/AVX-512 op outside the VEX subset the slice translates`
- ... 43 more forms

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `sphincs_verify` | core | 1930 | 1358 | 1312 | 4096 | {'.rodata.cst32,"aM",@progbits,32': 4, '.rodata.cst8,"aM",@progbits,8': 11, '.rodata.cst4,"aM",@progbits,4': 13, '.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits': 2, '.rodata.cst16,"aM",@progbits,16': 4} | GOT slot load (sym@GOTPCREL): 4; RIP-relative data reference into rodata: 34; alignment-checked SSE/AVX memory access: 72; indirect call/jmp (register/memory): 26; indirect call/jmp through GOT: 15; kraken .align pseudo-instruction (nopalign): 15 |
| `WgnAaH_9keccak25613single_avx5127permute` | core | 896 | 3 | 3 | 0 | {'.rodata,"a",@progbits': 124, '.rodata.cst4,"aM",@progbits,4': 10, '.rodata.cst8,"aM",@progbits,8': 12} | RIP-relative data reference into rodata: 22; RIP-relative data reference into rodata,"a",@progbits: 124; alignment-checked SSE/AVX memory access: 4 |
| `Pyp4CbMBld_9lean_xmss4wots9wots_leaf` | core | 625 | 452 | 446 | 3288 | {'.rodata.cst8,"aM",@progbits,8': 1, '.rodata.cst32,"aM",@progbits,32': 2, '.rodata,"a",@progbits': 4, '.rodata.cst4,"aM",@progbits,4': 2, '.rodata.cst16,"aM",@progbits,16': 1} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into rodata: 6; RIP-relative data reference into rodata,"a",@progbits: 4; alignment-checked SSE/AVX memory access: 8; indirect call/jmp (register/memory): 4; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 6 |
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

movq:497 vmovups:389 vpternlogq:311 vpermq:292 vmovdqu:209 movl:172 leaq:169 callq:133 vprolvq:120 vmovq:98 cmpq:90 addq:65 vmovaps:64 vmovdqa64:64 shrdq:62 vpxor:60 vzeroupper:53 vmovd:48 vpunpcklqdq:48 vpxorq:46 vpshufb:43 xorl:42 pushq:41 vprolq:40 vpsrlq:39 je:38 vmovdqa:38 vxorps:35 jne:34 popq:32 jmp:30 subq:28 shrq:28 vpinsrb:27 vpblendw:24 vpaddq:21 vpmovzxbw:21 xorq:20 movzbl:18 movb:18 vpextrq:18 testq:16 vpbroadcastd:15 vpmovqb:15 jae:15 vpblendd:15 vpbroadcastq:14 jb:12 movbel:12 incq:11 vpsrlvw:10 vpmovwb:10 cmovbq:10 xorb:10 vmovdqu64:10 retq:9 vextracti32x4:9 vpaddb:9 vpand:9 shll:9 vpermt2q:8 orl:7 shlq:7 shrxq:6 vextracti128:6 vpmovzxwq:6 andq:6 movabsq:5 vpmovzxbq:5 vinserti128:5 vinserti32x4:5 cmoveq:5 movw:5 vpandq:4 addl:4 vpextrb:4 shrl:4 popcntq:4 vinserti64x4:4 vpandnq:3 vpshufd:3 movbeq:3 addb:3 shlxq:3 testl:3 ud2:2 testb:2 imulq:2 andl:2 bswapq:2 vpcmpnltuq:2 vpunpcklbw:2 bswapl:2 ja:2 sete:2 cmpb:2 leal:2 jbe:2 vpmullq:1 vpsllq:1 vpandn:1 vpor:1 btq:1 cmovaeq:1 subb:1 shlxl:1 bzhil:1 vpmovzxdq:1 vpsadbw:1 vpermt2w:1 vpalignr:1 vpsrldq:1 vextracti64x4:1 decq:1 cmovneq:1 vptest:1 orq:1 kmovd:1 cmpl:1 vporq:1 vpermi2q:1 andb:1 shlb:1 incb:1

## Operand-form histogram (top 80)

- 301 × vpternlogq imm,zmm,zmm,zmm
- 296 × movq reg,reg
- 292 × vpermq zmm,zmm,zmm
- 178 × vmovups ymm,mem
- 167 × leaq mem,reg
- 144 × vmovdqu ymm,mem
- 120 × vprolvq mem-rip,zmm,zmm
- 106 × movl imm,reg
- 90 × movq mem,reg
- 89 × vmovups mem,xmm
- 85 × vmovups mem,ymm
- 81 × callq label
- 68 × movq reg,mem
- 66 × vmovq reg,xmm
- 64 × cmpq imm,reg
- 62 × shrdq imm,reg,reg
- 60 × vmovdqa64 zmm,zmm
- 58 × vmovaps xmm,mem
- 53 × vzeroupper 
- 52 × vmovdqu mem,ymm
- 48 × vpxor mem,ymm,ymm
- 44 × vpxorq zmm,zmm,zmm
- 42 × xorl reg,reg
- 41 × pushq reg
- 41 × vpunpcklqdq xmm,xmm,xmm
- 40 × vprolq imm,zmm,zmm
- 38 × je label
- 37 × movq imm,mem
- 37 × vmovups xmm,mem
- 34 × jne label
- 33 × vmovd reg,xmm
- 33 × vpshufb xmm,xmm,xmm
- 32 × addq imm,reg
- 32 × popq reg
- 31 × callq ind-reg
- 31 × addq reg,reg
- 30 × jmp label
- 30 × vpsrlq imm,xmm,xmm
- 28 × shrq imm,reg
- 27 × vpinsrb imm,mem,xmm,xmm
- 24 × cmpq reg,reg
- 24 × vxorps mem,ymm,ymm
- 23 × movl reg,mem
- 22 × vpblendw imm,xmm,xmm,xmm
- 21 × vpmovzxbw xmm,ymm
- 21 × callq ind-mem-got
- 19 × vmovq xmm,reg
- 18 × vpextrq imm,xmm,reg
- 18 × xorq reg,mem
- 18 × subq reg,reg
- 17 × movl mem,reg
- 17 × vmovdqa xmm,mem
- 16 × testq reg,reg
- 16 × movzbl mem,reg
- 15 × jae label
- 14 × vmovdqa mem,xmm
- 13 × movl reg,reg
- 13 × movl imm,mem
- 13 × vpblendd imm,xmm,xmm,xmm
- 12 × jb label
- 12 × movbel reg,mem
- 12 × vpbroadcastd mem-rip,xmm
- 12 × vmovd mem-rip,xmm
- 12 × vmovq mem-rip,xmm
- 11 × incq reg
- 11 × vxorps xmm,xmm,xmm
- 11 × vpxor xmm,xmm,xmm
- 10 × movb reg,mem
- 10 × subq imm,reg
- 10 × vpbroadcastq mem-rip,ymm
- 10 × vpaddq ymm,ymm,ymm
- 10 × vpsrlvw ymm,ymm,ymm
- 10 × vpmovwb ymm,xmm
- 10 × cmovbq reg,reg
- 10 × xorb imm,mem
- 9 × retq 
- 9 × vpsrlq imm,ymm,ymm
- 9 × vextracti32x4 imm,ymm,xmm
- 9 × vpternlogq imm,xmm,xmm,xmm
- 9 × vpaddb xmm,xmm,xmm
