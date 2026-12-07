# verifier-musl

source: `asm/verifier-musl.s`

| metric | value |
|---|---|
| functions in file | 174 |
| core functions (reachable from leanvm_verify, panic entries not entered) | 159 |
| instructions in core functions (all rows below count core functions only) | 58951 |
| Kraken parses+semantics, upstream 566929d1 | 58508/58951 (99.2%) |
| Kraken parses+semantics, fork 6930e39 | 58887/58951 (99.9%) |
| x86isa slice | 58946/58951 (100.0%) |
| Supported (upstream ∧ slice) | 58508/58951 (99.2%) |
| Supported (fork ∧ slice) | 58887/58951 (99.9%) |
| core functions fully Supported (upstream) | 94/159 (59.1%) |
| core functions fully Supported (fork) | 138/159 (86.8%) |
| ... and free of hard R blockers (fork) | 138/159 (86.8%) |
| jump tables (data words naming .LBB) | 2 |
| functions referenced from data (vtables/fn pointers) | 16 |
| data labels by section | {'.rodata._RNvMsa_NtCs1gUZZmupoa8_4core3fmtNtB5_9Formatter3pad': 1, '.rodata._RNvMsa_NtCs1gUZZmupoa8_4core3fmtNtB5_9Formatter12pad_integral': 1, '.bss._RNvNtCs4YUruwnINuy_6leanvm4bump5ARENA': 1, '.data.rel.ro': 11, '.rodata': 77, '.rodata.cst8': 2, '.rodata.str1.1': 2, '.rodata.cst16': 1, '.rodata.cst32': 14, '.rodata.cst4': 16} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| leanvm_verify | 159 | 58951 | 58887/58951 (99.9%) | 58508/58951 (99.2%) | 138/159 | GOT slot load (sym@GOTPCREL): 28; RIP-relative data reference into bss: 63; RIP-relative data reference into data: 15; RIP-relative data reference into rodata: 66; function address taken (lea fn(%rip)): 4; indirect call/jmp (register/memory): 142; indirect call/jmp through GOT: 165; kraken .align pseudo-instruction (nopalign): 1060; red zone (negative offset from %rsp): 12; rep string instruction (x86isa: one iteration per step): 10; ud2 trap (panic/abort path): 5 |

## Instructions outside Supported in core functions (count, form, reason)

- 38 × `bsrq [reg,reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 6 × `rep movsq [mem,esds-mem] K-fork:parse error: <input>:1:3: expected x64_string_op; K-up`
- 5 × `divl [reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 5 × `ud2 [] K-fork:parse error: <input>:1:0: expected end of input; K-up; X:UD2: #UD in x86isa (a fault: no successful step); in the ingested programs a trap byteArray`
- 4 × `rep bsfq [reg,reg] K-fork:parse error: <input>:1:4: expected x64_string_op; K-up`
- 4 × `divq [reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`
- 2 × `divb [reg] K-fork:parse error: <input>:1:0: expected end of input; K-up`

## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `nIn6iiRdF_8verifier6layout6tables` | core | 7937 | 7937 | 7929 | 1592 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.293,"a",@progbits': 2, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.292,"aw",@progbits': 3, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.294,"a",@progbits': 2, '.text(function address)': 4, '.rodata.str1.1,"aMS",@progbits,1': 3, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.237,"a",@progbits': 2, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.238,"a",@progbits': 2, '.rodata.cst4,"aM",@progbits,4': 8, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.284,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.286,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.287,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.288,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.289,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.290,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.291,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.240,"a",@progbits': 2, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.275,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.276,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.277,"a",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.278,"aw",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.244,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.245,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.246,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.247,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.250,"a",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.255,"aw",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.251,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.252,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.253,"a",@progbits': 1} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into data: 5; RIP-relative data reference into rodata: 39; function address taken (lea fn(%rip)): 4; indirect call/jmp (register/memory): 1; indirect call/jmp through GOT: 6; kraken .align pseudo-instruction (nopalign): 349 |
| `leanvm_verify` | core | 4227 | 4214 | 4180 | 1560 | {'.bss._RNvNtCs4YUruwnINuy_6leanvm4bump5ARENA,"aw",@nobits': 60, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.90,"aw",@progbits': 1} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into bss: 60; RIP-relative data reference into data: 1; indirect call/jmp (register/memory): 4; indirect call/jmp through GOT: 29; kraken .align pseudo-instruction (nopalign): 7; rep string instruction (x86isa: one iteration per step): 5 |
| `nIn6iiRdF_8verifier3bus18verify_bus_balance` | core | 3411 | 3408 | 3360 | 1288 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.131,"a",@progbits': 1, '.rodata.cst16,"aM",@progbits,16': 1} | GOT slot load (sym@GOTPCREL): 5; RIP-relative data reference into rodata: 2; indirect call/jmp (register/memory): 37; indirect call/jmp through GOT: 6; kraken .align pseudo-instruction (nopalign): 11; rep string instruction (x86isa: one iteration per step): 1 |
| `nIn6iiRdF_8verifier11ring_switch11ring_switch` | core | 2598 | 2597 | 2562 | 600 | {} | GOT slot load (sym@GOTPCREL): 2; indirect call/jmp (register/memory): 31; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 7; rep string instruction (x86isa: one iteration per step): 1 |
| `nIn6iiRdF_8verifier22verify_stacked_opening` | core | 1946 | 1946 | 1932 | 840 | {'.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.205,"aw",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.148,"aw",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.149,"aw",@progbits': 1} | GOT slot load (sym@GOTPCREL): 2; RIP-relative data reference into data: 3; indirect call/jmp (register/memory): 8; indirect call/jmp through GOT: 4; kraken .align pseudo-instruction (nopalign): 2 |
| `nIn6iiRdF_8verifier6layout13flushes_arith` | core | 1773 | 1773 | 1773 | 552 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.237,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.238,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.258,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.259,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.244,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.260,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.261,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.251,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.240,"a",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.266,"aw",@progbits': 1} | RIP-relative data reference into data: 1; RIP-relative data reference into rodata: 9; kraken .align pseudo-instruction (nopalign): 85 |
| `nIn6iiRdF_8verifier6keccak4open` | core | 1619 | 1617 | 1615 | 1496 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 5 |
| `nIn6iiRdF_8verifier6keccak12verify_layer` | core | 1416 | 1415 | 1376 | 1224 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.141,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.233,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.220,"a",@progbits': 1} | RIP-relative data reference into rodata: 3; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 9 |
| `nIn6iiRdF_8verifier3bus14table_sumcheck` | core | 1323 | 1323 | 1319 | 344 | {} | indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 12 |
| `nIn6iiRdF_8verifier4whir11verify_whirs0_0B5_` | core | 1300 | 1300 | 1300 | 328 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier6keccak13verify_keccak` | core | 1170 | 1166 | 1144 | 2552 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.131,"a",@progbits': 1} | GOT slot load (sym@GOTPCREL): 4; RIP-relative data reference into rodata: 1; indirect call/jmp (register/memory): 13; indirect call/jmp through GOT: 5; kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier5fieldNtB2_1K3inv` | core | 1144 | 1144 | 1144 | 24 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier4walks2_0B3_` | core | 1101 | 1101 | 1100 | 296 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 4 |
| `gUZZmupoa8_4core4iter8adaptersINtB2_12GenericShuntINtNtB2_3map3MapINtNtNtB6_3ops5range5RangemENCNvMNtCs60nIn6iiRdF_8verifier4wireNtNtB1M_10transcript5Proof10from_bytess0_0EINtNtB6_6option6OptionNtNtB6_7convert10InfallibleEENtNtNtB4_6traits8iterator8Iterator4nextB1M_` | core | 971 | 971 | 966 | 600 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 1; indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 17 |
| `nIn6iiRdF_8verifier6layoutNtB2_4Form10add_scaled` | core | 919 | 919 | 902 | 248 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 14; kraken .align pseudo-instruction (nopalign): 25 |
| `nIn6iiRdF_8verifier11multilinear16multilinear_evalNtNtB4_5field1EEB4_` | core | 879 | 879 | 879 | 392 | {} | kraken .align pseudo-instruction (nopalign): 5 |
| `nIn6iiRdF_8verifier11multilinear9eq_kernel` | core | 868 | 868 | 867 | 376 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 3 |
| `gUZZmupoa8_4core3ptr9drop_glueNtNtCs60nIn6iiRdF_8verifier6layout6LayoutEBF_` | core | 838 | 838 | 838 | 24 | {} | kraken .align pseudo-instruction (nopalign): 77 |
| `nIn6iiRdF_8verifier6layoutNtB2_4Form8evaluate` | core | 820 | 820 | 820 | 168 | {} | kraken .align pseudo-instruction (nopalign): 10 |
| `nIn6iiRdF_8verifier4whir8fold_row` | core | 817 | 817 | 817 | 312 | {'.rodata.cst8,"aM",@progbits,8': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.210,"a",@progbits': 1} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core5slice4sort6stable9quicksort9quicksortTyAhj20_ENCINvMNtCshUCiHv8I5f8_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1m_11collections5btree3mapINtB29_8BTreeMapyB17_EINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB39_8adapters3map3MapINtNtB8_4iter4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENCNvNtB4P_4wire10read_phases2_0EE0E0EB4P_` | core | 785 | 784 | 782 | 88 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 17; ud2 trap (panic/abort path): 1 |
| `gUZZmupoa8_4core5slice4sort6stable9quicksort9quicksortjNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2o_` | core | 748 | 747 | 745 | 72 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 22; ud2 trap (panic/abort path): 1 |
| `gUZZmupoa8_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCshUCiHv8I5f8_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs60nIn6iiRdF_8verifier` | core | 734 | 733 | 731 | 56 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 19; ud2 trap (panic/abort path): 1 |
| `gUZZmupoa8_4core5slice4sort6stable9quicksort9quicksortTNtNtCs60nIn6iiRdF_8verifier5field1KINtNtCshUCiHv8I5f8_5alloc3vec3VectEENCINvMNtB1K_5sliceSB15_11sort_by_keyjNCNCNvMNtB1a_8bytecodeNtB2X_8Bytecode3news_0s0_0E0EB1a_` | core | 730 | 729 | 727 | 88 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 17; ud2 trap (panic/abort path): 1 |
| `gUZZmupoa8_4core5slice4sort8unstable9quicksort9quicksortyNvYyNtNtBa_3cmp10PartialOrd2ltECs60nIn6iiRdF_8verifier` | core | 694 | 693 | 692 | 328 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 13; ud2 trap (panic/abort path): 1 |
| `_NtNtNtNtCshUCiHv8I5f8_5alloc11collections5btree3map5entryINtB5_11VacantEntryyAhj20_E12insert_entryCs60nIn6iiRdF_8verifier` | core | 682 | 682 | 663 | 200 | {} | GOT slot load (sym@GOTPCREL): 4; indirect call/jmp (register/memory): 6; indirect call/jmp through GOT: 9; kraken .align pseudo-instruction (nopalign): 11 |
| `nIn6iiRdF_8verifier8bytecodeNtB2_8Bytecode8evaluate` | core | 601 | 601 | 601 | 248 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `o_NtNtNtCshUCiHv8I5f8_5alloc11collections5btree3mapINtB7_8BTreeMapyAhj20_EINtNtNtNtCs1gUZZmupoa8_4core4iter6traits7collect12FromIteratorTyB1a_EE9from_iterINtNtNtB1o_8adapters3map3MapINtNtNtB1q_5slice4iter4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENCNvNtB3w_4wire10read_phases2_0EEB3w_` | core | 590 | 590 | 582 | 392 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 5; kraken .align pseudo-instruction (nopalign): 15 |
| `nIn6iiRdF_8verifier10transcript8sumcheck` | core | 535 | 533 | 528 | 408 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 8 |
| `gUZZmupoa8_4core5slice4sort6stable5drift4sortjNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2f_` | core | 476 | 469 | 467 | 760 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 14 |
| `nIn6iiRdF_8verifier4whir14subspace_roots` | core | 470 | 470 | 469 | 184 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 4 |
| `gUZZmupoa8_4core5slice4sort6stable5drift4sortTjyENCINvMNtCshUCiHv8I5f8_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs60nIn6iiRdF_8verifier` | core | 432 | 425 | 423 | 728 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 14 |
| `gUZZmupoa8_4core5slice4sort6stable5drift4sortTNtNtCs60nIn6iiRdF_8verifier5field1KINtNtCshUCiHv8I5f8_5alloc3vec3VectEENCINvMNtB1B_5sliceSBW_11sort_by_keyjNCNCNvMNtB11_8bytecodeNtB2N_8Bytecode3news_0s0_0E0EB11_` | core | 407 | 400 | 398 | 744 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 14 |
| `gUZZmupoa8_4core5slice4sort6stable5drift4sortTyAhj20_ENCINvMNtCshUCiHv8I5f8_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB1d_11collections5btree3mapINtB1Z_8BTreeMapyBY_EINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2Y_8adapters3map3MapINtNtB8_4iter4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENCNvNtB4D_4wire10read_phases2_0EE0E0EB4D_` | core | 405 | 399 | 397 | 744 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 14 |
| `gUZZmupoa8_4core3fmtNtB5_9Formatter3pad` | core | 402 | 402 | 397 | 40 | {'.rodata._RNvMsa_NtCs1gUZZmupoa8_4core3fmtNtB5_9Formatter3pad,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; indirect call/jmp (register/memory): 5; kraken .align pseudo-instruction (nopalign): 9 |
| `nIn6iiRdF_8verifier4whir10novel_eval` | core | 390 | 390 | 389 | 168 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 3 |
| `_NtCs60nIn6iiRdF_8verifier6layoutNtB5_7Flushes7counted` | core | 378 | 378 | 378 | 120 | {} | kraken .align pseudo-instruction (nopalign): 22 |
| `nIn6iiRdF_8verifier4hash8keccak_f` | core | 364 | 364 | 363 | 424 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.141,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier11multilinearNtB2_6Scaler3new` | core | 355 | 355 | 355 | 264 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier8read_ood` | core | 354 | 354 | 346 | 344 | {'.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.91,"aw",@progbits': 1} | GOT slot load (sym@GOTPCREL): 2; RIP-relative data reference into data: 1; indirect call/jmp (register/memory): 4; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCs60nIn6iiRdF_8verifier6layoutNtB5_7Flushes8bytecode` | core | 347 | 347 | 347 | 120 | {} | kraken .align pseudo-instruction (nopalign): 11 |
| `_NtCs60nIn6iiRdF_8verifier6layoutNtB5_7Flushes11memory_cols` | core | 331 | 331 | 331 | 72 | {} | kraken .align pseudo-instruction (nopalign): 16 |
| `nIn6iiRdF_8verifier10transcriptNtB4_10Transcript6merkle` | core | 302 | 301 | 297 | 280 | {} | indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 3; rep string instruction (x86isa: one iteration per step): 1 |
| `nIn6iiRdF_8verifier6layout14flushes_keccaks1_0B5_` | core | 292 | 292 | 292 | 88 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `gUZZmupoa8_4core5slice4sort6shared9smallsort12sort8_stableTjyENCINvMNtCshUCiHv8I5f8_5alloc5sliceSB19_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB19_E9from_iterINtNtNtB35_8adapters3zip3ZipINtNtNtB1l_3vec9into_iter8IntoIterjEIB4q_yEEE0E0ECs60nIn6iiRdF_8verifier` | core | 276 | 276 | 276 | 0 | {} |  |
| `_NtCs60nIn6iiRdF_8verifier6layoutNtB5_7Flushes6memory` | core | 271 | 271 | 271 | 88 | {} | kraken .align pseudo-instruction (nopalign): 15 |
| `_NtCs60nIn6iiRdF_8verifier5fieldNtB5_6Scaled3mul` | core | 257 | 257 | 257 | 88 | {} |  |
| `nIn6iiRdF_8verifier10transcriptNtB4_10Transcript12next_scalars` | core | 233 | 233 | 227 | 248 | {} | GOT slot load (sym@GOTPCREL): 2; indirect call/jmp (register/memory): 3; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `_NtNtNtCshUCiHv8I5f8_5alloc11collections5btree3mapINtB8_8BTreeMappppENtNtCs1gUZZmupoa8_4core5clone5Clone5clone13clone_subtreeINtNtBe_3vec3VecjENtNtCs60nIn6iiRdF_8verifier5field1ENtNtBe_5alloc6GlobalEB2u_` | core | 211 | 211 | 209 | 120 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier5field5clmul` | core | 209 | 209 | 209 | 0 | {} | red zone (negative offset from %rsp): 2 |
| `gUZZmupoa8_4core5array11try_from_fnINtNtNtB4_3ops9try_trait17NeverShortCircuitNtNtCs60nIn6iiRdF_8verifier5field1EEKj19_NCINvMBJ_BG_10wrap_mut_1jNCNvNtB1r_6keccak12verify_layers2_0E0EB1r_` | core | 205 | 205 | 204 | 504 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core5arrayARej9_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs60nIn6iiRdF_8verifier6layout4colsKBA_E0E0EB22_` | core | 205 | 205 | 196 | 136 | {} | indirect call/jmp through GOT: 9; kraken .align pseudo-instruction (nopalign): 9 |
| `nIn6iiRdF_8verifier4whir14sample_queries` | core | 199 | 197 | 195 | 296 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 3; rep string instruction (x86isa: one iteration per step): 1 |
| `nIn6iiRdF_8verifier11multilinear9index_mle` | core | 197 | 197 | 197 | 40 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier6layout16jump_constraints` | core | 193 | 193 | 193 | 136 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.247,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.254,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.250,"a",@progbits': 1, '.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.255,"aw",@progbits': 1} | RIP-relative data reference into data: 1; RIP-relative data reference into rodata: 3 |
| `gUZZmupoa8_4core3fmtNtB5_9Formatter12pad_integral` | core | 187 | 187 | 180 | 72 | {'.rodata._RNvMsa_NtCs1gUZZmupoa8_4core3fmtNtB5_9Formatter12pad_integral,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; indirect call/jmp (register/memory): 7; kraken .align pseudo-instruction (nopalign): 3 |
| `_NtCshUCiHv8I5f8_5alloc5sliceSRSNtNtCs60nIn6iiRdF_8verifier6layout4FormINtB5_6ConcatBA_E6concatBE_` | core | 187 | 187 | 187 | 88 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier4hash11keccak_hash` | core | 184 | 184 | 181 | 440 | {} | indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier10transcriptNtB4_10Transcript11grind_check` | core | 181 | 181 | 176 | 200 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 2 |
| `I5f8_5alloc3vecINtB6_3VecTINtNtB8_5boxed3BoxDG_INtNtNtCs1gUZZmupoa8_4core3ops8function2FnTRL0_SNtNtCs60nIn6iiRdF_8verifier5field1EEEp6OutputB1O_EL_EB1O_EE16extend_desugaredINtNtNtNtB19_4iter8adapters10filter_map9FilterMapINtNtNtB19_5slice4iter4IterNtNtB1S_3bus11ColumnClaimENCNvB1S_4walks3_0EEB1S_` | core | 178 | 178 | 175 | 104 | {'.data.rel.ro..Lanon.0dc32c2add7f98461a0a4237d4328299.101,"aw",@progbits': 1} | RIP-relative data reference into data: 1; kraken .align pseudo-instruction (nopalign): 4 |
| `nIn6iiRdF_8verifier3bus10bus_layout` | core | 173 | 173 | 171 | 56 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 3 |
| `gUZZmupoa8_4core3ptr9drop_glueINtNtCshUCiHv8I5f8_5alloc3vec3VecIBC_NtNtCs60nIn6iiRdF_8verifier6layout4FormEEEB1g_` | core | 168 | 168 | 168 | 0 | {} | kraken .align pseudo-instruction (nopalign): 15 |
| `nIn6iiRdF_8verifier4whirNtB2_8Subspace2at` | core | 168 | 168 | 168 | 72 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `I5f8_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtCs60nIn6iiRdF_8verifier5field1EEINtB4_18SpecFromIterNestedB13_INtNtNtNtCs1gUZZmupoa8_4core4iter8adapters3map3MapINtNtNtB2g_3ops5range5RangejENCNvNtB17_6keccak12verify_layers3_0EE9from_iterB17_` | core | 163 | 163 | 163 | 104 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `I5f8_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathEINtB4_18SpecFromIterNestedB13_INtNtNtNtCs1gUZZmupoa8_4core4iter8adapters3map3MapINtNtNtB2r_5slice4iter4IteryENCNvNtB17_4wire10read_phases4_0EE9from_iterB17_` | core | 154 | 154 | 152 | 72 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 4 |
| `nIn6iiRdF_8verifier6keccak16linear_transposeNtNtB4_5field1EEB4_` | core | 150 | 150 | 148 | 4096 | {'.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.16,"a",@progbits': 1, '.rodata..Lanon.0dc32c2add7f98461a0a4237d4328299.17,"a",@progbits': 1, '.rodata.cst8,"aM",@progbits,8': 1} | RIP-relative data reference into rodata: 3; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 4 |
| `_NtCs60nIn6iiRdF_8verifier6layoutNtB5_7Flushes13state_derived` | core | 149 | 149 | 149 | 0 | {} |  |
| `nIn6iiRdF_8verifier11ring_switch11frobenius_8` | core | 146 | 146 | 146 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core3ptr9drop_glueNtNtCs60nIn6iiRdF_8verifier6layout4FormEBF_` | core | 142 | 142 | 142 | 0 | {} | kraken .align pseudo-instruction (nopalign): 11 |
| `gUZZmupoa8_4core3ptr9drop_glueINtNtNtNtCshUCiHv8I5f8_5alloc11collections5btree3map8BTreeMapjyEECs60nIn6iiRdF_8verifier` | core | 142 | 142 | 142 | 0 | {} | kraken .align pseudo-instruction (nopalign): 11 |
| `gUZZmupoa8_4core3ptr9drop_glueINtNtNtNtCshUCiHv8I5f8_5alloc11collections5btree3map8BTreeMapyAhj20_EECs60nIn6iiRdF_8verifier` | core | 142 | 142 | 142 | 0 | {} | kraken .align pseudo-instruction (nopalign): 11 |
| `nIn6iiRdF_8verifier5field6powers` | core | 140 | 140 | 140 | 104 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCs60nIn6iiRdF_8verifier5fieldNtB5_1E3pow` | core | 138 | 138 | 138 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core3fmt5write` | core | 137 | 137 | 133 | 56 | {} | indirect call/jmp (register/memory): 4; kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core4iter8adapters5chainINtB4_5ChainIBO_IBO_IBO_INtNtB6_3map3MapINtNtNtBa_5slice4iter4IterReENCNvNtCs60nIn6iiRdF_8verifier6layout14keccak_columnss0_0EIB1c_INtNtNtBa_3ops5range5RangejENCNCB1W_00EEB2P_EIB1c_B2U_NCB1W_s_0EEINtNtNtBa_5array4iter8IntoIterNtNtCshUCiHv8I5f8_5alloc6string6StringKj1_EENtNtNtB8_6traits8iterator8Iterator9size_hintB20_` | core | 137 | 137 | 137 | 24 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared9smallsort12sort4_stablejNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2s_` | core | 133 | 133 | 133 | 0 | {} |  |
| `_NtCs60nIn6iiRdF_8verifier5fieldNtB6_1E3sumINtNtNtNtCs1gUZZmupoa8_4core4iter8adapters3map3MapINtNtBR_3zip3ZipINtNtNtBV_5slice4iter6ChunksBB_EINtB1T_4IterBB_EENCNvNtB8_6keccak12verify_layers1_0EEB8_` | core | 131 | 131 | 131 | 104 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier3bus18verify_bus_balances0_0B5_` | core | 127 | 127 | 127 | 216 | {} |  |
| `I5f8_5alloc3vec14spec_from_elemINtB5_3VecNtNtCs60nIn6iiRdF_8verifier6layout4FormENtB3_12SpecFromElem9from_elemNtNtB7_5alloc6GlobalEBZ_` | core | 125 | 125 | 125 | 104 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier4whir11verify_whir0B5_` | core | 124 | 124 | 124 | 0 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `gUZZmupoa8_4core4iter8adapters5chainINtB4_5ChainIBO_INtNtB6_3map3MapINtNtNtBa_5slice4iter4IterReENCNvNtCs60nIn6iiRdF_8verifier6layout14keccak_columnss0_0EIB14_INtNtNtBa_3ops5range5RangejENCNCB1O_00EEB2H_ENtNtNtB8_6traits8iterator8Iterator9size_hintB1S_` | core | 118 | 118 | 118 | 0 | {} | red zone (negative offset from %rsp): 10 |
| `gUZZmupoa8_4core5slice4sort6shared9smallsort19bidirectional_mergejNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2z_` | core | 116 | 116 | 116 | 24 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier11multilinear13stack_offsets` | core | 115 | 114 | 114 | 32 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `nIn6iiRdF_8verifier10transcriptNtB4_10Transcript11next_scalar` | core | 109 | 109 | 107 | 200 | {} | indirect call/jmp through GOT: 2 |
| `I5f8_5alloc3fmt6format12format_inner` | core | 105 | 105 | 105 | 32 | {'.data.rel.ro..Lanon.d16c971097403d79ac90443d2d4cdaeb.38,"aw",@progbits': 1} | RIP-relative data reference into data: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier11multilinear3dot` | core | 105 | 105 | 105 | 88 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `I5f8_5alloc3vec14spec_from_elemINtNtCs1gUZZmupoa8_4core6option6OptionNtNtCs60nIn6iiRdF_8verifier5field1EENtB3_12SpecFromElem9from_elemNtNtB7_5alloc6GlobalEB1r_` | core | 103 | 103 | 103 | 0 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `nIn6iiRdF_8verifier11multilinear7eq_eval` | core | 103 | 103 | 103 | 72 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core5arrayARej4_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs60nIn6iiRdF_8verifier6layout4colsKBA_E0E0EB22_` | core | 101 | 101 | 97 | 56 | {} | indirect call/jmp through GOT: 4; kraken .align pseudo-instruction (nopalign): 4 |
| `_NtCshUCiHv8I5f8_5alloc5sliceSINtNtB7_3vec3VecNtNtCs60nIn6iiRdF_8verifier5field1EEINtB5_6ConcatBO_E6concatBS_` | core | 100 | 100 | 98 | 40 | {} | indirect call/jmp through GOT: 2 |
| `nIn6iiRdF_8verifier11multilinear9poly_eval` | core | 97 | 97 | 97 | 56 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier11multilinearNtB4_9Placement8eq_above` | core | 96 | 96 | 93 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core5slice4sort6shared5pivot11median3_recjNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2n_` | core | 95 | 95 | 95 | 0 | {} |  |
| `gUZZmupoa8_4core5arrayAjj2_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitNtNtCs60nIn6iiRdF_8verifier3bus11ColumnClaimENCINvMBN_BK_10wrap_mut_1jNCNvB1t_18verify_bus_balances_0E0EB1v_` | core | 91 | 91 | 89 | 40 | {} | indirect call/jmp through GOT: 2 |
| `_NtCshUCiHv8I5f8_5alloc5sliceSRSNtNtCs60nIn6iiRdF_8verifier5field1EINtB5_6ConcatBA_E6concatBE_` | core | 89 | 89 | 88 | 40 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier10transcriptNtB4_10Transcript6sample` | core | 84 | 84 | 82 | 208 | {} | indirect call/jmp through GOT: 2 |
| `gUZZmupoa8_4core5arrayARej3_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs60nIn6iiRdF_8verifier6layout4colsKBA_E0E0EB22_` | core | 83 | 83 | 80 | 40 | {} | indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 3 |
| `I5f8_5alloc3vec14spec_from_elemNtNtCs60nIn6iiRdF_8verifier5field1ENtB3_12SpecFromElem9from_elemNtNtB7_5alloc6GlobalEBP_` | core | 81 | 81 | 81 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `nIn6iiRdF_8verifier10transcriptNtB2_6Sponge6duplex` | core | 77 | 77 | 75 | 208 | {} | indirect call/jmp through GOT: 2 |
| `_NtCs60nIn6iiRdF_8verifier5fieldNtB5_1ENtNtNtCs1gUZZmupoa8_4core3ops5arith3Mul3mul` | core | 77 | 77 | 77 | 24 | {} |  |
| `I5f8_5alloc3vec14spec_from_elemNtNtCs60nIn6iiRdF_8verifier6layout4FormNtB3_12SpecFromElem9from_elemNtNtB7_5alloc6GlobalEBP_` | core | 75 | 75 | 75 | 56 | {} |  |
| `I5f8_5alloc6stringNtB5_6StringNtNtCs1gUZZmupoa8_4core3fmt5Write10write_char` | core | 74 | 74 | 74 | 0 | {} |  |
| `I5f8_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtCs60nIn6iiRdF_8verifier5field1EEINtB4_18SpecFromIterNestedB13_INtNtNtNtCs1gUZZmupoa8_4core4iter8adapters3map3MapINtNtNtB2g_5slice4iter4IterB13_ENCNvNtB17_3bus18verify_bus_balances3_0EE9from_iterB17_` | core | 72 | 72 | 72 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core5slice4sort8unstable7ipnsortyNvYyNtNtB8_3cmp10PartialOrd2ltECs60nIn6iiRdF_8verifier` | core | 68 | 67 | 67 | 0 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `gUZZmupoa8_4core3fmt3num3impjNtB9_7Display3fmt` | core | 67 | 67 | 67 | 24 | {'.rodata..Lanon.b73d686095d6ff76eca06c7da792cfe3.194,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `gUZZmupoa8_4core5slice4sort6stable14driftsort_mainjNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtB8_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0INtNtB18_3vec3VecjEEB2i_` | core | 66 | 66 | 66 | 4096 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared9smallsort25insertion_sort_shift_leftjNCINvMNtCshUCiHv8I5f8_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs60nIn6iiRdF_8verifier11multilinear13stack_offsets0E0EB2F_` | core | 62 | 62 | 62 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core5slice4sort6stable14driftsort_mainTNtNtCs60nIn6iiRdF_8verifier5field1KINtNtCshUCiHv8I5f8_5alloc3vec3VectEENCINvMNtB1E_5sliceSBZ_11sort_by_keyjNCNCNvMNtB14_8bytecodeNtB2Q_8Bytecode3news_0s0_0E0IB1A_BZ_EEB14_` | core | 59 | 59 | 59 | 4096 | {} |  |
| `gUZZmupoa8_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCshUCiHv8I5f8_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecBZ_EECs60nIn6iiRdF_8verifier` | core | 59 | 59 | 59 | 4096 | {} |  |
| `gUZZmupoa8_4core5slice4sort6stable14driftsort_mainTyAhj20_ENCINvMNtCshUCiHv8I5f8_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB22_8BTreeMapyB11_EINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB32_8adapters3map3MapINtNtB6_4iter4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENCNvNtB4H_4wire10read_phases2_0EE0E0INtNtB1g_3vec3VecBZ_EEB4H_` | core | 59 | 59 | 59 | 4096 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared5pivot11median3_recTyAhj20_ENCINvMNtCshUCiHv8I5f8_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapyB16_EINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB38_8adapters3map3MapINtNtB8_4iter4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENCNvNtB4O_4wire10read_phases2_0EE0E0EB4O_` | core | 59 | 59 | 59 | 0 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared5pivot11median3_recTNtNtCs60nIn6iiRdF_8verifier5field1KINtNtCshUCiHv8I5f8_5alloc3vec3VectEENCINvMNtB1J_5sliceSB14_11sort_by_keyjNCNCNvMNtB19_8bytecodeNtB2W_8Bytecode3news_0s0_0E0EB19_` | core | 58 | 58 | 58 | 0 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCshUCiHv8I5f8_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs60nIn6iiRdF_8verifier` | core | 58 | 58 | 58 | 0 | {} |  |
| `gUZZmupoa8_4core5slice4sort6shared5pivot11median3_recyNvYyNtNtBa_3cmp10PartialOrd2ltECs60nIn6iiRdF_8verifier` | core | 58 | 58 | 58 | 0 | {} |  |
| `nIn6iiRdF_8verifier22verify_stacked_openings_0B3_` | core | 56 | 56 | 55 | 24 | {} | indirect call/jmp (register/memory): 1; kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs60nIn6iiRdF_8verifier` | core | 56 | 56 | 56 | 0 | {} |  |
| `I5f8_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtCs60nIn6iiRdF_8verifier5field1EEINtB4_18SpecFromIterNestedB13_INtNtNtNtCs1gUZZmupoa8_4core4iter8adapters3map3MapINtNtNtB2g_5slice4iter4IterNtNtB17_11multilinear9PlacementENCNvNtB17_3bus18verify_bus_balances1_0EE9from_iterB17_` | core | 55 | 55 | 55 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_` | core | 42 | 42 | 42 | 0 | {} |  |
| `gUZZmupoa8_4core5slice4sort8unstable8heapsort8heapsortyNvYyNtNtBa_3cmp10PartialOrd2ltECs60nIn6iiRdF_8verifier` | core | 42 | 42 | 42 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core3fmtNtB7_9Formatter12pad_integral12write_prefix` | core | 39 | 39 | 37 | 0 | {} | indirect call/jmp (register/memory): 2 |
| `I5f8_5alloc6stringNtB5_6StringNtNtCs1gUZZmupoa8_4core3fmt5Write9write_str` | core | 36 | 36 | 35 | 0 | {} | indirect call/jmp through GOT: 1 |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBa_` | core | 35 | 35 | 35 | 32 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs60nIn6iiRdF_8verifier` | core | 34 | 34 | 34 | 24 | {} |  |
| `_NtCs60nIn6iiRdF_8verifier5fieldNtB6_1E3sumINtNtNtNtCs1gUZZmupoa8_4core4iter8adapters5chain5ChainINtNtNtCshUCiHv8I5f8_5alloc3vec9into_iter8IntoIterBB_EB1E_EEB8_` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier3bus11ColumnClaimE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier4whir10GluedClaimE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier5field1EE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier4whir9FoldRoundE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier5field1KE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtCs60nIn6iiRdF_8verifier6layout4FormEE8grow_oneB16_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathE8grow_oneBQ_` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVecAhj20_E8grow_oneCs60nIn6iiRdF_8verifier` | core | 27 | 27 | 27 | 24 | {} |  |
| `_NtCshUCiHv8I5f8_5alloc7raw_vecINtB5_6RawVectE8grow_oneCs60nIn6iiRdF_8verifier` | core | 27 | 27 | 27 | 24 | {} |  |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `fGHjzWXRav_7___rustc14___rust_realloc` | core | 24 | 24 | 23 | 0 | {'.bss._RNvNtCs4YUruwnINuy_6leanvm4bump5ARENA,"aw",@nobits': 1} | RIP-relative data reference into bss: 1; indirect call/jmp through GOT: 1 |
| `memset` | core | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `gUZZmupoa8_4core3ptr9drop_glueINtNtCshUCiHv8I5f8_5alloc3vec3VecTINtNtBG_5boxed3BoxDG_INtNtNtB4_3ops8function2FnTRL0_SNtNtCs60nIn6iiRdF_8verifier5field1EEEp6OutputB20_EL_EB20_EEEB24_` | core | 23 | 23 | 22 | 0 | {} | indirect call/jmp (register/memory): 1; kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier4whir11verify_whirs_0INtNtNtCs1gUZZmupoa8_4core3ops8function6FnOnceTRSNtNtBa_5field1EEE9call_once6vtableBa_` | core | 23 | 23 | 21 | 0 | {} | indirect call/jmp (register/memory): 2 |
| `I5f8_5alloc3vecINtB5_3VecNtNtCs60nIn6iiRdF_8verifier3bus11ColumnClaimEINtNtCs1gUZZmupoa8_4core7convert4FromABF_j2_E4fromBJ_` | core | 22 | 21 | 21 | 0 | {} | rep string instruction (x86isa: one iteration per step): 1 |
| `J_NtNtCs1gUZZmupoa8_4core5slice4iterINtB7_4IterNtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathENtNtNtNtBb_4iter6traits8iterator8Iterator3allNCNvNtBU_4wire10read_phases1_0EBU_` | core | 22 | 22 | 22 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `memmove` | core | 21 | 21 | 21 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `fGHjzWXRav_7___rustc12___rust_alloc` | core | 19 | 19 | 19 | 0 | {'.bss._RNvNtCs4YUruwnINuy_6leanvm4bump5ARENA,"aw",@nobits': 1} | RIP-relative data reference into bss: 1 |
| `fGHjzWXRav_7___rustc19___rust_alloc_zeroed` | core | 18 | 18 | 17 | 0 | {'.bss._RNvNtCs4YUruwnINuy_6leanvm4bump5ARENA,"aw",@nobits': 1} | RIP-relative data reference into bss: 1; indirect call/jmp through GOT: 1 |
| `bcmp` | core | 14 | 14 | 14 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `nIn6iiRdF_8verifier4whir11verify_whirs_0B5_` | core | 13 | 13 | 12 | 0 | {} | indirect call/jmp (register/memory): 1 |
| `I5f8_5alloc6string6StringNtNtCs1gUZZmupoa8_4core3fmt5Write9write_fmtB6_` | core | 8 | 8 | 8 | 0 | {'.data.rel.ro..Lanon.d16c971097403d79ac90443d2d4cdaeb.38,"aw",@progbits': 1} | RIP-relative data reference into data: 1 |
| `I5f8_5alloc5boxed14box_new_uninit` | core | 8 | 8 | 8 | 0 | {} |  |
| `gUZZmupoa8_4core3ptr9drop_glueNCNvNtCs60nIn6iiRdF_8verifier4whir11verify_whirs_0EBH_` | core | 7 | 7 | 6 | 0 | {} | indirect call/jmp (register/memory): 1 |
| `I5f8_5alloc7raw_vec12handle_error` | panic | 6 | 6 | 6 | 0 | {} |  |
| `nIn6iiRdF_8verifier8read_ood0INtNtNtCs1gUZZmupoa8_4core3ops8function6FnOnceTRSNtNtB8_5field1EEE9call_once6vtableB8_` | core | 6 | 6 | 6 | 0 | {} |  |
| `nIn6iiRdF_8verifier8read_ood0B3_` | core | 6 | 6 | 6 | 0 | {} |  |
| `i_NtCs1gUZZmupoa8_4core3fmtReNtB6_7Display3fmtCs60nIn6iiRdF_8verifier` | core | 5 | 5 | 5 | 0 | {} |  |
| `nIn6iiRdF_8verifier6layout6tabless0_0INtNtNtCs1gUZZmupoa8_4core3ops8function6FnOnceTRSNtNtB8_5field1EEE9call_onceB8_` | core | 5 | 5 | 5 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking13assert_failedjjEB4_` | panic | 4 | 4 | 4 | 0 | {} |  |
| `gUZZmupoa8_4core6option13unwrap_failed` | panic | 4 | 4 | 4 | 0 | {} |  |
| `I5f8_5alloc7raw_vec17capacity_overflow` | panic | 3 | 3 | 3 | 0 | {} |  |
| `I5f8_5alloc3vecINtB6_3VecppE6remove13assert_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `I5f8_5alloc3vecINtB6_3VecppE9split_off13assert_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking19assert_failed_inner` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core5slice5index16slice_index_fail` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking5panic` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking18panic_bounds_check` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core6option13expect_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core6result13unwrap_failed` | panic | 3 | 3 | 3 | 0 | {} |  |
| `gUZZmupoa8_4core9panicking18panic_nounwind_fmt` | panic | 3 | 3 | 3 | 0 | {} |  |
| `fGHjzWXRav_7___rustc17rust_begin_unwind` | panic | 2 | 0 | 0 | 0 | {} | ud2 trap (panic/abort path): 2 |
| `gUZZmupoa8_4core3ptr9drop_glueNtNtCshUCiHv8I5f8_5alloc6string6StringEBF_` | core | 1 | 1 | 1 | 0 | {} |  |
| `gUZZmupoa8_4core3ptr9drop_glueNCNvNtCs60nIn6iiRdF_8verifier4whir11verify_whirs0_0EBH_` | core | 1 | 1 | 1 | 0 | {} |  |
| `nIn6iiRdF_8verifier4whir11verify_whirs0_0INtNtNtCs1gUZZmupoa8_4core3ops8function6FnOnceTRSNtNtBa_5field1EEE9call_once6vtableBa_` | core | 1 | 1 | 1 | 0 | {} |  |
| `gUZZmupoa8_4core3ptr9drop_glueNCNvCs60nIn6iiRdF_8verifier4walks2_0EBF_` | core | 1 | 1 | 1 | 0 | {} |  |
| `nIn6iiRdF_8verifier4walks2_0INtNtNtCs1gUZZmupoa8_4core3ops8function6FnOnceTRSNtNtB8_5field1EEE9call_once6vtableB8_` | core | 1 | 1 | 1 | 0 | {} |  |
| `gUZZmupoa8_4core3ptr9drop_glueNCNvCs60nIn6iiRdF_8verifier8read_ood0EBF_` | core | 1 | 1 | 1 | 0 | {} |  |
| `gUZZmupoa8_4core3ptr9drop_glueINtNtCshUCiHv8I5f8_5alloc3vec3VecIBC_NtNtCs60nIn6iiRdF_8verifier6merkle10MerklePathEEEB1g_` | core | 1 | 1 | 1 | 0 | {} |  |
| `memcmp` | n | 1 | 1 | 0 | 0 | {} | indirect call/jmp through GOT: 1 |

## Mnemonic histogram

movq:23983 xorq:3044 leaq:2660 cmpq:2422 andq:2414 movl:2043 je:2042 callq:1694 imulq:1486 addq:1472 xorl:1294 testq:1279 movabsq:1187 jmp:1166 jne:1022 shrq:986 orq:760 shlq:737 popq:737 pushq:728 jae:608 incq:512 subq:462 jb:412 movw:280 movzwl:272 testb:237 setb:207 shldq:185 decq:171 cmovbq:169 retq:162 cmovaeq:158 andl:138 shll:135 bswapq:132 movb:110 cmpw:104 leal:95 cmovaq:92 ja:90 movzbl:82 cmpb:80 cmpl:74 setae:66 jbe:64 notq:52 cmovneq:44 btq:44 subl:39 testl:39 bsrq:38 rolq:29 cmovel:27 shrl:26 sbbq:25 addl:24 xorb:24 adcq:21 orb:20 sete:19 setge:19 setne:18 shrdq:16 negq:15 incl:15 orl:15 andb:14 cmovbeq:14 cmovnel:13 sarq:13 seta:12 cmoveq:12 jmpq:10 decl:9 sbbb:8 ud2:7 imull:7 rep movsq:6 mulq:5 divl:5 rep bsfq:4 divq:4 setbe:3 cmovbl:3 js:3 shrb:3 decw:3 jns:2 shlb:2 movslq:2 notl:2 incb:2 divb:2 negb:1 jno:1 sbbl:1 seto:1 negl:1 subb:1

## Operand-form histogram (top 80)

- 8140 × movq mem,reg
- 7113 × movq reg,reg
- 5628 × movq reg,mem
- 3050 × movq imm,mem
- 2620 × xorq reg,reg
- 2204 × leaq mem,reg
- 2190 × andq reg,reg
- 2042 × je label
- 1750 × movl imm,reg
- 1435 × imulq reg,reg
- 1396 × callq label
- 1279 × testq reg,reg
- 1249 × xorl reg,reg
- 1187 × movabsq imm,reg
- 1166 × jmp label
- 1119 × cmpq reg,reg
- 1022 × jne label
- 963 × addq imm,reg
- 887 × cmpq imm,reg
- 742 × shrq imm,reg
- 737 × popq reg
- 720 × orq reg,reg
- 712 × pushq reg
- 704 × shlq imm,reg
- 608 × jae label
- 496 × incq reg
- 449 × addq reg,reg
- 412 × jb label
- 342 × xorq mem,reg
- 308 × leaq mem-nobase,reg
- 303 × subq reg,reg
- 249 × movzwl mem,reg
- 230 × shrq reg
- 208 × andq imm,reg
- 207 × setb reg
- 206 × cmpq mem,reg
- 190 × movw imm,mem
- 185 × shldq imm,reg,reg
- 184 × movl reg,reg
- 169 × cmovbq reg,reg
- 168 × decq reg
- 163 × callq ind-mem-got
- 162 × retq 
- 148 × leaq mem-rip,reg
- 140 × subq imm,reg
- 135 × shll imm,reg
- 132 × bswapq reg
- 123 × cmpq imm,mem
- 121 × testb reg,reg
- 118 × callq ind-reg
- 114 × cmovaeq reg,reg
- 107 × andl imm,reg
- 93 × testb imm,reg
- 90 × cmovaq reg,reg
- 90 × ja label
- 88 × movw reg,mem
- 87 × cmpq reg,mem
- 74 × leal mem,reg
- 69 × cmpw mem,reg
- 67 × movzbl reg,reg
- 66 × setae reg
- 64 × jbe label
- 62 × xorq reg,mem
- 52 × movb imm,reg
- 52 × cmpb imm,mem
- 51 × notq reg
- 47 × addq mem,reg
- 45 × xorl imm,reg
- 44 × btq reg,reg
- 44 × cmovaeq mem,reg
- 41 × cmovneq reg,reg
- 39 × cmpl imm,reg
- 39 × orq imm,reg
- 38 × movl mem,reg
- 38 × bsrq reg,reg
- 37 × movl imm,mem
- 34 × subl reg,reg
- 34 × testl reg,reg
- 34 × movl reg,mem
- 30 × movb imm,mem
