# oldvm-none

source: `asm/oldvm-none.s`

| metric | value |
|---|---|
| functions in file | 137 |
| core functions (reachable from leanvm_verify, panic entries not entered) | 137 |
| instructions in core functions (all rows below count core functions only) | 15769 |
| Kraken parses+semantics, upstream 566929d1 | 15645/15769 (99.2%) |
| Kraken parses+semantics, fork 6930e39 | 15769/15769 (100.0%) |
| x86isa slice | 15769/15769 (100.0%) |
| Supported (upstream ∧ slice) | 15645/15769 (99.2%) |
| Supported (fork ∧ slice) | 15769/15769 (100.0%) |
| core functions fully Supported (upstream) | 110/137 (80.3%) |
| core functions fully Supported (fork) | 137/137 (100.0%) |
| ... and free of hard R blockers (fork) | 137/137 (100.0%) |
| jump tables (data words naming .LBB) | 0 |
| functions referenced from data (vtables/fn pointers) | 0 |
| data labels by section | {'.rodata': 16, '.rodata.cst16': 1} |

## Per entry (functions reachable by direct reference)

| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |
|---|---|---|---|---|---|---|
| leanvm_verify | 137 | 15769 | 15769/15769 (100.0%) | 15645/15769 (99.2%) | 137/137 | GOT slot load (sym@GOTPCREL): 20; RIP-relative data reference into rodata: 24; indirect call/jmp (register/memory): 45; indirect call/jmp through GOT: 30; kraken .align pseudo-instruction (nopalign): 192 |

## Instructions outside Supported in core functions (count, form, reason)


## Per function

| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |
|---|---|---|---|---|---|---|---|
| `DH_9native_vm10keccak_gkr12verify_layer` | core | 700 | 700 | 697 | 1944 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.0,"a",@progbits': 1, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.1,"a",@progbits': 1} | RIP-relative data reference into rodata: 2; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 7 |
| `DH_9native_vm5fieldNtB2_2EW3mul` | core | 678 | 678 | 678 | 96 | {} |  |
| `DH_9native_vm10keccak_gkr11keccak_open` | core | 546 | 546 | 495 | 2152 | {} | GOT slot load (sym@GOTPCREL): 17; indirect call/jmp (register/memory): 34; kraken .align pseudo-instruction (nopalign): 19 |
| `DH_9native_vm10keccak_gkr13verify_keccak` | core | 490 | 490 | 482 | 3240 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 7 |
| `DH_9native_vm6keccak15keccak256_wordsNCNvNtB4_6verify14fiat_shamir_iv0EB4_` | core | 478 | 478 | 477 | 232 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm3bus18verify_bus_balance` | core | 432 | 432 | 428 | 4096 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.6,"a",@progbits': 2, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.7,"a",@progbits': 2, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.8,"a",@progbits': 2, '.rodata.cst16,"aM",@progbits,16': 1} | RIP-relative data reference into rodata: 7; indirect call/jmp through GOT: 4; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir11final_level` | core | 430 | 430 | 430 | 2584 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm10keccak_gkr16instance_weights` | core | 414 | 414 | 391 | 984 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_` | core | 392 | 392 | 391 | 232 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm6keccak8keccak_f` | core | 359 | 359 | 358 | 424 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.1,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bus15accumulate_side` | core | 297 | 297 | 296 | 4096 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.4,"a",@progbits': 1, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.5,"a",@progbits': 1} | RIP-relative data reference into rodata: 2; indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm10keccak_gkr11first_claim` | core | 280 | 280 | 277 | 1320 | {} | GOT slot load (sym@GOTPCREL): 1; indirect call/jmp (register/memory): 2; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir10next_level` | core | 266 | 266 | 265 | 4096 | {} | indirect call/jmp through GOT: 1 |
| `DH_9native_vm11ring_switch11ring_target` | core | 258 | 258 | 257 | 2296 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4wire14write_openings` | core | 248 | 248 | 248 | 104 | {} | kraken .align pseudo-instruction (nopalign): 12 |
| `DH_9native_vm3gkr8gkr_step` | core | 242 | 242 | 241 | 1320 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bus10bus_layout` | core | 238 | 238 | 235 | 1752 | {} | indirect call/jmp through GOT: 3; kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm5field4kmul` | core | 222 | 222 | 222 | 0 | {} |  |
| `DH_9native_vm4whir22verify_stacked_opening` | core | 219 | 219 | 218 | 456 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm5stack11ring_weight` | core | 211 | 211 | 211 | 616 | {} | kraken .align pseudo-instruction (nopalign): 7 |
| `DH_9native_vm6tables14table_sumcheck` | core | 208 | 208 | 208 | 648 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir14subspace_table` | core | 206 | 206 | 204 | 792 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm6tables19table_column_claims` | core | 206 | 206 | 206 | 0 | {} | kraken .align pseudo-instruction (nopalign): 6 |
| `DH_9native_vm4wire7phase_m` | core | 186 | 186 | 186 | 104 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm10keccak_gkr16linear_transpose` | core | 180 | 180 | 180 | 0 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.2,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; kraken .align pseudo-instruction (nopalign): 9 |
| `DH_9native_vm6tables13table_weights` | core | 177 | 177 | 177 | 200 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bus14bytecode_share` | core | 170 | 170 | 170 | 376 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6layout13column_kappas` | core | 168 | 168 | 168 | 0 | {} |  |
| `DH_9native_vm6tables11table_terms` | core | 167 | 167 | 167 | 216 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.4,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_` | core | 161 | 161 | 160 | 1928 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whirNtB2_6BasisW4eval` | core | 157 | 157 | 157 | 88 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm11ring_switch17ring_coefficients` | core | 156 | 156 | 156 | 120 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir11fold_rounds` | core | 155 | 155 | 155 | 104 | {} |  |
| `DH_9native_vm6tables18public_input_phase` | core | 141 | 141 | 141 | 552 | {} |  |
| `DH_9native_vm4whir10fold_round` | core | 136 | 136 | 136 | 120 | {} |  |
| `DH_9native_vm4wire11climb_level` | core | 135 | 135 | 135 | 152 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm11ring_switch8ring_psi` | core | 133 | 133 | 133 | 24 | {} |  |
| `DH_9native_vm6verify6verify` | core | 122 | 122 | 122 | 760 | {} |  |
| `DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_` | core | 121 | 121 | 120 | 1880 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm6layout12build_layout` | core | 121 | 121 | 121 | 1304 | {} |  |
| `DH_9native_vm6layout13placements_of` | core | 120 | 120 | 115 | 4096 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.15,"a",@progbits': 1, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.16,"a",@progbits': 1} | GOT slot load (sym@GOTPCREL): 1; RIP-relative data reference into rodata: 2; indirect call/jmp (register/memory): 2; indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm4whir14induced_weight` | core | 118 | 118 | 117 | 1112 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whir6ladder` | core | 118 | 118 | 118 | 24 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.12,"a",@progbits': 1, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.11,"a",@progbits': 1} | RIP-relative data reference into rodata: 2 |
| `DH_9native_vm10keccak_gkr12keccak_phase` | core | 112 | 112 | 111 | 408 | {} | indirect call/jmp through GOT: 1 |
| `DH_9native_vm6layout13stack_offsets` | core | 110 | 110 | 109 | 1272 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 3 |
| `DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_` | core | 108 | 108 | 108 | 1160 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm5field19multilinear_eval_byNCNvNtB4_3bus23computed_bytecode_value0EB4_` | core | 107 | 107 | 107 | 1160 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm10keccak_gkr12slot_weights` | core | 105 | 105 | 105 | 104 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm6verify16verify_execution` | core | 105 | 105 | 105 | 8 | {} |  |
| `leanvm_verify` | core | 104 | 104 | 104 | 56 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly` | core | 103 | 103 | 103 | 56 | {} |  |
| `DH_9native_vm11ring_switch11ring_switch` | core | 103 | 103 | 103 | 384 | {} |  |
| `DH_9native_vm4whir10glue_level` | core | 100 | 100 | 100 | 40 | {} |  |
| `DH_9native_vm4wire7rd_rows` | core | 100 | 100 | 100 | 24 | {} | kraken .align pseudo-instruction (nopalign): 5 |
| `DH_9native_vm10transcript10open_phase` | core | 98 | 98 | 98 | 120 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whir14sample_queries` | core | 94 | 94 | 94 | 72 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.10,"a",@progbits': 2} | RIP-relative data reference into rodata: 2; kraken .align pseudo-instruction (nopalign): 3 |
| `DH_9native_vm3bus12fingerprints` | core | 91 | 91 | 91 | 200 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_` | core | 89 | 89 | 89 | 136 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm5field9eq_kernel` | core | 87 | 87 | 87 | 56 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whir10novel_eval` | core | 85 | 85 | 84 | 1048 | {} | indirect call/jmp through GOT: 1; kraken .align pseudo-instruction (nopalign): 3 |
| `DH_9native_vm4wire6decode` | core | 84 | 84 | 84 | 24 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_` | core | 83 | 83 | 83 | 136 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm6layout20read_announced_sizes` | core | 82 | 82 | 82 | 176 | {} |  |
| `DH_9native_vm10transcript5climb` | core | 81 | 81 | 81 | 104 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whir11whir_levels` | core | 78 | 78 | 78 | 56 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir8fold_row` | core | 73 | 73 | 73 | 40 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm6layout8evaluate` | core | 68 | 68 | 68 | 40 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_` | core | 67 | 67 | 67 | 120 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field14padding_weight` | core | 67 | 67 | 67 | 56 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6tables11table_phase` | core | 67 | 67 | 67 | 88 | {} |  |
| `DH_9native_vm4whir8lanes_of` | core | 64 | 64 | 64 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm6layout11stack_point` | core | 64 | 64 | 64 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term` | core | 63 | 63 | 63 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4wire5ins_d` | core | 63 | 63 | 63 | 0 | {} | kraken .align pseudo-instruction (nopalign): 3 |
| `DH_9native_vm3bus10block_form` | core | 62 | 62 | 62 | 24 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.3,"a",@progbits': 1} | RIP-relative data reference into rodata: 1; kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field4kinv` | core | 61 | 61 | 61 | 0 | {} |  |
| `DH_9native_vm5stack17ring_claim_weight` | core | 60 | 60 | 60 | 40 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings` | core | 59 | 59 | 59 | 40 | {} |  |
| `DH_9native_vm3gkr10gkr_layers` | core | 56 | 56 | 56 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input` | core | 54 | 54 | 54 | 0 | {} |  |
| `DH_9native_vm5field14index_mle_from` | core | 54 | 54 | 54 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3gkr25verify_gkr_grand_products` | core | 53 | 53 | 53 | 24 | {} |  |
| `DH_9native_vm6layout13constraints_w` | core | 53 | 53 | 53 | 0 | {} |  |
| `DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_` | core | 52 | 52 | 52 | 0 | {} | kraken .align pseudo-instruction (nopalign): 4 |
| `DH_9native_vm4whir17subspace_at_table` | core | 52 | 52 | 50 | 280 | {} | indirect call/jmp through GOT: 2; kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment` | core | 45 | 45 | 45 | 32 | {} |  |
| `DH_9native_vm4wireNtB2_6Reader6digest` | core | 44 | 44 | 44 | 0 | {} |  |
| `DH_9native_vm5field5sum_e` | core | 43 | 43 | 43 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm5stack13column_weight` | core | 43 | 43 | 43 | 1056 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4whir10glued_eval` | core | 42 | 42 | 42 | 0 | {} |  |
| `DH_9native_vm5field14selector_point` | core | 42 | 42 | 39 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field3dot` | core | 41 | 41 | 41 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field10eq_eval_fnNCNvNtB4_6layout8eq_above0EB4_` | core | 40 | 40 | 39 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled` | core | 38 | 38 | 38 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field10bit_length` | core | 38 | 38 | 38 | 0 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars` | core | 37 | 37 | 37 | 32 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field7eq_eval` | core | 37 | 37 | 37 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5stack10push_claim` | core | 37 | 37 | 37 | 0 | {} |  |
| `DH_9native_vm5stack8read_ood` | core | 37 | 37 | 37 | 32 | {} |  |
| `DH_9native_vm4wireNtB2_6Reader5words` | core | 36 | 36 | 36 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6verify4seed` | core | 36 | 36 | 34 | 208 | {} | indirect call/jmp through GOT: 2 |
| `DH_9native_vm5inputNtB2_7Decoded5phase` | core | 33 | 33 | 33 | 0 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind` | core | 33 | 33 | 33 | 24 | {} |  |
| `DH_9native_vm5field9poly_eval` | core | 33 | 33 | 33 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm4wireNtB2_6Reader2le` | core | 32 | 32 | 32 | 0 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar` | core | 32 | 32 | 32 | 32 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar` | core | 32 | 32 | 32 | 32 | {} |  |
| `DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKje6_E6extendB4_` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5field6powers` | core | 31 | 31 | 31 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm5stack12commit_stack` | core | 30 | 30 | 30 | 168 | {} |  |
| `DH_9native_vm10transcriptNtB2_7SpongeW6absorb` | core | 29 | 29 | 29 | 0 | {} |  |
| `DH_9native_vm3bus18verify_bus_balance0B5_` | core | 28 | 28 | 28 | 0 | {} |  |
| `DH_9native_vm5field4kpow` | core | 28 | 28 | 28 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6verify7iv_word` | core | 25 | 25 | 25 | 0 | {} |  |
| `memcpy` | core | 25 | 25 | 25 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm4whir10query_bits` | core | 24 | 24 | 24 | 0 | {} |  |
| `DH_9native_vm6keccak9hash_pair` | core | 24 | 24 | 24 | 72 | {} |  |
| `memset` | core | 24 | 24 | 24 | 0 | {} | kraken .align pseudo-instruction (nopalign): 2 |
| `DH_9native_vm3bufINtB2_3BufyKje6_E6extendB4_` | core | 23 | 23 | 23 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm6layout10form_terms` | core | 23 | 23 | 23 | 0 | {'.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.13,"a",@progbits': 1, '.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.14,"a",@progbits': 1} | RIP-relative data reference into rodata: 2 |
| `DH_9native_vm5inputNtB2_7Decoded14stream_element` | core | 22 | 22 | 22 | 0 | {} |  |
| `DH_9native_vm5field6prod_e` | core | 22 | 22 | 22 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges` | core | 21 | 21 | 21 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm3bus23computed_bytecode_value` | core | 19 | 19 | 19 | 0 | {} |  |
| `DH_9native_vm4wire4find` | core | 19 | 19 | 19 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm10keccak_gkr9keccak_pi` | core | 17 | 17 | 17 | 0 | {} |  |
| `DH_9native_vm5fieldNtB2_2EW7sq_iter` | core | 16 | 16 | 16 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm10transcriptNtB4_4Rows3row` | core | 16 | 16 | 16 | 0 | {} |  |
| `DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce` | core | 14 | 14 | 14 | 0 | {} |  |
| `DH_9native_vm10transcriptNtB2_7SpongeW7squeeze` | core | 12 | 12 | 12 | 0 | {} |  |
| `_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement` | core | 11 | 11 | 11 | 0 | {} |  |
| `DH_9native_vm5inputNtB2_7Decoded11phase_count` | core | 10 | 10 | 10 | 0 | {} |  |
| `DH_9native_vm5field4kinv2sq` | core | 10 | 10 | 10 | 0 | {} | kraken .align pseudo-instruction (nopalign): 1 |
| `DH_9native_vm10transcriptNtB2_7SpongeW6duplex` | core | 8 | 8 | 8 | 0 | {} |  |

## Mnemonic histogram

movq:6805 leaq:750 xorq:715 pushq:691 cmpq:674 callq:650 movl:637 popq:594 xorl:564 addq:477 je:363 jne:263 jmp:229 andq:209 retq:158 shlq:151 imulq:148 testb:141 subq:138 cmovaeq:134 testq:121 jae:120 cmovbq:116 incq:89 jb:89 shrq:86 movabsq:74 orq:52 ja:50 movb:42 cmpl:40 cmpb:34 notq:31 andl:29 rolq:29 btq:28 movzbl:22 shll:20 setb:15 setae:14 cmoveq:14 decq:13 subl:13 sete:13 leal:12 bswapq:12 orb:12 setne:12 jbe:10 mulq:6 negq:6 cmovbl:6 andb:6 cmovaq:5 orl:4 shrl:3 cmovael:3 jge:3 xorb:2 seta:2 sarq:2 adcq:2 notl:2 cmovneq:2 testl:1 cmovel:1 imull:1 movzwl:1 btsq:1 shrdq:1 notb:1 cmovnel:1 incl:1 sbbq:1 cmovbeq:1 decl:1

## Operand-form histogram (top 80)

- 1892 × movq reg,reg
- 1738 × movq imm,mem
- 1662 × movq mem,reg
- 1486 × movq reg,mem
- 709 × leaq mem,reg
- 643 × pushq reg
- 594 × popq reg
- 575 × callq label
- 564 × xorl reg,reg
- 556 × movl imm,reg
- 404 × xorq reg,reg
- 380 × addq imm,reg
- 363 × je label
- 295 × cmpq imm,reg
- 289 × cmpq reg,reg
- 263 × jne label
- 229 × jmp label
- 199 × andq reg,reg
- 158 × retq 
- 152 × xorq mem,reg
- 147 × xorq reg,mem
- 131 × imulq reg,reg
- 124 × shlq imm,reg
- 121 × testq reg,reg
- 120 × jae label
- 116 × cmovbq reg,reg
- 112 × subq imm,reg
- 110 × testb reg,reg
- 95 × cmovaeq reg,reg
- 89 × jb label
- 86 × incq reg
- 77 × addq reg,reg
- 77 × movl reg,reg
- 74 × movabsq imm,reg
- 52 × shrq imm,reg
- 50 × ja label
- 47 × orq reg,reg
- 45 × callq ind-reg
- 40 × cmpq mem,reg
- 39 × cmovaeq mem,reg
- 37 × cmpl imm,mem
- 36 × movb imm,reg
- 32 × pushq mem
- 31 × notq reg
- 30 × callq ind-mem-got
- 30 × cmpb imm,mem
- 29 × andl imm,reg
- 29 × testb imm,reg
- 28 × btq reg,reg
- 26 × cmpq imm,mem
- 25 × subq reg,reg
- 25 × shlq reg,reg
- 24 × cmpq reg,mem
- 24 × leaq mem-rip,reg
- 23 × rolq imm,reg
- 22 × shrq reg
- 20 × shll imm,reg
- 20 × movq mem-got,reg
- 17 × addq mem,reg
- 17 × leaq mem-nobase,reg
- 16 × imulq imm,reg,reg
- 16 × pushq imm
- 15 × setb reg
- 14 × setae reg
- 14 × cmoveq reg,reg
- 14 × movzbl reg,reg
- 13 × decq reg
- 13 × sete reg
- 12 × xorq imm,reg
- 12 × bswapq reg
- 12 × orb reg,reg
- 12 × shrq reg,reg
- 12 × setne reg
- 10 × leal mem,reg
- 10 × jbe label
- 9 × subl imm,reg
- 8 × movzbl mem,reg
- 7 × movq imm,reg
- 6 × mulq reg
- 6 × andq imm,reg
