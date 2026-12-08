## leanXMSS: 108 runs

| spec | layout | start state | choice | Kraken steps | model steps | undef steps | (a) eval pass/fail | (b) pass/fail | (c) demonic | block eval eq/diff | stop | ms |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| finalize | elf6 | 0 | trivial | 3000 | 3000 | 1194 | 3000/0 | 3000/0 | 277 | 131/0 | max_steps | 365033 |
| finalize | elf6 | 0 | ones | 3000 | 3000 | 1194 | 3000/0 | 3000/0 | 917 | 131/0 | max_steps | 304464 |
| finalize | elf6 | 0 | random | 3000 | 3000 | 1194 | 3000/0 | 3000/0 | 596 | 131/0 | max_steps | 265683 |
| finalize | elf6 | 1 | trivial | 3000 | 3000 | 1352 | 3000/0 | 3000/0 | 572 | 68/0 | max_steps | 378190 |
| finalize | elf6 | 1 | ones | 3000 | 3000 | 1352 | 3000/0 | 3000/0 | 780 | 68/0 | max_steps | 333851 |
| finalize | elf6 | 1 | random | 3000 | 3000 | 1352 | 3000/0 | 3000/0 | 685 | 68/0 | max_steps | 305732 |
| finalize | elf6 | 2 | trivial | 3000 | 3000 | 1134 | 3000/0 | 3000/0 | 268 | 153/0 | max_steps | 465359 |
| finalize | elf6 | 2 | ones | 3000 | 3000 | 1134 | 3000/0 | 3000/0 | 866 | 153/0 | max_steps | 276007 |
| finalize | elf6 | 2 | random | 3000 | 3000 | 1134 | 3000/0 | 3000/0 | 571 | 153/0 | max_steps | 243786 |
| finalize | elf6 | 3 | trivial | 3000 | 3000 | 1317 | 3000/0 | 3000/0 | 992 | 82/0 | max_steps | 414860 |
| finalize | elf6 | 3 | ones | 3000 | 3000 | 1317 | 3000/0 | 3000/0 | 325 | 82/0 | max_steps | 348504 |
| finalize | elf6 | 3 | random | 3000 | 3000 | 1317 | 3000/0 | 3000/0 | 649 | 82/0 | max_steps | 265247 |
| keccak_f | elf6 | 0 | trivial | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 496 | 6/0 | max_steps | 269006 |
| keccak_f | elf6 | 0 | ones | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 1007 | 6/0 | max_steps | 226849 |
| keccak_f | elf6 | 0 | random | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 752 | 6/0 | max_steps | 149906 |
| keccak_f | elf6 | 1 | trivial | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 764 | 6/0 | max_steps | 220137 |
| keccak_f | elf6 | 1 | ones | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 739 | 6/0 | max_steps | 205877 |
| keccak_f | elf6 | 1 | random | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 755 | 6/0 | max_steps | 219745 |
| keccak_f | elf6 | 2 | trivial | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 491 | 6/0 | max_steps | 264795 |
| keccak_f | elf6 | 2 | ones | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 1012 | 6/0 | max_steps | 224989 |
| keccak_f | elf6 | 2 | random | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 773 | 6/0 | max_steps | 192576 |
| keccak_f | elf6 | 3 | trivial | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 1260 | 6/0 | max_steps | 207381 |
| keccak_f | elf6 | 3 | ones | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 243 | 6/0 | max_steps | 200852 |
| keccak_f | elf6 | 3 | random | 3000 | 3000 | 1503 | 3000/0 | 3000/0 | 743 | 6/0 | max_steps | 187923 |
| layer_read | elf6 | 0 | trivial | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 28 | 299/0 | stop pc reached | 719277 |
| layer_read | elf6 | 0 | ones | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 21 | 299/0 | stop pc reached | 430136 |
| layer_read | elf6 | 0 | random | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 27 | 299/0 | stop pc reached | 388325 |
| layer_read | elf6 | 1 | trivial | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 31 | 299/0 | stop pc reached | 695798 |
| layer_read | elf6 | 1 | ones | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 18 | 299/0 | stop pc reached | 465619 |
| layer_read | elf6 | 1 | random | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 20 | 299/0 | stop pc reached | 409859 |
| layer_read | elf6 | 2 | trivial | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 21 | 299/0 | stop pc reached | 689127 |
| layer_read | elf6 | 2 | ones | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 28 | 299/0 | stop pc reached | 430538 |
| layer_read | elf6 | 2 | random | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 25 | 299/0 | stop pc reached | 404076 |
| layer_read | elf6 | 3 | trivial | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 18 | 299/0 | stop pc reached | 641007 |
| layer_read | elf6 | 3 | ones | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 31 | 299/0 | stop pc reached | 411530 |
| layer_read | elf6 | 3 | random | 2377 | 2377 | 49 | 2377/0 | 2377/0 | 25 | 299/0 | stop pc reached | 389146 |
| memcpy | elf6 | 0 | trivial | 118 | 118 | 5 | 118/0 | 118/0 | 0 | 22/0 | stop pc reached | 17717 |
| memcpy | elf6 | 0 | ones | 118 | 118 | 5 | 118/0 | 118/0 | 5 | 22/0 | stop pc reached | 17107 |
| memcpy | elf6 | 0 | random | 118 | 118 | 5 | 118/0 | 118/0 | 4 | 22/0 | stop pc reached | 16562 |
| memcpy | elf6 | 1 | trivial | 253 | 253 | 5 | 253/0 | 253/0 | 0 | 49/0 | stop pc reached | 33204 |
| memcpy | elf6 | 1 | ones | 253 | 253 | 5 | 253/0 | 253/0 | 5 | 49/0 | stop pc reached | 30244 |
| memcpy | elf6 | 1 | random | 253 | 253 | 5 | 253/0 | 253/0 | 2 | 49/0 | stop pc reached | 27984 |
| memcpy | elf6 | 2 | trivial | 388 | 388 | 5 | 388/0 | 388/0 | 5 | 76/0 | stop pc reached | 51226 |
| memcpy | elf6 | 2 | ones | 388 | 388 | 5 | 388/0 | 388/0 | 0 | 76/0 | stop pc reached | 47815 |
| memcpy | elf6 | 2 | random | 388 | 388 | 5 | 388/0 | 388/0 | 3 | 76/0 | stop pc reached | 48562 |
| memcpy | elf6 | 3 | trivial | 58 | 58 | 5 | 58/0 | 58/0 | 0 | 10/0 | stop pc reached | 9713 |
| memcpy | elf6 | 3 | ones | 58 | 58 | 5 | 58/0 | 58/0 | 5 | 10/0 | stop pc reached | 9455 |
| memcpy | elf6 | 3 | random | 58 | 58 | 5 | 58/0 | 58/0 | 2 | 10/0 | stop pc reached | 10485 |
| memset | elf6 | 0 | trivial | 87 | 88 | 4 | 87/0 | 87/0 | 4 | 20/0 | stop pc reached | 13831 |
| memset | elf6 | 0 | ones | 87 | 88 | 4 | 87/0 | 87/0 | 0 | 20/0 | stop pc reached | 13985 |
| memset | elf6 | 0 | random | 87 | 88 | 4 | 87/0 | 87/0 | 3 | 20/0 | stop pc reached | 13246 |
| memset | elf6 | 1 | trivial | 259 | 260 | 4 | 259/0 | 259/0 | 4 | 63/0 | stop pc reached | 34889 |
| memset | elf6 | 1 | ones | 259 | 260 | 4 | 259/0 | 259/0 | 0 | 63/0 | stop pc reached | 33843 |
| memset | elf6 | 1 | random | 259 | 260 | 4 | 259/0 | 259/0 | 2 | 63/0 | stop pc reached | 33398 |
| memset | elf6 | 2 | trivial | 175 | 176 | 4 | 175/0 | 175/0 | 0 | 42/0 | stop pc reached | 24580 |
| memset | elf6 | 2 | ones | 175 | 176 | 4 | 175/0 | 175/0 | 4 | 42/0 | stop pc reached | 24004 |
| memset | elf6 | 2 | random | 175 | 176 | 4 | 175/0 | 175/0 | 3 | 42/0 | stop pc reached | 23233 |
| memset | elf6 | 3 | trivial | 63 | 64 | 4 | 63/0 | 63/0 | 4 | 14/0 | stop pc reached | 10689 |
| memset | elf6 | 3 | ones | 63 | 64 | 4 | 63/0 | 63/0 | 0 | 14/0 | stop pc reached | 10317 |
| memset | elf6 | 3 | random | 63 | 64 | 4 | 63/0 | 63/0 | 2 | 14/0 | stop pc reached | 10663 |
| update | elf6 | 0 | trivial | 143 | 143 | 6 | 143/0 | 143/0 | 6 | 23/0 | stop pc reached | 28176 |
| update | elf6 | 0 | ones | 143 | 143 | 6 | 143/0 | 143/0 | 0 | 23/0 | stop pc reached | 27114 |
| update | elf6 | 0 | random | 143 | 143 | 6 | 143/0 | 143/0 | 3 | 23/0 | stop pc reached | 26460 |
| update | elf6 | 1 | trivial | 398 | 398 | 6 | 398/0 | 398/0 | 5 | 74/0 | stop pc reached | 72891 |
| update | elf6 | 1 | ones | 398 | 398 | 6 | 398/0 | 398/0 | 1 | 74/0 | stop pc reached | 58461 |
| update | elf6 | 1 | random | 398 | 398 | 6 | 398/0 | 398/0 | 5 | 74/0 | stop pc reached | 70818 |
| update | elf6 | 2 | trivial | 78 | 78 | 6 | 78/0 | 78/0 | 5 | 10/0 | stop pc reached | 16920 |
| update | elf6 | 2 | ones | 78 | 78 | 6 | 78/0 | 78/0 | 1 | 10/0 | stop pc reached | 16991 |
| update | elf6 | 2 | random | 78 | 78 | 6 | 78/0 | 78/0 | 3 | 10/0 | stop pc reached | 16197 |
| update | elf6 | 3 | trivial | 403 | 403 | 6 | 403/0 | 403/0 | 5 | 75/0 | stop pc reached | 77144 |
| update | elf6 | 3 | ones | 403 | 403 | 6 | 403/0 | 403/0 | 1 | 75/0 | stop pc reached | 64516 |
| update | elf6 | 3 | random | 403 | 403 | 6 | 403/0 | 403/0 | 3 | 75/0 | stop pc reached | 73786 |
| update_absorb | elf6 | 0 | trivial | 3000 | 3000 | 1381 | 3000/0 | 3000/0 | 620 | 46/0 | max_steps | 439237 |
| update_absorb | elf6 | 0 | ones | 3000 | 3000 | 1381 | 3000/0 | 3000/0 | 761 | 46/0 | max_steps | 330071 |
| update_absorb | elf6 | 0 | random | 3000 | 3000 | 1381 | 3000/0 | 3000/0 | 683 | 46/0 | max_steps | 246917 |
| update_absorb | elf6 | 1 | trivial | 3000 | 3000 | 1282 | 3000/0 | 3000/0 | 764 | 85/0 | max_steps | 435930 |
| update_absorb | elf6 | 1 | ones | 3000 | 3000 | 1282 | 3000/0 | 3000/0 | 518 | 85/0 | max_steps | 329401 |
| update_absorb | elf6 | 1 | random | 3000 | 3000 | 1282 | 3000/0 | 3000/0 | 616 | 85/0 | max_steps | 255936 |
| update_absorb | elf6 | 2 | trivial | 3000 | 3000 | 1220 | 3000/0 | 3000/0 | 682 | 109/0 | max_steps | 455033 |
| update_absorb | elf6 | 2 | ones | 3000 | 3000 | 1220 | 3000/0 | 3000/0 | 538 | 109/0 | max_steps | 298141 |
| update_absorb | elf6 | 2 | random | 3000 | 3000 | 1220 | 3000/0 | 3000/0 | 622 | 109/0 | max_steps | 266473 |
| update_absorb | elf6 | 3 | trivial | 3000 | 3000 | 1196 | 3000/0 | 3000/0 | 248 | 120/0 | max_steps | 470145 |
| update_absorb | elf6 | 3 | ones | 3000 | 3000 | 1196 | 3000/0 | 3000/0 | 948 | 120/0 | max_steps | 302085 |
| update_absorb | elf6 | 3 | random | 3000 | 3000 | 1196 | 3000/0 | 3000/0 | 586 | 120/0 | max_steps | 271250 |
| wots_leaf | shift8 | 0 | trivial | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 44 | 144/0 | max_steps | 232891 |
| wots_leaf | shift8 | 0 | ones | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 77 | 144/0 | max_steps | 230762 |
| wots_leaf | shift8 | 0 | random | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 57 | 144/0 | max_steps | 228987 |
| wots_leaf | shift8 | 1 | trivial | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 75 | 144/0 | max_steps | 222745 |
| wots_leaf | shift8 | 1 | ones | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 46 | 144/0 | max_steps | 224108 |
| wots_leaf | shift8 | 1 | random | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 68 | 144/0 | max_steps | 224560 |
| wots_leaf | shift8 | 2 | trivial | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 23 | 144/0 | max_steps | 229992 |
| wots_leaf | shift8 | 2 | ones | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 98 | 144/0 | max_steps | 225915 |
| wots_leaf | shift8 | 2 | random | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 66 | 144/0 | max_steps | 226921 |
| wots_leaf | shift8 | 3 | trivial | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 96 | 144/0 | max_steps | 228423 |
| wots_leaf | shift8 | 3 | ones | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 25 | 144/0 | max_steps | 233678 |
| wots_leaf | shift8 | 3 | random | 1000 | 1000 | 121 | 1000/0 | 1000/0 | 62 | 144/0 | max_steps | 228014 |
| xmss_verify | shift8 | 0 | trivial | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 24 | 45/0 | max_steps | 334043 |
| xmss_verify | shift8 | 0 | ones | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 13 | 45/0 | max_steps | 335369 |
| xmss_verify | shift8 | 0 | random | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 21 | 45/0 | max_steps | 331447 |
| xmss_verify | shift8 | 1 | trivial | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 17 | 45/0 | max_steps | 325637 |
| xmss_verify | shift8 | 1 | ones | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 20 | 45/0 | max_steps | 324670 |
| xmss_verify | shift8 | 1 | random | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 16 | 45/0 | max_steps | 321972 |
| xmss_verify | shift8 | 2 | trivial | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 15 | 45/0 | max_steps | 337890 |
| xmss_verify | shift8 | 2 | ones | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 22 | 45/0 | max_steps | 339384 |
| xmss_verify | shift8 | 2 | random | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 14 | 45/0 | max_steps | 333562 |
| xmss_verify | shift8 | 3 | trivial | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 13 | 45/0 | max_steps | 321308 |
| xmss_verify | shift8 | 3 | ones | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 24 | 45/0 | max_steps | 319173 |
| xmss_verify | shift8 | 3 | random | 1000 | 1000 | 37 | 1000/0 | 1000/0 | 20 | 45/0 | max_steps | 316708 |

| quantity | count |
|---|---|
| kraken_steps | 167793 |
| model_steps | 167805 |
| undef_steps | 50928 |
| leaves | 219297 |
| a_eval_pass | 167793 |
| a_runner_pass | 474327 |
| b_pass | 167793 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 29052 |
| c_demonic | 25463 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 167793 |
| mirror_eval_equal | 503379 |
| block_equal | 9744 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 108 |

Layouts:

- finalize: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- keccak_f: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- layer_read: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- memcpy: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- memset: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- update: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- update_absorb: `{"elf_bytes": {"enc_differs_from_elf": 0, "enc_equals_elf": 1035}, "layout": "elf6", "start": "0x2001c8"}`
- wots_leaf: `{"elf_bytes": {"enc_differs_from_elf": 43, "enc_equals_elf": 1776}, "layout": "shift8", "start": "0x2001c8", "wots_leaf_disp32": "movq 64(%rsp), %rax"}`
- xmss_verify: `{"elf_bytes": {"enc_differs_from_elf": 43, "enc_equals_elf": 1776}, "layout": "shift8", "start": "0x2001c8", "wots_leaf_disp32": "movq 64(%rsp), %rax"}`
