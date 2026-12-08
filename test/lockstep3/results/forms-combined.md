## Forms: 14428 runs, 90 forms

| quantity | count |
|---|---|
| kraken_steps | 150234 |
| model_steps | 150324 |
| undef_steps | 70314 |
| leaves | 322458 |
| a_eval_pass | 150234 |
| a_runner_pass | 432657 |
| b_pass | 150234 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 18045 |
| c_demonic | 38099 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 150234 |
| mirror_eval_equal | 450702 |
| block_equal | 19653 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 14424 |
| programs_not_run | 4 |
| forms | 90 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 89 / 90

(form x flag class) cells meeting the same target: 271 / 361 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: kraken step1 false (a failure leaf is reachable): 3, stop pc reached: 14421

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w32 r32,r32` | 360 | 3600 | 120 | 3 | 9 | 0 | 1327775 |
| `add a64 w64 r64,imm:int` | 252 | 2520 | 84 | 3 | 7 | 0 | 508556 |
| `add a64 w64 r64,r64` | 360 | 3600 | 120 | 3 | 9 | 0 | 1378030 |
| `and a64 w64 r64,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 260319 |
| `and a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 495893 |
| `and a64 w8 r8,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 266852 |
| `call a64 w64 m[rip+got-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 256174 |
| `call a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 210560 |
| `call a64 w64 rel:label-after` | 36 | 360 | 12 | 3 | 0 | 0 | 203834 |
| `cmovcc a64 w64 r64,r64` | 612 | 6120 | 204 | 3 | 16 | 0 | 1934351 |
| `cmp a64 w32 r32,imm:int` | 288 | 2880 | 96 | 3 | 7 | 0 | 586903 |
| `cmp a64 w64 r64,imm:int` | 252 | 2520 | 84 | 3 | 7 | 0 | 519032 |
| `cmp a64 w64 r64,r64` | 288 | 2880 | 96 | 3 | 7 | 0 | 1085722 |
| `cmp a64 w8 m[reg+int],imm:int` | 288 | 2880 | 96 | 3 | 7 | 0 | 592808 |
| `imul a64 w64 r64,r64` | 324 | 3240 | 108 | 3 | 8 | 0 | 1031151 |
| `inc a64 w64 r64` | 324 | 3240 | 108 | 3 | 8 | 0 | 1252164 |
| `inc a64 w8 r8` | 324 | 3240 | 108 | 3 | 8 | 0 | 1172276 |
| `jcc a64 w64 label` | 612 | 6120 | 204 | 3 | 16 | 0 | 2527526 |
| `jmp a64 w64 rel:label-after` | 36 | 360 | 12 | 3 | 0 | 0 | 106225 |
| `lea a64 w32 r32,m[reg+idx*2+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 143409 |
| `lea a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 145166 |
| `lea a64 w64 r64,m[reg+idx*1+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 135070 |
| `lea a64 w64 r64,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 125613 |
| `lea a64 w64 r64,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 124177 |
| `lea a64 w64 r64,m[rip+label-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 151656 |
| `mov a64 w16 m[reg+int],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 101787 |
| `mov a64 w16 m[reg+int],r16` | 36 | 360 | 12 | 3 | 0 | 0 | 151785 |
| `mov a64 w32 m[reg+0],r32` | 36 | 360 | 12 | 3 | 0 | 0 | 120259 |
| `mov a64 w32 m[reg+int],r32` | 36 | 360 | 12 | 3 | 0 | 0 | 95124 |
| `mov a64 w32 r32,imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 138499 |
| `mov a64 w32 r32,m[reg+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 139586 |
| `mov a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 133850 |
| `mov a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 0 | 0 | 131966 |
| `mov a64 w64 m[reg+0],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 89897 |
| `mov a64 w64 m[reg+idx*1+0],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 83276 |
| `mov a64 w64 m[reg+idx*1+int],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 149854 |
| `mov a64 w64 m[reg+int],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 153135 |
| `mov a64 w64 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 138886 |
| `mov a64 w64 m[reg+int],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 99665 |
| `mov a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 133113 |
| `mov a64 w64 r64,m[reg+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 149885 |
| `mov a64 w64 r64,m[reg+idx*1+0]` | 36 | 330 | 11 | 3 | 0 | 0 | 131326 |
| `mov a64 w64 r64,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 149726 |
| `mov a64 w64 r64,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 113795 |
| `mov a64 w64 r64,m[rip+got-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 112953 |
| `mov a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 0 | 0 | 157052 |
| `mov a64 w8 m[reg+0],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 151257 |
| `mov a64 w8 m[reg+0],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 146433 |
| `mov a64 w8 m[reg+0],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 135222 |
| `mov a64 w8 m[reg+idx*1+0],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 146178 |
| `mov a64 w8 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 115415 |
| `mov a64 w8 m[reg+int],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 117604 |
| `movzx16 a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 147766 |
| `movzx8 a64 w32 r32,m[reg+idx*1+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 99566 |
| `movzx8 a64 w32 r32,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 148729 |
| `movzx8 a64 w32 r32,r8` | 36 | 360 | 12 | 3 | 0 | 0 | 89554 |
| `nopalign a64 w64 16,none` | 24 | 240 | 8 | 3 | 0 | 0 | 580290 |
| `not a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 111276 |
| `or a64 w32 r32,imm:int` | 108 | 1080 | 36 | 3 | 2 | 0 | 202566 |
| `or a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 493373 |
| `or a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 508054 |
| `pop a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 92523 |
| `push a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 72629 |
| `ret a64 w64 ` | 36 | 360 | 12 | 3 | 0 | 0 | 91072 |
| `rol a64 w64 r64,imm8:1` | 612 | 6120 | 204 | 3 | 16 | 0 | 1918229 |
| `rol a64 w64 r64,imm8:int` | 612 | 6120 | 204 | 3 | 16 | 0 | 1819814 |
| `setcc a64 w8 r8` | 612 | 6120 | 204 | 3 | 16 | 0 | 1927798 |
| `shl a64 w32 r32,imm8:int` | 468 | 4680 | 156 | 3 | 12 | 0 | 1461014 |
| `shl a64 w64 r64,cl` | 468 | 4680 | 156 | 3 | 12 | 0 | 1586099 |
| `shl a64 w64 r64,imm8:int` | 468 | 4680 | 156 | 3 | 12 | 0 | 1460995 |
| `shl a64 w8 r8,imm8:int` | 468 | 4680 | 156 | 3 | 12 | 0 | 1519956 |
| `shr a64 w32 r32,imm8:int` | 324 | 3240 | 108 | 3 | 8 | 0 | 1030533 |
| `shr a64 w64 r64,cl` | 324 | 3240 | 108 | 3 | 9 | 0 | 1055218 |
| `shr a64 w64 r64,imm8:1` | 252 | 2520 | 84 | 3 | 6 | 0 | 921499 |
| `shr a64 w64 r64,imm8:int` | 324 | 3240 | 108 | 3 | 8 | 0 | 1066390 |
| `shrd a64 w64 r64,r64,cl` | 468 | 4680 | 156 | 3 | 12 | 0 | 1477429 |
| `sub a64 w64 r64,imm:int` | 252 | 2520 | 84 | 3 | 7 | 0 | 516922 |
| `sub a64 w64 r64,r64` | 288 | 2880 | 96 | 3 | 7 | 0 | 1040902 |
| `test a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 506462 |
| `test a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 511605 |
| `test a64 w8 r8,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 262536 |
| `xor a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 542357 |
| `xor a64 w64 m[reg+0],r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 313643 |
| `xor a64 w64 m[reg+int],r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 340748 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 144 | 1440 | 48 | 3 | 3 | 0 | 346488 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 144 | 1440 | 48 | 3 | 3 | 0 | 387296 |
| `xor a64 w64 r64,m[reg+int]` | 144 | 1440 | 48 | 3 | 3 | 0 | 350722 |
| `xor a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 530932 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 263795 |
| `xor a64 w8 m[reg+int],imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 287726 |

### Generated programs not run

- `nopalign a64 w64 16,none`: 4 x host: an instruction of size 0 (issue I-2)
Cells below the target only by the number of choice sources: 81; of these, missing exactly `trivial` or exactly `ones`: 77


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
| `add a64 w64 r64,imm:int` | C1Z0S0O1 | 3 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S1O1 | 6 | 2 | ones,random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S0O0 | 632 | 65 | random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S1O0 | 131 | 50 | random |
| `imul a64 w64 r64,r64` | C0Z1S0O0 | 129 | 57 | random |
| `imul a64 w64 r64,r64` | C0Z1S1O0 | 626 | 65 | ones,random |
| `imul a64 w64 r64,r64` | C1Z0S0O1 | 714 | 72 | random,trivial |
| `imul a64 w64 r64,r64` | C1Z0S1O1 | 135 | 52 | random |
| `imul a64 w64 r64,r64` | C1Z1S0O1 | 155 | 64 | random |
| `imul a64 w64 r64,r64` | C1Z1S1O1 | 718 | 72 | ones,random |
| `nopalign a64 w64 16,none` | - | 240 | 8 | ones,random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O0 | 366 | 25 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O1 | 363 | 25 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O0 | 392 | 28 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O1 | 397 | 28 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O0 | 390 | 26 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O1 | 384 | 26 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O0 | 397 | 29 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O1 | 407 | 29 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O0 | 371 | 25 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O1 | 370 | 25 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O0 | 392 | 28 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O1 | 379 | 28 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O0 | 346 | 26 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O1 | 380 | 26 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O0 | 388 | 29 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O1 | 398 | 29 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O0 | 535 | 59 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O1 | 536 | 59 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O0 | 414 | 51 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O1 | 420 | 51 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O0 | 422 | 49 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O1 | 430 | 49 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O0 | 378 | 42 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O1 | 372 | 42 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O0 | 436 | 61 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O1 | 485 | 61 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O0 | 122 | 28 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O1 | 130 | 28 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S0O1 | 342 | 34 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S1O0 | 296 | 30 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S0O1 | 218 | 22 | ones,random |
| `shl a64 w64 r64,cl` | C1Z0S1O1 | 334 | 34 | ones,random |
| `shl a64 w64 r64,cl` | C1Z1S0O0 | 58 | 6 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O0 | 594 | 60 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O1 | 582 | 60 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O0 | 391 | 39 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O1 | 398 | 39 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O0 | 432 | 46 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O1 | 414 | 46 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O0 | 397 | 44 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O1 | 395 | 44 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O0 | 480 | 62 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O1 | 471 | 62 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O0 | 59 | 21 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O1 | 67 | 21 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O0 | 296 | 36 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O1 | 307 | 36 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O0 | 427 | 54 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O1 | 410 | 54 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O0 | 464 | 58 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O1 | 445 | 58 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O0 | 325 | 32 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O1 | 323 | 32 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O0 | 465 | 55 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O1 | 459 | 55 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O0 | 384 | 44 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O1 | 375 | 44 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O0 | 404 | 38 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O1 | 421 | 38 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O0 | 452 | 40 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O1 | 418 | 40 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O0 | 428 | 39 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O1 | 427 | 39 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O0 | 341 | 26 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O1 | 349 | 26 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 282 | 26 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S1O1 | 30 | 1 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S0O1 | 175 | 15 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O0 | 408 | 45 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O1 | 420 | 45 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O0 | 494 | 54 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O1 | 487 | 54 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O0 | 439 | 52 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O1 | 446 | 52 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O0 | 274 | 26 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O1 | 272 | 26 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O1 | 183 | 19 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 45 | 3 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |

### Directed runs: steps of the form in the run's target class

| form | in target | steps | % |
|---|---|---|---|
| `add a64 w32 r32,r32` | 2715 | 3240 | 83 |
| `add a64 w64 r64,imm:int` | 2100 | 2160 | 97 |
| `add a64 w64 r64,r64` | 2691 | 3240 | 83 |
| `and a64 w64 r64,imm:int` | 1077 | 1080 | 99 |
| `and a64 w64 r64,r64` | 1050 | 1080 | 97 |
| `and a64 w8 r8,imm:int` | 1080 | 1080 | 100 |
| `cmovcc a64 w64 r64,r64` | 5760 | 5760 | 100 |
| `cmp a64 w32 r32,imm:int` | 2520 | 2520 | 100 |
| `cmp a64 w64 r64,imm:int` | 2121 | 2160 | 98 |
| `cmp a64 w64 r64,r64` | 2094 | 2520 | 83 |
| `cmp a64 w8 m[reg+int],imm:int` | 2520 | 2520 | 100 |
| `imul a64 w64 r64,r64` | 719 | 2880 | 24 |
| `inc a64 w64 r64` | 2880 | 2880 | 100 |
| `inc a64 w8 r8` | 2880 | 2880 | 100 |
| `jcc a64 w64 label` | 5760 | 5760 | 100 |
| `or a64 w32 r32,imm:int` | 720 | 720 | 100 |
| `or a64 w32 r32,r32` | 1065 | 1080 | 98 |
| `or a64 w64 r64,r64` | 1044 | 1080 | 96 |
| `rol a64 w64 r64,imm8:1` | 5760 | 5760 | 100 |
| `rol a64 w64 r64,imm8:int` | 2864 | 5760 | 49 |
| `setcc a64 w8 r8` | 5760 | 5760 | 100 |
| `shl a64 w32 r32,imm8:int` | 1915 | 4320 | 44 |
| `shl a64 w64 r64,cl` | 1995 | 4320 | 46 |
| `shl a64 w64 r64,imm8:int` | 1832 | 4320 | 42 |
| `shl a64 w8 r8,imm8:int` | 1989 | 4320 | 46 |
| `shr a64 w32 r32,imm8:int` | 1434 | 2880 | 49 |
| `shr a64 w64 r64,cl` | 1803 | 2880 | 62 |
| `shr a64 w64 r64,imm8:1` | 2160 | 2160 | 100 |
| `shr a64 w64 r64,imm8:int` | 1351 | 2880 | 46 |
| `shrd a64 w64 r64,r64,cl` | 1929 | 4320 | 44 |
| `sub a64 w64 r64,imm:int` | 2118 | 2160 | 98 |
| `sub a64 w64 r64,r64` | 2088 | 2520 | 82 |
| `test a64 w32 r32,r32` | 1035 | 1080 | 95 |
| `test a64 w64 r64,r64` | 1032 | 1080 | 95 |
| `test a64 w8 r8,imm:int` | 1080 | 1080 | 100 |
| `xor a64 w32 r32,r32` | 969 | 1080 | 89 |
| `xor a64 w64 m[reg+0],r64` | 1080 | 1080 | 100 |
| `xor a64 w64 m[reg+int],r64` | 1080 | 1080 | 100 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 1080 | 1080 | 100 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 1080 | 1080 | 100 |
| `xor a64 w64 r64,m[reg+int]` | 1080 | 1080 | 100 |
| `xor a64 w64 r64,r64` | 963 | 1080 | 89 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 1080 | 1080 | 100 |
| `xor a64 w8 m[reg+int],imm:int` | 1080 | 1080 | 100 |

### Forms below the coverage target

- `nopalign a64 w64 16,none`: 240 steps, 8 states, stops {'stop pc reached': 24}
