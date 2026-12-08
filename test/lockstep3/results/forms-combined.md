## Forms: 16138 runs, 90 forms

| quantity | count |
|---|---|
| kraken_steps | 167334 |
| model_steps | 167424 |
| undef_steps | 77424 |
| leaves | 357468 |
| a_eval_pass | 167334 |
| a_runner_pass | 483957 |
| b_pass | 167334 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 18045 |
| c_demonic | 42144 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 167334 |
| mirror_eval_equal | 502002 |
| block_equal | 21687 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 16134 |
| bad_runs | 0 |
| encodable_not_true | 0 |
| programs_not_run | 4 |
| forms | 90 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 89 / 90

(form x flag class) cells meeting the same target: 292 / 376 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: kraken step1 false (a failure leaf is reachable): 3, stop pc reached: 16131

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w32 r32,r32` | 360 | 3600 | 120 | 3 | 9 | 0 | 1295079 |
| `add a64 w64 r64,imm:int` | 342 | 3420 | 114 | 3 | 7 | 0 | 708201 |
| `add a64 w64 r64,r64` | 360 | 3600 | 120 | 3 | 9 | 0 | 1336027 |
| `and a64 w64 r64,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 265367 |
| `and a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 505452 |
| `and a64 w8 r8,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 264980 |
| `call a64 w64 m[rip+got-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 164438 |
| `call a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 122869 |
| `call a64 w64 rel:label-after` | 36 | 360 | 12 | 3 | 0 | 0 | 128005 |
| `cmovcc a64 w64 r64,r64` | 612 | 6120 | 204 | 3 | 16 | 0 | 1877333 |
| `cmp a64 w32 r32,imm:int` | 288 | 2880 | 96 | 3 | 7 | 0 | 587141 |
| `cmp a64 w64 r64,imm:int` | 342 | 3420 | 114 | 3 | 7 | 0 | 718751 |
| `cmp a64 w64 r64,r64` | 288 | 2880 | 96 | 3 | 7 | 0 | 1044064 |
| `cmp a64 w8 m[reg+int],imm:int` | 288 | 2880 | 96 | 3 | 7 | 0 | 594304 |
| `imul a64 w64 r64,r64` | 324 | 3240 | 108 | 3 | 8 | 0 | 1028908 |
| `inc a64 w64 r64` | 324 | 3240 | 108 | 3 | 8 | 0 | 1244583 |
| `inc a64 w8 r8` | 324 | 3240 | 108 | 3 | 8 | 0 | 1157746 |
| `jcc a64 w64 label` | 612 | 6120 | 204 | 3 | 16 | 0 | 2444111 |
| `jmp a64 w64 rel:label-after` | 36 | 360 | 12 | 3 | 0 | 0 | 60669 |
| `lea a64 w32 r32,m[reg+idx*2+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 73314 |
| `lea a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 81815 |
| `lea a64 w64 r64,m[reg+idx*1+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 77331 |
| `lea a64 w64 r64,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 74131 |
| `lea a64 w64 r64,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 112633 |
| `lea a64 w64 r64,m[rip+label-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 72854 |
| `mov a64 w16 m[reg+int],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 78270 |
| `mov a64 w16 m[reg+int],r16` | 36 | 360 | 12 | 3 | 0 | 0 | 76954 |
| `mov a64 w32 m[reg+0],r32` | 36 | 360 | 12 | 3 | 0 | 0 | 73787 |
| `mov a64 w32 m[reg+int],r32` | 36 | 360 | 12 | 3 | 0 | 0 | 74053 |
| `mov a64 w32 r32,imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 74898 |
| `mov a64 w32 r32,m[reg+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 74770 |
| `mov a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 76597 |
| `mov a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 0 | 0 | 76390 |
| `mov a64 w64 m[reg+0],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 84839 |
| `mov a64 w64 m[reg+idx*1+0],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 76938 |
| `mov a64 w64 m[reg+idx*1+int],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 77261 |
| `mov a64 w64 m[reg+int],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 76263 |
| `mov a64 w64 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 72975 |
| `mov a64 w64 m[reg+int],r64` | 36 | 360 | 12 | 3 | 0 | 0 | 80923 |
| `mov a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 74969 |
| `mov a64 w64 r64,m[reg+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 110329 |
| `mov a64 w64 r64,m[reg+idx*1+0]` | 36 | 330 | 11 | 3 | 0 | 0 | 70023 |
| `mov a64 w64 r64,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 75751 |
| `mov a64 w64 r64,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 75332 |
| `mov a64 w64 r64,m[rip+got-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 79911 |
| `mov a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 0 | 0 | 74979 |
| `mov a64 w8 m[reg+0],imm:0` | 36 | 360 | 12 | 3 | 0 | 0 | 77307 |
| `mov a64 w8 m[reg+0],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 78864 |
| `mov a64 w8 m[reg+0],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 77383 |
| `mov a64 w8 m[reg+idx*1+0],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 75666 |
| `mov a64 w8 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 0 | 0 | 77093 |
| `mov a64 w8 m[reg+int],r8` | 36 | 360 | 12 | 3 | 0 | 0 | 80686 |
| `movzx16 a64 w32 r32,m[reg+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 101276 |
| `movzx8 a64 w32 r32,m[reg+idx*1+0]` | 36 | 360 | 12 | 3 | 0 | 0 | 75913 |
| `movzx8 a64 w32 r32,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 0 | 0 | 77459 |
| `movzx8 a64 w32 r32,r8` | 36 | 360 | 12 | 3 | 0 | 0 | 74660 |
| `nopalign a64 w64 16,none` | 24 | 240 | 8 | 3 | 0 | 0 | 428356 |
| `not a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 76273 |
| `or a64 w32 r32,imm:int` | 108 | 1080 | 36 | 3 | 2 | 0 | 196058 |
| `or a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 471264 |
| `or a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 468397 |
| `pop a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 81497 |
| `push a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 71756 |
| `ret a64 w64 ` | 36 | 360 | 12 | 3 | 0 | 0 | 66083 |
| `rol a64 w64 r64,imm8:1` | 612 | 6120 | 204 | 3 | 16 | 0 | 1838116 |
| `rol a64 w64 r64,imm8:int` | 612 | 6120 | 204 | 3 | 16 | 0 | 1781046 |
| `setcc a64 w8 r8` | 612 | 6120 | 204 | 3 | 16 | 0 | 1863408 |
| `shl a64 w32 r32,imm8:int` | 468 | 4680 | 156 | 3 | 12 | 0 | 1420507 |
| `shl a64 w64 r64,cl` | 792 | 7920 | 264 | 3 | 16 | 0 | 2377499 |
| `shl a64 w64 r64,imm8:int` | 648 | 6480 | 216 | 3 | 12 | 0 | 1841706 |
| `shl a64 w8 r8,imm8:int` | 468 | 4680 | 156 | 3 | 12 | 0 | 1487176 |
| `shr a64 w32 r32,imm8:int` | 324 | 3240 | 108 | 3 | 8 | 0 | 987832 |
| `shr a64 w64 r64,cl` | 936 | 9360 | 312 | 3 | 16 | 0 | 2726535 |
| `shr a64 w64 r64,imm8:1` | 252 | 2520 | 84 | 3 | 6 | 0 | 862530 |
| `shr a64 w64 r64,imm8:int` | 324 | 3240 | 108 | 3 | 8 | 0 | 1014034 |
| `shrd a64 w64 r64,r64,cl` | 792 | 7920 | 264 | 3 | 16 | 0 | 2400265 |
| `sub a64 w64 r64,imm:int` | 342 | 3420 | 114 | 3 | 7 | 0 | 709183 |
| `sub a64 w64 r64,r64` | 288 | 2880 | 96 | 3 | 7 | 0 | 1006584 |
| `test a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 475475 |
| `test a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 473452 |
| `test a64 w8 r8,imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 262961 |
| `xor a64 w32 r32,r32` | 144 | 1440 | 48 | 3 | 3 | 0 | 475462 |
| `xor a64 w64 m[reg+0],r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 286825 |
| `xor a64 w64 m[reg+int],r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 339445 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 144 | 1440 | 48 | 3 | 3 | 0 | 320858 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 144 | 1440 | 48 | 3 | 3 | 0 | 352893 |
| `xor a64 w64 r64,m[reg+int]` | 144 | 1440 | 48 | 3 | 3 | 0 | 354158 |
| `xor a64 w64 r64,r64` | 144 | 1440 | 48 | 3 | 3 | 0 | 479292 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 264873 |
| `xor a64 w8 m[reg+int],imm:int` | 144 | 1440 | 48 | 3 | 3 | 0 | 258035 |

### Generated programs not run

- `nopalign a64 w64 16,none`: 4 x host: an instruction of size 0 (issue I-2)
Cells below the target only by the number of choice sources: 83; of these, missing exactly `trivial` or exactly `ones`: 79


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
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
| `shl a64 w64 r64,imm8:int` | C1Z1S0O0 | 949 | 81 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O1 | 977 | 81 | ones,random |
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
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 592 | 74 | ones,random |
| `shr a64 w64 r64,cl` | C1Z1S0O1 | 183 | 20 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O0 | 408 | 45 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O1 | 420 | 45 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O0 | 494 | 54 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O1 | 487 | 54 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O0 | 439 | 52 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O1 | 446 | 52 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O0 | 274 | 26 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O1 | 272 | 26 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O1 | 248 | 46 | ones,random |

### Directed runs: steps of the form in the run's target class

| form | in target | steps | % |
|---|---|---|---|
| `add a64 w32 r32,r32` | 2715 | 3240 | 83 |
| `add a64 w64 r64,imm:int` | 3000 | 3060 | 98 |
| `add a64 w64 r64,r64` | 2691 | 3240 | 83 |
| `and a64 w64 r64,imm:int` | 1077 | 1080 | 99 |
| `and a64 w64 r64,r64` | 1050 | 1080 | 97 |
| `and a64 w8 r8,imm:int` | 1080 | 1080 | 100 |
| `cmovcc a64 w64 r64,r64` | 5760 | 5760 | 100 |
| `cmp a64 w32 r32,imm:int` | 2520 | 2520 | 100 |
| `cmp a64 w64 r64,imm:int` | 3018 | 3060 | 98 |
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
| `shl a64 w64 r64,cl` | 4135 | 7560 | 54 |
| `shl a64 w64 r64,imm8:int` | 2736 | 6120 | 44 |
| `shl a64 w8 r8,imm8:int` | 1989 | 4320 | 46 |
| `shr a64 w32 r32,imm8:int` | 1434 | 2880 | 49 |
| `shr a64 w64 r64,cl` | 5613 | 9000 | 62 |
| `shr a64 w64 r64,imm8:1` | 2160 | 2160 | 100 |
| `shr a64 w64 r64,imm8:int` | 1351 | 2880 | 46 |
| `shrd a64 w64 r64,r64,cl` | 4118 | 7560 | 54 |
| `sub a64 w64 r64,imm:int` | 3018 | 3060 | 98 |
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

### Condition codes of the flag readers (cccount.py)

| form | cc | steps | start states | taken | not taken | depends on PF |
|---|---|---|---|---|---|---|
| `cmovcc a64 w64 r64,r64` | a | 375 | 95 | 108 | 267 | 0 |
| `cmovcc a64 w64 r64,r64` | ae | 360 | 95 | 165 | 195 | 0 |
| `cmovcc a64 w64 r64,r64` | b | 375 | 96 | 183 | 192 | 0 |
| `cmovcc a64 w64 r64,r64` | be | 426 | 105 | 300 | 126 | 0 |
| `cmovcc a64 w64 r64,r64` | e | 387 | 95 | 198 | 189 | 0 |
| `cmovcc a64 w64 r64,r64` | g | 390 | 103 | 102 | 288 | 0 |
| `cmovcc a64 w64 r64,r64` | ge | 441 | 110 | 198 | 243 | 0 |
| `cmovcc a64 w64 r64,r64` | l | 387 | 95 | 198 | 189 | 0 |
| `cmovcc a64 w64 r64,r64` | le | 375 | 97 | 300 | 75 | 0 |
| `cmovcc a64 w64 r64,r64` | ne | 381 | 104 | 168 | 213 | 0 |
| `cmovcc a64 w64 r64,r64` | no | 402 | 100 | 177 | 225 | 0 |
| `cmovcc a64 w64 r64,r64` | np | 393 | 100 | 0 | 0 | 393 |
| `cmovcc a64 w64 r64,r64` | ns | 372 | 89 | 207 | 165 | 0 |
| `cmovcc a64 w64 r64,r64` | o | 351 | 93 | 144 | 207 | 0 |
| `cmovcc a64 w64 r64,r64` | p | 363 | 94 | 0 | 0 | 363 |
| `cmovcc a64 w64 r64,r64` | s | 342 | 88 | 198 | 144 | 0 |
| `jcc a64 w64 label` | a | 414 | 102 | 93 | 321 | 0 |
| `jcc a64 w64 label` | ae | 363 | 94 | 201 | 162 | 0 |
| `jcc a64 w64 label` | b | 372 | 92 | 237 | 135 | 0 |
| `jcc a64 w64 label` | be | 390 | 92 | 282 | 108 | 0 |
| `jcc a64 w64 label` | e | 327 | 89 | 156 | 171 | 0 |
| `jcc a64 w64 label` | g | 396 | 98 | 93 | 303 | 0 |
| `jcc a64 w64 label` | ge | 342 | 86 | 159 | 183 | 0 |
| `jcc a64 w64 label` | l | 408 | 98 | 207 | 201 | 0 |
| `jcc a64 w64 label` | le | 360 | 95 | 273 | 87 | 0 |
| `jcc a64 w64 label` | ne | 429 | 111 | 216 | 213 | 0 |
| `jcc a64 w64 label` | no | 372 | 103 | 198 | 174 | 0 |
| `jcc a64 w64 label` | np | 429 | 106 | 0 | 0 | 429 |
| `jcc a64 w64 label` | ns | 378 | 100 | 204 | 174 | 0 |
| `jcc a64 w64 label` | o | 357 | 91 | 192 | 165 | 0 |
| `jcc a64 w64 label` | p | 378 | 91 | 0 | 0 | 378 |
| `jcc a64 w64 label` | s | 405 | 107 | 201 | 204 | 0 |
| `setcc a64 w8 r8` | a | 405 | 104 | 105 | 300 | 0 |
| `setcc a64 w8 r8` | ae | 429 | 108 | 216 | 213 | 0 |
| `setcc a64 w8 r8` | b | 366 | 95 | 201 | 165 | 0 |
| `setcc a64 w8 r8` | be | 396 | 95 | 297 | 99 | 0 |
| `setcc a64 w8 r8` | e | 378 | 96 | 177 | 201 | 0 |
| `setcc a64 w8 r8` | g | 387 | 98 | 123 | 264 | 0 |
| `setcc a64 w8 r8` | ge | 357 | 99 | 159 | 198 | 0 |
| `setcc a64 w8 r8` | l | 330 | 89 | 156 | 174 | 0 |
| `setcc a64 w8 r8` | le | 411 | 104 | 294 | 117 | 0 |
| `setcc a64 w8 r8` | ne | 387 | 98 | 171 | 216 | 0 |
| `setcc a64 w8 r8` | no | 372 | 101 | 171 | 201 | 0 |
| `setcc a64 w8 r8` | np | 354 | 89 | 0 | 0 | 354 |
| `setcc a64 w8 r8` | ns | 282 | 78 | 147 | 135 | 0 |
| `setcc a64 w8 r8` | o | 450 | 108 | 237 | 213 | 0 |
| `setcc a64 w8 r8` | p | 435 | 105 | 0 | 0 | 435 |
| `setcc a64 w8 r8` | s | 381 | 100 | 189 | 192 | 0 |
