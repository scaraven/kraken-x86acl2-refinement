## Forms: 11196 runs, 44 forms

| quantity | count |
|---|---|
| kraken_steps | 114810 |
| model_steps | 114810 |
| undef_steps | 60120 |
| leaves | 266610 |
| a_eval_pass | 114810 |
| a_runner_pass | 335700 |
| b_pass | 114810 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 8730 |
| c_demonic | 32721 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 114810 |
| mirror_eval_equal | 344430 |
| block_equal | 13845 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 11196 |
| bad_runs | 0 |
| encodable_not_true | 0 |
| programs_not_run | 0 |
| forms | 44 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 44 / 44

(form x flag class) cells meeting the same target: 224 / 311 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: stop pc reached: 11196

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w32 r32,r32` | 324 | 3240 | 108 | 3 | 9 | 0 | 1213433 |
| `add a64 w64 r64,imm:int` | 216 | 2160 | 72 | 3 | 6 | 0 | 432553 |
| `add a64 w64 r64,r64` | 324 | 3240 | 108 | 3 | 9 | 0 | 1263068 |
| `and a64 w64 r64,imm:int` | 108 | 1080 | 36 | 3 | 3 | 0 | 193692 |
| `and a64 w64 r64,r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 401510 |
| `and a64 w8 r8,imm:int` | 108 | 1080 | 36 | 3 | 3 | 0 | 196688 |
| `cmovcc a64 w64 r64,r64` | 576 | 5760 | 192 | 3 | 16 | 0 | 1799620 |
| `cmp a64 w32 r32,imm:int` | 252 | 2520 | 84 | 3 | 7 | 0 | 510070 |
| `cmp a64 w64 r64,imm:int` | 216 | 2160 | 72 | 3 | 6 | 0 | 444010 |
| `cmp a64 w64 r64,r64` | 252 | 2520 | 84 | 3 | 7 | 0 | 967201 |
| `cmp a64 w8 m[reg+int],imm:int` | 252 | 2520 | 84 | 3 | 7 | 0 | 517910 |
| `imul a64 w64 r64,r64` | 288 | 2880 | 96 | 3 | 8 | 0 | 914934 |
| `inc a64 w64 r64` | 288 | 2880 | 96 | 3 | 8 | 0 | 1168705 |
| `inc a64 w8 r8` | 288 | 2880 | 96 | 3 | 8 | 0 | 1085497 |
| `jcc a64 w64 label` | 576 | 5760 | 192 | 3 | 16 | 0 | 2346901 |
| `or a64 w32 r32,imm:int` | 72 | 720 | 24 | 3 | 2 | 0 | 130494 |
| `or a64 w32 r32,r32` | 108 | 1080 | 36 | 3 | 3 | 0 | 406957 |
| `or a64 w64 r64,r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 404480 |
| `rol a64 w64 r64,imm8:1` | 576 | 5760 | 192 | 3 | 16 | 0 | 1766689 |
| `rol a64 w64 r64,imm8:int` | 576 | 5760 | 192 | 3 | 16 | 0 | 1713844 |
| `setcc a64 w8 r8` | 576 | 5760 | 192 | 3 | 16 | 0 | 1783505 |
| `shl a64 w32 r32,imm8:int` | 432 | 4320 | 144 | 3 | 12 | 0 | 1355757 |
| `shl a64 w64 r64,cl` | 432 | 4320 | 144 | 3 | 12 | 0 | 1475533 |
| `shl a64 w64 r64,imm8:int` | 432 | 4320 | 144 | 3 | 12 | 0 | 1348889 |
| `shl a64 w8 r8,imm8:int` | 432 | 4320 | 144 | 3 | 12 | 0 | 1421705 |
| `shr a64 w32 r32,imm8:int` | 288 | 2880 | 96 | 3 | 8 | 0 | 921106 |
| `shr a64 w64 r64,cl` | 288 | 2880 | 96 | 3 | 8 | 0 | 937141 |
| `shr a64 w64 r64,imm8:1` | 216 | 2160 | 72 | 3 | 6 | 0 | 794381 |
| `shr a64 w64 r64,imm8:int` | 288 | 2880 | 96 | 3 | 8 | 0 | 948959 |
| `shrd a64 w64 r64,r64,cl` | 432 | 4320 | 144 | 3 | 12 | 0 | 1407406 |
| `sub a64 w64 r64,imm:int` | 216 | 2160 | 72 | 3 | 6 | 0 | 439524 |
| `sub a64 w64 r64,r64` | 252 | 2520 | 84 | 3 | 7 | 0 | 930573 |
| `test a64 w32 r32,r32` | 108 | 1080 | 36 | 3 | 3 | 0 | 407379 |
| `test a64 w64 r64,r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 404815 |
| `test a64 w8 r8,imm:int` | 108 | 1080 | 36 | 3 | 3 | 0 | 194857 |
| `xor a64 w32 r32,r32` | 108 | 1080 | 36 | 3 | 3 | 0 | 407572 |
| `xor a64 w64 m[reg+0],r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 213359 |
| `xor a64 w64 m[reg+int],r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 270608 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 108 | 1080 | 36 | 3 | 3 | 0 | 254614 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 108 | 1080 | 36 | 3 | 3 | 0 | 286417 |
| `xor a64 w64 r64,m[reg+int]` | 108 | 1080 | 36 | 3 | 3 | 0 | 282994 |
| `xor a64 w64 r64,r64` | 108 | 1080 | 36 | 3 | 3 | 0 | 411290 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 108 | 1080 | 36 | 3 | 3 | 0 | 196956 |
| `xor a64 w8 m[reg+int],imm:int` | 108 | 1080 | 36 | 3 | 3 | 0 | 191133 |
Cells below the target only by the number of choice sources: 82; of these, missing exactly `trivial` or exactly `ones`: 78


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
| `imul a64 w64 r64,r64` | C0Z0S0O0 | 587 | 53 | random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S1O0 | 124 | 46 | random |
| `imul a64 w64 r64,r64` | C0Z1S0O0 | 117 | 48 | random |
| `imul a64 w64 r64,r64` | C0Z1S1O0 | 579 | 53 | ones,random |
| `imul a64 w64 r64,r64` | C1Z0S0O1 | 613 | 60 | random,trivial |
| `imul a64 w64 r64,r64` | C1Z0S1O1 | 116 | 43 | random |
| `imul a64 w64 r64,r64` | C1Z1S0O1 | 131 | 52 | random |
| `imul a64 w64 r64,r64` | C1Z1S1O1 | 613 | 60 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O0 | 362 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O1 | 358 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O0 | 359 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O1 | 361 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O0 | 365 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O1 | 355 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O0 | 357 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O1 | 363 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O0 | 363 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O1 | 357 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O0 | 370 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O1 | 350 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O0 | 344 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O1 | 376 | 24 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O0 | 354 | 24 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O1 | 366 | 24 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O0 | 490 | 48 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O1 | 494 | 48 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O0 | 385 | 40 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O1 | 389 | 40 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O0 | 387 | 37 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O1 | 381 | 37 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O0 | 359 | 33 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O1 | 352 | 33 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O0 | 397 | 49 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O1 | 437 | 49 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O0 | 120 | 27 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O1 | 129 | 27 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S0O1 | 296 | 25 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S1O0 | 269 | 22 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S0O1 | 186 | 15 | ones,random |
| `shl a64 w64 r64,cl` | C1Z0S0O0 | 199 | 18 | random,trivial |
| `shl a64 w64 r64,cl` | C1Z0S1O1 | 294 | 24 | ones,random |
| `shl a64 w64 r64,cl` | C1Z1S0O0 | 52 | 4 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O0 | 526 | 48 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O1 | 515 | 48 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O0 | 374 | 34 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O1 | 376 | 34 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O0 | 388 | 34 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O1 | 371 | 34 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O0 | 390 | 39 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O1 | 387 | 39 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O0 | 433 | 50 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O1 | 434 | 50 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O0 | 59 | 21 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O1 | 67 | 21 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O0 | 274 | 26 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O1 | 284 | 26 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O0 | 407 | 45 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O1 | 391 | 45 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O0 | 413 | 46 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O1 | 391 | 46 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O0 | 312 | 26 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O1 | 312 | 26 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O0 | 402 | 43 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O1 | 393 | 43 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O0 | 376 | 39 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O1 | 365 | 39 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O0 | 365 | 28 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O1 | 367 | 28 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O0 | 381 | 28 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O1 | 354 | 28 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O0 | 361 | 27 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O1 | 368 | 27 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O0 | 338 | 24 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O1 | 346 | 24 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 241 | 19 | ones,random |
| `shr a64 w64 r64,cl` | C1Z1S0O1 | 169 | 14 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O0 | 372 | 35 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O1 | 387 | 35 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O0 | 400 | 42 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O1 | 404 | 42 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O0 | 384 | 40 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O1 | 393 | 40 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O0 | 270 | 24 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O1 | 270 | 24 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O1 | 181 | 17 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O0 | 126 | 9 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 15 | 2 | ones,random |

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
