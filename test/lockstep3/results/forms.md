## Forms: 3232 runs, 90 forms

| quantity | count |
|---|---|
| kraken_steps | 35424 |
| model_steps | 35514 |
| undef_steps | 10194 |
| leaves | 55848 |
| a_eval_pass | 35424 |
| a_runner_pass | 96957 |
| b_pass | 35424 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 9315 |
| c_demonic | 5378 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 35424 |
| mirror_eval_equal | 106272 |
| block_equal | 5808 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 3228 |
| programs_not_run | 4 |
| forms | 90 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 89 / 90

(form x flag class) cells meeting the same target: 88 / 316 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: kraken step1 false (a failure leaf is reachable): 3, stop pc reached: 3225

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 6 | 0 | 114342 |
| `add a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 6 | 0 | 76003 |
| `add a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 6 | 0 | 114962 |
| `and a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 3 | 0 | 66627 |
| `and a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 3 | 0 | 94383 |
| `and a64 w8 r8,imm:int` | 36 | 360 | 12 | 3 | 3 | 0 | 70164 |
| `call a64 w64 m[rip+got-after]` | 36 | 360 | 12 | 3 | 0 | 0 | 256174 |
| `call a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 210560 |
| `call a64 w64 rel:label-after` | 36 | 360 | 12 | 3 | 0 | 0 | 203834 |
| `cmovcc a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 9 | 0 | 134731 |
| `cmp a64 w32 r32,imm:int` | 36 | 360 | 12 | 3 | 7 | 0 | 76833 |
| `cmp a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 5 | 0 | 75022 |
| `cmp a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 7 | 0 | 118521 |
| `cmp a64 w8 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 6 | 0 | 74898 |
| `imul a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 8 | 0 | 116217 |
| `inc a64 w64 r64` | 36 | 360 | 12 | 3 | 6 | 0 | 83459 |
| `inc a64 w8 r8` | 36 | 360 | 12 | 3 | 8 | 0 | 86779 |
| `jcc a64 w64 label` | 36 | 360 | 12 | 3 | 8 | 0 | 180625 |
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
| `or a64 w32 r32,imm:int` | 36 | 360 | 12 | 3 | 2 | 0 | 72072 |
| `or a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 2 | 0 | 86416 |
| `or a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 3 | 0 | 103574 |
| `pop a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 92523 |
| `push a64 w64 r64` | 36 | 360 | 12 | 3 | 0 | 0 | 72629 |
| `ret a64 w64 ` | 36 | 360 | 12 | 3 | 0 | 0 | 91072 |
| `rol a64 w64 r64,imm8:1` | 36 | 360 | 12 | 3 | 16 | 0 | 151540 |
| `rol a64 w64 r64,imm8:int` | 36 | 360 | 12 | 3 | 16 | 0 | 105970 |
| `setcc a64 w8 r8` | 36 | 360 | 12 | 3 | 9 | 0 | 144293 |
| `shl a64 w32 r32,imm8:int` | 36 | 360 | 12 | 3 | 12 | 0 | 105257 |
| `shl a64 w64 r64,cl` | 36 | 360 | 12 | 3 | 12 | 0 | 110566 |
| `shl a64 w64 r64,imm8:int` | 36 | 360 | 12 | 3 | 10 | 0 | 112106 |
| `shl a64 w8 r8,imm8:int` | 36 | 360 | 12 | 3 | 12 | 0 | 98251 |
| `shr a64 w32 r32,imm8:int` | 36 | 360 | 12 | 3 | 8 | 0 | 109427 |
| `shr a64 w64 r64,cl` | 36 | 360 | 12 | 3 | 9 | 0 | 118077 |
| `shr a64 w64 r64,imm8:1` | 36 | 360 | 12 | 3 | 5 | 0 | 127118 |
| `shr a64 w64 r64,imm8:int` | 36 | 360 | 12 | 3 | 8 | 0 | 117431 |
| `shrd a64 w64 r64,r64,cl` | 36 | 360 | 12 | 3 | 12 | 0 | 70023 |
| `sub a64 w64 r64,imm:int` | 36 | 360 | 12 | 3 | 5 | 0 | 77398 |
| `sub a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 7 | 0 | 110329 |
| `test a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 3 | 0 | 99083 |
| `test a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 3 | 0 | 106790 |
| `test a64 w8 r8,imm:int` | 36 | 360 | 12 | 3 | 3 | 0 | 67679 |
| `xor a64 w32 r32,r32` | 36 | 360 | 12 | 3 | 3 | 0 | 134785 |
| `xor a64 w64 m[reg+0],r64` | 36 | 360 | 12 | 3 | 2 | 0 | 100284 |
| `xor a64 w64 m[reg+int],r64` | 36 | 360 | 12 | 3 | 2 | 0 | 70140 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 36 | 360 | 12 | 3 | 3 | 0 | 91874 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 36 | 360 | 12 | 3 | 2 | 0 | 100879 |
| `xor a64 w64 r64,m[reg+int]` | 36 | 360 | 12 | 3 | 2 | 0 | 67728 |
| `xor a64 w64 r64,r64` | 36 | 360 | 12 | 3 | 3 | 0 | 119642 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 36 | 360 | 12 | 3 | 2 | 0 | 66839 |
| `xor a64 w8 m[reg+int],imm:int` | 36 | 360 | 12 | 3 | 3 | 0 | 96593 |

### Generated programs not run

- `nopalign a64 w64 16,none`: 4 x host: an instruction of size 0 (issue I-2)
Cells below the target only by the number of choice sources: 2; of these, missing exactly `trivial` or exactly `ones`: 2


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
| `add a64 w32 r32,r32` | C0Z0S1O1 | 42 | 9 | ones,random,trivial |
| `add a64 w32 r32,r32` | C1Z0S0O0 | 51 | 7 | ones,random,trivial |
| `add a64 w32 r32,r32` | C1Z0S0O1 | 36 | 8 | ones,random,trivial |
| `add a64 w32 r32,r32` | C1Z0S1O0 | 21 | 5 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C0Z0S1O0 | 84 | 11 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C0Z0S1O1 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C1Z0S0O1 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C1Z0S1O0 | 45 | 8 | ones,random,trivial |
| `add a64 w64 r64,r64` | C0Z0S0O0 | 99 | 11 | ones,random,trivial |
| `add a64 w64 r64,r64` | C0Z0S1O1 | 21 | 6 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S0O0 | 63 | 7 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S0O1 | 12 | 4 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S1O0 | 45 | 7 | ones,random,trivial |
| `and a64 w64 r64,imm:int` | C0Z0S1O0 | 78 | 11 | ones,random,trivial |
| `and a64 w64 r64,imm:int` | C0Z1S0O0 | 93 | 11 | ones,random,trivial |
| `and a64 w64 r64,r64` | C0Z0S1O0 | 27 | 7 | ones,random,trivial |
| `and a64 w8 r8,imm:int` | C0Z0S1O0 | 75 | 9 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z0S0O0 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z0S0O1 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z0S1O1 | 60 | 2 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z1S0O1 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z1S1O0 | 90 | 3 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z1S1O1 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C1Z0S0O1 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C1Z0S1O1 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C1Z1S0O1 | 30 | 1 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S0O0 | 84 | 11 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S0O1 | 12 | 4 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S1O0 | 39 | 6 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z1S0O0 | 6 | 2 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S0O0 | 81 | 10 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S1O0 | 93 | 11 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S1O1 | 45 | 8 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C0Z0S0O0 | 93 | 11 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C0Z0S1O0 | 63 | 10 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S1O0 | 69 | 9 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S1O1 | 6 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z0S0O1 | 21 | 5 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z0S1O0 | 54 | 10 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z1S0O0 | 24 | 6 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S0O0 | 51 | 10 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S1O0 | 90 | 9 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S1O1 | 15 | 4 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C0Z0S0O0 | 81 | 11 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C0Z0S0O1 | 24 | 6 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C0Z0S1O0 | 75 | 12 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S0O0 | 39 | 9 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S1O0 | 93 | 10 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S1O1 | 48 | 8 | ones,random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S0O0 | 45 | 12 | random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S1O0 | 7 | 4 | random |
| `imul a64 w64 r64,r64` | C0Z1S0O0 | 12 | 9 | random |
| `imul a64 w64 r64,r64` | C0Z1S1O0 | 47 | 12 | ones,random |
| `imul a64 w64 r64,r64` | C1Z0S0O1 | 101 | 12 | random,trivial |
| `imul a64 w64 r64,r64` | C1Z0S1O1 | 19 | 9 | random |
| `imul a64 w64 r64,r64` | C1Z1S0O1 | 24 | 12 | random |
| `imul a64 w64 r64,r64` | C1Z1S1O1 | 105 | 12 | ones,random |
| `inc a64 w64 r64` | C0Z0S0O0 | 132 | 7 | ones,random,trivial |
| `inc a64 w64 r64` | C0Z0S1O0 | 69 | 7 | ones,random,trivial |
| `inc a64 w64 r64` | C0Z0S1O1 | 9 | 2 | ones,random,trivial |
| `inc a64 w64 r64` | C1Z0S0O0 | 105 | 5 | ones,random,trivial |
| `inc a64 w64 r64` | C1Z0S1O0 | 39 | 4 | ones,random,trivial |
| `inc a64 w64 r64` | C1Z0S1O1 | 6 | 2 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z0S0O0 | 108 | 6 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z0S1O0 | 39 | 5 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z0S1O1 | 6 | 2 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z1S0O0 | 27 | 6 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S0O0 | 87 | 6 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S1O0 | 69 | 6 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z1S0O0 | 21 | 4 | ones,random,trivial |
| `jcc a64 w64 label` | C0Z0S0O0 | 30 | 1 | ones,random,trivial |
| `jcc a64 w64 label` | C0Z0S0O1 | 60 | 2 | ones,random,trivial |
| `jcc a64 w64 label` | C0Z0S1O0 | 30 | 1 | ones,random,trivial |
| `jcc a64 w64 label` | C0Z1S0O0 | 30 | 1 | ones,random,trivial |
| `jcc a64 w64 label` | C0Z1S0O1 | 60 | 2 | ones,random,trivial |
| `jcc a64 w64 label` | C1Z0S0O0 | 30 | 1 | ones,random,trivial |
| `jcc a64 w64 label` | C1Z0S0O1 | 90 | 3 | ones,random,trivial |
| `jcc a64 w64 label` | C1Z0S1O0 | 30 | 1 | ones,random,trivial |
| `nopalign a64 w64 16,none` | - | 240 | 8 | ones,random,trivial |
| `or a64 w32 r32,r32` | C0Z0S0O0 | 78 | 10 | ones,random,trivial |
| `or a64 w64 r64,r64` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S0O0 | 36 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S0O1 | 6 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S1O0 | 87 | 5 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S1O1 | 21 | 4 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S0O0 | 27 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S0O1 | 18 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S1O0 | 36 | 3 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S1O1 | 21 | 3 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z0S0O0 | 12 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z0S0O1 | 6 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z0S1O0 | 21 | 3 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z0S1O1 | 21 | 5 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S0O0 | 3 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S0O1 | 12 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S1O0 | 15 | 3 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S1O1 | 18 | 3 | ones,random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O0 | 4 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S0O1 | 5 | 1 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O0 | 33 | 4 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O1 | 36 | 4 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O0 | 25 | 2 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S0O1 | 29 | 2 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O0 | 40 | 5 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O1 | 44 | 5 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O0 | 8 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S0O1 | 13 | 1 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O0 | 22 | 4 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O1 | 29 | 4 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O0 | 2 | 2 | trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S0O1 | 4 | 2 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O0 | 34 | 5 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O1 | 32 | 5 | ones,random |
| `setcc a64 w8 r8` | C0Z0S1O0 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C0Z0S1O1 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C0Z1S0O0 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C0Z1S1O1 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z0S0O0 | 90 | 3 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z0S0O1 | 60 | 2 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z0S1O1 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z1S0O1 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z1S1O0 | 30 | 1 | ones,random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O0 | 45 | 11 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O1 | 42 | 11 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O0 | 29 | 11 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O1 | 31 | 11 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O0 | 35 | 12 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O1 | 49 | 12 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O0 | 19 | 9 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O1 | 20 | 9 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O0 | 39 | 12 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O1 | 48 | 12 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O0 | 2 | 1 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z1S0O1 | 1 | 1 | ones |
| `shl a64 w64 r64,cl` | C0Z0S0O0 | 62 | 9 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z0S0O1 | 46 | 9 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S1O0 | 27 | 8 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z0S1O1 | 24 | 8 | ones,random |
| `shl a64 w64 r64,cl` | C0Z1S0O0 | 34 | 7 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S0O1 | 32 | 7 | ones,random |
| `shl a64 w64 r64,cl` | C1Z0S0O0 | 36 | 5 | ones,random,trivial |
| `shl a64 w64 r64,cl` | C1Z0S0O1 | 12 | 4 | ones,random |
| `shl a64 w64 r64,cl` | C1Z0S1O0 | 38 | 10 | random,trivial |
| `shl a64 w64 r64,cl` | C1Z0S1O1 | 40 | 10 | ones,random |
| `shl a64 w64 r64,cl` | C1Z1S0O0 | 6 | 2 | random,trivial |
| `shl a64 w64 r64,cl` | C1Z1S0O1 | 3 | 2 | ones |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O0 | 68 | 12 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O1 | 67 | 12 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O0 | 17 | 5 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S1O1 | 22 | 5 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O0 | 44 | 12 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O1 | 43 | 12 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O0 | 7 | 5 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O1 | 8 | 5 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O0 | 47 | 12 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O1 | 37 | 12 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O0 | 22 | 10 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O1 | 23 | 10 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O0 | 20 | 9 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O1 | 19 | 9 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O0 | 51 | 12 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O1 | 54 | 12 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O0 | 13 | 6 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O1 | 11 | 6 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O0 | 63 | 12 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O1 | 66 | 12 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O0 | 8 | 5 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z1S0O1 | 10 | 5 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O0 | 39 | 10 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O1 | 54 | 10 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O0 | 71 | 12 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O1 | 64 | 12 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O0 | 67 | 12 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O1 | 59 | 12 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O0 | 3 | 2 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z1S0O1 | 3 | 2 | ones,random |
| `shr a64 w64 r64,cl` | C0Z0S0O0 | 60 | 8 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C0Z0S0O1 | 27 | 7 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S0O0 | 49 | 7 | random,trivial |
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 41 | 7 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S1O1 | 30 | 1 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z0S0O0 | 53 | 9 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z0S0O1 | 73 | 10 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S0O0 | 21 | 2 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S0O1 | 6 | 1 | ones,random |
| `shr a64 w64 r64,imm8:1` | C0Z0S0O1 | 57 | 12 | ones,random,trivial |
| `shr a64 w64 r64,imm8:1` | C1Z0S0O1 | 36 | 7 | ones,random,trivial |
| `shr a64 w64 r64,imm8:1` | C1Z1S0O0 | 9 | 3 | ones,random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O0 | 36 | 10 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O1 | 33 | 10 | ones,random |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O0 | 94 | 12 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O1 | 83 | 12 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O0 | 55 | 12 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O1 | 53 | 12 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O0 | 4 | 2 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z1S0O1 | 2 | 2 | ones |
| `shrd a64 w64 r64,r64,cl` | C0Z0S0O0 | 47 | 8 | random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z0S0O1 | 43 | 8 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C0Z0S1O0 | 39 | 8 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z0S1O1 | 36 | 8 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O0 | 7 | 3 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O1 | 2 | 2 | ones |
| `shrd a64 w64 r64,r64,cl` | C1Z0S0O0 | 26 | 8 | random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z0S0O1 | 52 | 9 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z0S1O0 | 38 | 9 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z0S1O1 | 37 | 9 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O0 | 3 | 1 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 30 | 1 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C0Z0S1O0 | 78 | 9 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S0O0 | 96 | 12 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S1O0 | 78 | 10 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z0S0O1 | 18 | 6 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z0S1O0 | 57 | 11 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z1S0O0 | 24 | 5 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S0O0 | 51 | 8 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S1O0 | 78 | 12 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S1O1 | 15 | 5 | ones,random,trivial |
| `test a64 w32 r32,r32` | C0Z0S1O0 | 60 | 10 | ones,random,trivial |
| `test a64 w32 r32,r32` | C0Z1S0O0 | 39 | 7 | ones,random,trivial |
| `test a64 w64 r64,r64` | C0Z0S1O0 | 90 | 10 | ones,random,trivial |
| `test a64 w64 r64,r64` | C0Z1S0O0 | 72 | 8 | ones,random,trivial |
| `test a64 w8 r8,imm:int` | C0Z0S1O0 | 93 | 11 | ones,random,trivial |
| `xor a64 w32 r32,r32` | C0Z1S0O0 | 18 | 6 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+idx*1+0]` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `xor a64 w64 r64,r64` | C0Z1S0O0 | 30 | 8 | ones,random,trivial |
| `xor a64 w8 m[reg+int],imm:int` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |

### Forms below the coverage target

- `nopalign a64 w64 16,none`: 240 steps, 8 states, stops {'stop pc reached': 24}
