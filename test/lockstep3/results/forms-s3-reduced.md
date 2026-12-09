<!-- Round 2 stage S3: reduced Lockstep3 rerun after the lean-sail bump (2 start states, not 12).
Run: python3 test/lockstep3/run.py forms --work W --jobs 6 --nstates 2 --k 10 (427 s wall,
0 failed processes). Body: python3 test/lockstep3/summarize.py forms W/forms, unedited. The
heading's "538 runs" counts every generated program; the table's `runs` (537) excludes the one
program not run (`programs_not_run`, listed below). -->

## Forms: 538 runs, 90 forms

| quantity | count |
|---|---|
| kraken_steps | 5901 |
| model_steps | 5907 |
| undef_steps | 1677 |
| leaves | 9252 |
| a_eval_pass | 5901 |
| a_runner_pass | 16164 |
| b_pass | 5901 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 1539 |
| c_demonic | 907 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 5901 |
| mirror_eval_equal | 17703 |
| block_equal | 5901 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 537 |
| bad_runs | 0 |
| encodable_not_true | 0 |
| programs_not_run | 1 |
| forms | 90 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 0 / 90

(form x flag class) cells meeting the same target: 0 / 236 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: stop pc reached: 537

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w32 r32,r32` | 6 | 60 | 2 | 3 | 5 | 0 | 20986 |
| `add a64 w64 r64,imm:int` | 6 | 60 | 2 | 3 | 5 | 0 | 22266 |
| `add a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 6 | 0 | 25044 |
| `and a64 w64 r64,imm:int` | 6 | 60 | 2 | 3 | 3 | 0 | 15350 |
| `and a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 2 | 0 | 20045 |
| `and a64 w8 r8,imm:int` | 6 | 60 | 2 | 3 | 3 | 0 | 16677 |
| `call a64 w64 m[rip+got-after]` | 6 | 60 | 2 | 3 | 0 | 0 | 25920 |
| `call a64 w64 r64` | 6 | 60 | 2 | 3 | 0 | 0 | 24631 |
| `call a64 w64 rel:label-after` | 6 | 60 | 2 | 3 | 0 | 0 | 34621 |
| `cmovcc a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 2 | 0 | 18599 |
| `cmp a64 w32 r32,imm:int` | 6 | 60 | 2 | 3 | 6 | 0 | 25055 |
| `cmp a64 w64 r64,imm:int` | 6 | 60 | 2 | 3 | 4 | 0 | 17302 |
| `cmp a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 6 | 0 | 16946 |
| `cmp a64 w8 m[reg+int],imm:int` | 6 | 60 | 2 | 3 | 5 | 0 | 20387 |
| `imul a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 8 | 0 | 21688 |
| `inc a64 w64 r64` | 6 | 60 | 2 | 3 | 2 | 0 | 21748 |
| `inc a64 w8 r8` | 6 | 60 | 2 | 3 | 6 | 0 | 23198 |
| `jcc a64 w64 label` | 6 | 60 | 2 | 3 | 1 | 0 | 26550 |
| `jmp a64 w64 rel:label-after` | 6 | 60 | 2 | 3 | 0 | 0 | 17485 |
| `lea a64 w32 r32,m[reg+idx*2+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 23920 |
| `lea a64 w32 r32,m[reg+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 26644 |
| `lea a64 w64 r64,m[reg+idx*1+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 19630 |
| `lea a64 w64 r64,m[reg+idx*1+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 18546 |
| `lea a64 w64 r64,m[reg+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 19027 |
| `lea a64 w64 r64,m[rip+label-after]` | 6 | 60 | 2 | 3 | 0 | 0 | 20990 |
| `mov a64 w16 m[reg+int],imm:0` | 6 | 60 | 2 | 3 | 0 | 0 | 24194 |
| `mov a64 w16 m[reg+int],r16` | 6 | 60 | 2 | 3 | 0 | 0 | 19880 |
| `mov a64 w32 m[reg+0],r32` | 6 | 60 | 2 | 3 | 0 | 0 | 24116 |
| `mov a64 w32 m[reg+int],r32` | 6 | 60 | 2 | 3 | 0 | 0 | 25421 |
| `mov a64 w32 r32,imm:int` | 6 | 60 | 2 | 3 | 0 | 0 | 19933 |
| `mov a64 w32 r32,m[reg+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 20155 |
| `mov a64 w32 r32,m[reg+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 22838 |
| `mov a64 w32 r32,r32` | 6 | 60 | 2 | 3 | 0 | 0 | 18459 |
| `mov a64 w64 m[reg+0],r64` | 6 | 60 | 2 | 3 | 0 | 0 | 20543 |
| `mov a64 w64 m[reg+idx*1+0],r64` | 6 | 60 | 2 | 3 | 0 | 0 | 22691 |
| `mov a64 w64 m[reg+idx*1+int],r64` | 6 | 60 | 2 | 3 | 0 | 0 | 21600 |
| `mov a64 w64 m[reg+int],imm:0` | 6 | 60 | 2 | 3 | 0 | 0 | 21022 |
| `mov a64 w64 m[reg+int],imm:int` | 6 | 60 | 2 | 3 | 0 | 0 | 27372 |
| `mov a64 w64 m[reg+int],r64` | 6 | 60 | 2 | 3 | 0 | 0 | 20676 |
| `mov a64 w64 r64,imm:int` | 6 | 60 | 2 | 3 | 0 | 0 | 21116 |
| `mov a64 w64 r64,m[reg+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 20133 |
| `mov a64 w64 r64,m[reg+idx*1+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 19239 |
| `mov a64 w64 r64,m[reg+idx*1+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 19346 |
| `mov a64 w64 r64,m[reg+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 18337 |
| `mov a64 w64 r64,m[rip+got-after]` | 6 | 60 | 2 | 3 | 0 | 0 | 19279 |
| `mov a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 0 | 0 | 19223 |
| `mov a64 w8 m[reg+0],imm:0` | 6 | 60 | 2 | 3 | 0 | 0 | 21108 |
| `mov a64 w8 m[reg+0],imm:int` | 6 | 60 | 2 | 3 | 0 | 0 | 24265 |
| `mov a64 w8 m[reg+0],r8` | 6 | 60 | 2 | 3 | 0 | 0 | 22186 |
| `mov a64 w8 m[reg+idx*1+0],r8` | 6 | 60 | 2 | 3 | 0 | 0 | 22028 |
| `mov a64 w8 m[reg+int],imm:int` | 6 | 60 | 2 | 3 | 0 | 0 | 23277 |
| `mov a64 w8 m[reg+int],r8` | 6 | 60 | 2 | 3 | 0 | 0 | 22720 |
| `movzx16 a64 w32 r32,m[reg+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 18249 |
| `movzx8 a64 w32 r32,m[reg+idx*1+0]` | 6 | 60 | 2 | 3 | 0 | 0 | 23992 |
| `movzx8 a64 w32 r32,m[reg+idx*1+int]` | 6 | 60 | 2 | 3 | 0 | 0 | 23844 |
| `movzx8 a64 w32 r32,r8` | 6 | 60 | 2 | 3 | 0 | 0 | 20493 |
| `nopalign a64 w64 16,none` | 3 | 30 | 1 | 3 | 0 | 0 | 126001 |
| `not a64 w64 r64` | 6 | 60 | 2 | 3 | 0 | 0 | 26088 |
| `or a64 w32 r32,imm:int` | 6 | 60 | 2 | 3 | 2 | 0 | 16642 |
| `or a64 w32 r32,r32` | 6 | 60 | 2 | 3 | 2 | 0 | 21934 |
| `or a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 3 | 0 | 19096 |
| `pop a64 w64 r64` | 6 | 60 | 2 | 3 | 0 | 0 | 24242 |
| `push a64 w64 r64` | 6 | 60 | 2 | 3 | 0 | 0 | 21611 |
| `ret a64 w64 ` | 6 | 60 | 2 | 3 | 0 | 0 | 12903 |
| `rol a64 w64 r64,imm8:1` | 6 | 60 | 2 | 3 | 7 | 0 | 20931 |
| `rol a64 w64 r64,imm8:int` | 6 | 60 | 2 | 3 | 8 | 0 | 15056 |
| `setcc a64 w8 r8` | 6 | 60 | 2 | 3 | 2 | 0 | 20402 |
| `shl a64 w32 r32,imm8:int` | 6 | 60 | 2 | 3 | 10 | 0 | 21989 |
| `shl a64 w64 r64,cl` | 6 | 60 | 2 | 3 | 10 | 0 | 22292 |
| `shl a64 w64 r64,imm8:int` | 6 | 60 | 2 | 3 | 8 | 0 | 27886 |
| `shl a64 w8 r8,imm8:int` | 6 | 60 | 2 | 3 | 10 | 0 | 17670 |
| `shr a64 w32 r32,imm8:int` | 6 | 60 | 2 | 3 | 6 | 0 | 20939 |
| `shr a64 w64 r64,cl` | 6 | 60 | 2 | 3 | 6 | 0 | 21362 |
| `shr a64 w64 r64,imm8:1` | 6 | 60 | 2 | 3 | 4 | 0 | 17129 |
| `shr a64 w64 r64,imm8:int` | 6 | 60 | 2 | 3 | 6 | 0 | 21774 |
| `shrd a64 w64 r64,r64,cl` | 6 | 60 | 2 | 3 | 2 | 0 | 15846 |
| `sub a64 w64 r64,imm:int` | 6 | 60 | 2 | 3 | 4 | 0 | 19413 |
| `sub a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 7 | 0 | 18350 |
| `test a64 w32 r32,r32` | 6 | 60 | 2 | 3 | 3 | 0 | 21207 |
| `test a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 3 | 0 | 15625 |
| `test a64 w8 r8,imm:int` | 6 | 60 | 2 | 3 | 3 | 0 | 18073 |
| `xor a64 w32 r32,r32` | 6 | 60 | 2 | 3 | 3 | 0 | 23622 |
| `xor a64 w64 m[reg+0],r64` | 6 | 60 | 2 | 3 | 2 | 0 | 16131 |
| `xor a64 w64 m[reg+int],r64` | 6 | 60 | 2 | 3 | 2 | 0 | 15291 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 6 | 60 | 2 | 3 | 2 | 0 | 18290 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 6 | 60 | 2 | 3 | 2 | 0 | 17012 |
| `xor a64 w64 r64,m[reg+int]` | 6 | 60 | 2 | 3 | 2 | 0 | 21268 |
| `xor a64 w64 r64,r64` | 6 | 60 | 2 | 3 | 3 | 0 | 19071 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 6 | 60 | 2 | 3 | 2 | 0 | 16530 |
| `xor a64 w8 m[reg+int],imm:int` | 6 | 60 | 2 | 3 | 2 | 0 | 18928 |

### Generated programs not run

- `nopalign a64 w64 16,none`: 1 x host: an instruction of size 0 (issue I-2)
Cells below the target only by the number of choice sources: 0; of these, missing exactly `trivial` or exactly `ones`: 0


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
| `add a64 w32 r32,r32` | C0Z0S0O0 | 33 | 2 | ones,random,trivial |
| `add a64 w32 r32,r32` | C0Z0S1O0 | 12 | 2 | ones,random,trivial |
| `add a64 w32 r32,r32` | C0Z0S1O1 | 9 | 2 | ones,random,trivial |
| `add a64 w32 r32,r32` | C1Z0S0O0 | 3 | 1 | ones,random,trivial |
| `add a64 w32 r32,r32` | C1Z0S1O0 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C0Z0S0O0 | 30 | 2 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C0Z0S1O0 | 12 | 1 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C1Z0S0O0 | 12 | 2 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C1Z0S0O1 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,imm:int` | C1Z0S1O0 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,r64` | C0Z0S0O0 | 9 | 1 | ones,random,trivial |
| `add a64 w64 r64,r64` | C0Z0S1O0 | 24 | 2 | ones,random,trivial |
| `add a64 w64 r64,r64` | C0Z0S1O1 | 6 | 2 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S0O0 | 6 | 1 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S0O1 | 3 | 1 | ones,random,trivial |
| `add a64 w64 r64,r64` | C1Z0S1O0 | 12 | 2 | ones,random,trivial |
| `and a64 w64 r64,imm:int` | C0Z0S0O0 | 27 | 2 | ones,random,trivial |
| `and a64 w64 r64,imm:int` | C0Z0S1O0 | 9 | 2 | ones,random,trivial |
| `and a64 w64 r64,imm:int` | C0Z1S0O0 | 24 | 2 | ones,random,trivial |
| `and a64 w64 r64,r64` | C0Z0S0O0 | 30 | 2 | ones,random,trivial |
| `and a64 w64 r64,r64` | C0Z1S0O0 | 30 | 2 | ones,random,trivial |
| `and a64 w8 r8,imm:int` | C0Z0S0O0 | 18 | 2 | ones,random,trivial |
| `and a64 w8 r8,imm:int` | C0Z0S1O0 | 27 | 2 | ones,random,trivial |
| `and a64 w8 r8,imm:int` | C0Z1S0O0 | 15 | 2 | ones,random,trivial |
| `call a64 w64 m[rip+got-after]` | - | 60 | 2 | ones,random,trivial |
| `call a64 w64 r64` | - | 60 | 2 | ones,random,trivial |
| `call a64 w64 rel:label-after` | - | 60 | 2 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z0S0O0 | 30 | 1 | ones,random,trivial |
| `cmovcc a64 w64 r64,r64` | C0Z1S1O0 | 30 | 1 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S0O0 | 12 | 2 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S0O1 | 3 | 1 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C0Z0S1O0 | 6 | 1 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S0O0 | 15 | 2 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S1O0 | 21 | 2 | ones,random,trivial |
| `cmp a64 w32 r32,imm:int` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C0Z0S0O0 | 12 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C0Z0S1O0 | 6 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S0O0 | 33 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S1O0 | 9 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z0S0O0 | 18 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z0S1O0 | 3 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S0O0 | 6 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S1O0 | 27 | 2 | ones,random,trivial |
| `cmp a64 w64 r64,r64` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C0Z0S0O0 | 12 | 2 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C0Z0S1O0 | 9 | 2 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S0O0 | 9 | 1 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S1O0 | 24 | 2 | ones,random,trivial |
| `cmp a64 w8 m[reg+int],imm:int` | C1Z0S1O1 | 6 | 1 | ones,random,trivial |
| `imul a64 w64 r64,r64` | C0Z0S0O0 | 5 | 2 | trivial |
| `imul a64 w64 r64,r64` | C0Z0S1O0 | 1 | 1 | random |
| `imul a64 w64 r64,r64` | C0Z1S0O0 | 2 | 2 | random |
| `imul a64 w64 r64,r64` | C0Z1S1O0 | 7 | 2 | ones,random |
| `imul a64 w64 r64,r64` | C1Z0S0O1 | 19 | 2 | random,trivial |
| `imul a64 w64 r64,r64` | C1Z0S1O1 | 4 | 2 | random |
| `imul a64 w64 r64,r64` | C1Z1S0O1 | 4 | 2 | random |
| `imul a64 w64 r64,r64` | C1Z1S1O1 | 18 | 2 | ones,random |
| `inc a64 w64 r64` | C0Z0S0O0 | 48 | 2 | ones,random,trivial |
| `inc a64 w64 r64` | C0Z0S1O0 | 12 | 2 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z0S0O0 | 18 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z0S1O0 | 6 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C0Z1S0O0 | 6 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S0O0 | 18 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S1O0 | 9 | 1 | ones,random,trivial |
| `inc a64 w8 r8` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `jcc a64 w64 label` | C1Z0S0O1 | 60 | 2 | ones,random,trivial |
| `jmp a64 w64 rel:label-after` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w32 r32,m[reg+idx*2+0]` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w32 r32,m[reg+int]` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w64 r64,m[reg+idx*1+0]` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w64 r64,m[reg+idx*1+int]` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w64 r64,m[reg+int]` | - | 60 | 2 | ones,random,trivial |
| `lea a64 w64 r64,m[rip+label-after]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w16 m[reg+int],imm:0` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w16 m[reg+int],r16` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 m[reg+0],r32` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 m[reg+int],r32` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 r32,imm:int` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 r32,m[reg+0]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 r32,m[reg+int]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w32 r32,r32` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+0],r64` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+idx*1+0],r64` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+idx*1+int],r64` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+int],imm:0` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+int],imm:int` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 m[reg+int],r64` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,imm:int` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,m[reg+0]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,m[reg+idx*1+0]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,m[reg+idx*1+int]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,m[reg+int]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,m[rip+got-after]` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w64 r64,r64` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+0],imm:0` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+0],imm:int` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+0],r8` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+idx*1+0],r8` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+int],imm:int` | - | 60 | 2 | ones,random,trivial |
| `mov a64 w8 m[reg+int],r8` | - | 60 | 2 | ones,random,trivial |
| `movzx16 a64 w32 r32,m[reg+int]` | - | 60 | 2 | ones,random,trivial |
| `movzx8 a64 w32 r32,m[reg+idx*1+0]` | - | 60 | 2 | ones,random,trivial |
| `movzx8 a64 w32 r32,m[reg+idx*1+int]` | - | 60 | 2 | ones,random,trivial |
| `movzx8 a64 w32 r32,r8` | - | 60 | 2 | ones,random,trivial |
| `nopalign a64 w64 16,none` | - | 30 | 1 | ones,random,trivial |
| `not a64 w64 r64` | - | 60 | 2 | ones,random,trivial |
| `or a64 w32 r32,imm:int` | C0Z0S0O0 | 15 | 1 | ones,random,trivial |
| `or a64 w32 r32,imm:int` | C0Z0S1O0 | 45 | 2 | ones,random,trivial |
| `or a64 w32 r32,r32` | C0Z0S0O0 | 12 | 2 | ones,random,trivial |
| `or a64 w32 r32,r32` | C0Z0S1O0 | 48 | 2 | ones,random,trivial |
| `or a64 w64 r64,r64` | C0Z0S0O0 | 15 | 2 | ones,random,trivial |
| `or a64 w64 r64,r64` | C0Z0S1O0 | 42 | 2 | ones,random,trivial |
| `or a64 w64 r64,r64` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `pop a64 w64 r64` | - | 60 | 2 | ones,random,trivial |
| `push a64 w64 r64` | - | 60 | 2 | ones,random,trivial |
| `ret a64 w64 ` | - | 60 | 2 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S0O0 | 18 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z0S0O1 | 6 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S1O0 | 9 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C0Z1S1O1 | 9 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z0S0O0 | 6 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S1O0 | 9 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:1` | C1Z1S1O1 | 3 | 1 | ones,random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O0 | 6 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z0S1O1 | 6 | 1 | ones,random |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O0 | 4 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C0Z1S1O1 | 5 | 1 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O0 | 8 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z0S1O1 | 10 | 1 | ones,random |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O0 | 11 | 1 | random,trivial |
| `rol a64 w64 r64,imm8:int` | C1Z1S1O1 | 10 | 1 | ones,random |
| `setcc a64 w8 r8` | C0Z0S1O0 | 30 | 1 | ones,random,trivial |
| `setcc a64 w8 r8` | C1Z0S0O0 | 30 | 1 | ones,random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O0 | 7 | 2 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S0O1 | 5 | 2 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O0 | 5 | 2 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z0S1O1 | 7 | 2 | ones,random |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O0 | 7 | 2 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C0Z1S0O1 | 11 | 2 | ones,random |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O0 | 4 | 2 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S0O1 | 2 | 2 | ones |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O0 | 5 | 2 | random,trivial |
| `shl a64 w32 r32,imm8:int` | C1Z0S1O1 | 7 | 2 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S0O0 | 9 | 2 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z0S0O1 | 6 | 2 | ones,random |
| `shl a64 w64 r64,cl` | C0Z0S1O0 | 4 | 1 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z0S1O1 | 2 | 1 | ones |
| `shl a64 w64 r64,cl` | C0Z1S0O0 | 12 | 2 | random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S0O1 | 6 | 2 | ones |
| `shl a64 w64 r64,cl` | C1Z0S0O0 | 1 | 1 | trivial |
| `shl a64 w64 r64,cl` | C1Z0S0O1 | 2 | 1 | ones,random |
| `shl a64 w64 r64,cl` | C1Z0S1O0 | 8 | 2 | random,trivial |
| `shl a64 w64 r64,cl` | C1Z0S1O1 | 10 | 2 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O0 | 12 | 2 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z0S0O1 | 18 | 2 | ones,random |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O0 | 5 | 2 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C0Z1S0O1 | 7 | 2 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O0 | 2 | 2 | trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S0O1 | 4 | 2 | ones,random |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O0 | 8 | 2 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z0S1O1 | 4 | 2 | ones |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O0 | 5 | 2 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S0O1 | 4 | 2 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O0 | 3 | 1 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z0S1O1 | 3 | 1 | ones,random |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O0 | 10 | 2 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C0Z1S0O1 | 8 | 2 | ones,random |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O0 | 2 | 1 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S0O1 | 1 | 1 | ones |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O0 | 11 | 2 | random,trivial |
| `shl a64 w8 r8,imm8:int` | C1Z0S1O1 | 13 | 2 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O0 | 6 | 2 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z0S0O1 | 9 | 2 | ones,random |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O0 | 16 | 2 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C0Z1S0O1 | 11 | 2 | ones,random |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O0 | 10 | 2 | random,trivial |
| `shr a64 w32 r32,imm8:int` | C1Z0S0O1 | 8 | 2 | ones,random |
| `shr a64 w64 r64,cl` | C0Z0S0O0 | 11 | 2 | random,trivial |
| `shr a64 w64 r64,cl` | C0Z0S0O1 | 13 | 2 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S0O0 | 12 | 2 | random,trivial |
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 12 | 2 | ones,random |
| `shr a64 w64 r64,cl` | C1Z0S0O0 | 8 | 2 | random,trivial |
| `shr a64 w64 r64,cl` | C1Z0S0O1 | 4 | 2 | ones |
| `shr a64 w64 r64,imm8:1` | C0Z0S0O0 | 30 | 2 | ones,random,trivial |
| `shr a64 w64 r64,imm8:1` | C0Z0S0O1 | 9 | 2 | ones,random,trivial |
| `shr a64 w64 r64,imm8:1` | C1Z0S0O0 | 18 | 2 | ones,random,trivial |
| `shr a64 w64 r64,imm8:1` | C1Z1S0O0 | 3 | 1 | ones,random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O0 | 6 | 2 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z0S0O1 | 3 | 2 | ones |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O0 | 15 | 2 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C0Z1S0O1 | 12 | 2 | ones,random |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O0 | 14 | 2 | random,trivial |
| `shr a64 w64 r64,imm8:int` | C1Z0S0O1 | 10 | 2 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C1Z0S0O1 | 30 | 1 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 30 | 1 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C0Z0S0O0 | 18 | 2 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C0Z0S1O0 | 21 | 2 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S0O0 | 12 | 2 | ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S1O0 | 9 | 1 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z0S0O0 | 21 | 2 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z0S0O1 | 6 | 2 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z0S1O0 | 6 | 2 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S0O0 | 3 | 1 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S1O0 | 18 | 2 | ones,random,trivial |
| `sub a64 w64 r64,r64` | C1Z0S1O1 | 3 | 1 | ones,random,trivial |
| `test a64 w32 r32,r32` | C0Z0S0O0 | 45 | 2 | ones,random,trivial |
| `test a64 w32 r32,r32` | C0Z0S1O0 | 12 | 2 | ones,random,trivial |
| `test a64 w32 r32,r32` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `test a64 w64 r64,r64` | C0Z0S0O0 | 39 | 2 | ones,random,trivial |
| `test a64 w64 r64,r64` | C0Z0S1O0 | 3 | 1 | ones,random,trivial |
| `test a64 w64 r64,r64` | C0Z1S0O0 | 18 | 2 | ones,random,trivial |
| `test a64 w8 r8,imm:int` | C0Z0S0O0 | 24 | 2 | ones,random,trivial |
| `test a64 w8 r8,imm:int` | C0Z0S1O0 | 21 | 2 | ones,random,trivial |
| `test a64 w8 r8,imm:int` | C0Z1S0O0 | 15 | 2 | ones,random,trivial |
| `xor a64 w32 r32,r32` | C0Z0S0O0 | 36 | 2 | ones,random,trivial |
| `xor a64 w32 r32,r32` | C0Z0S1O0 | 21 | 2 | ones,random,trivial |
| `xor a64 w32 r32,r32` | C0Z1S0O0 | 3 | 1 | ones,random,trivial |
| `xor a64 w64 m[reg+0],r64` | C0Z0S0O0 | 24 | 2 | ones,random,trivial |
| `xor a64 w64 m[reg+0],r64` | C0Z0S1O0 | 36 | 2 | ones,random,trivial |
| `xor a64 w64 m[reg+int],r64` | C0Z0S0O0 | 27 | 2 | ones,random,trivial |
| `xor a64 w64 m[reg+int],r64` | C0Z0S1O0 | 33 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+idx*1+0]` | C0Z0S0O0 | 24 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+idx*1+0]` | C0Z0S1O0 | 36 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+idx*1+int]` | C0Z0S0O0 | 27 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+idx*1+int]` | C0Z0S1O0 | 33 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+int]` | C0Z0S0O0 | 36 | 2 | ones,random,trivial |
| `xor a64 w64 r64,m[reg+int]` | C0Z0S1O0 | 24 | 2 | ones,random,trivial |
| `xor a64 w64 r64,r64` | C0Z0S0O0 | 36 | 2 | ones,random,trivial |
| `xor a64 w64 r64,r64` | C0Z0S1O0 | 18 | 2 | ones,random,trivial |
| `xor a64 w64 r64,r64` | C0Z1S0O0 | 6 | 2 | ones,random,trivial |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | C0Z0S0O0 | 33 | 2 | ones,random,trivial |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | C0Z0S1O0 | 27 | 2 | ones,random,trivial |
| `xor a64 w8 m[reg+int],imm:int` | C0Z0S0O0 | 42 | 2 | ones,random,trivial |
| `xor a64 w8 m[reg+int],imm:int` | C0Z0S1O0 | 18 | 2 | ones,random,trivial |

### Forms below the coverage target

- `add a64 w32 r32,r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `add a64 w64 r64,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `add a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `and a64 w64 r64,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `and a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `and a64 w8 r8,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `call a64 w64 m[rip+got-after]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `call a64 w64 r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `call a64 w64 rel:label-after`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `cmovcc a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `cmp a64 w32 r32,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `cmp a64 w64 r64,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `cmp a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `cmp a64 w8 m[reg+int],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `imul a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `inc a64 w64 r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `inc a64 w8 r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `jcc a64 w64 label`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `jmp a64 w64 rel:label-after`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w32 r32,m[reg+idx*2+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w32 r32,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w64 r64,m[reg+idx*1+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w64 r64,m[reg+idx*1+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w64 r64,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `lea a64 w64 r64,m[rip+label-after]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w16 m[reg+int],imm:0`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w16 m[reg+int],r16`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 m[reg+0],r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 m[reg+int],r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 r32,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 r32,m[reg+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 r32,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w32 r32,r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+0],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+idx*1+0],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+idx*1+int],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+int],imm:0`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+int],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 m[reg+int],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,m[reg+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,m[reg+idx*1+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,m[reg+idx*1+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,m[rip+got-after]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+0],imm:0`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+0],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+0],r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+idx*1+0],r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+int],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `mov a64 w8 m[reg+int],r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `movzx16 a64 w32 r32,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `movzx8 a64 w32 r32,m[reg+idx*1+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `movzx8 a64 w32 r32,m[reg+idx*1+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `movzx8 a64 w32 r32,r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `nopalign a64 w64 16,none`: 30 steps, 1 states, stops {'stop pc reached': 3}
- `not a64 w64 r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `or a64 w32 r32,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `or a64 w32 r32,r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `or a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `pop a64 w64 r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `push a64 w64 r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `ret a64 w64 `: 60 steps, 2 states, stops {'stop pc reached': 6}
- `rol a64 w64 r64,imm8:1`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `rol a64 w64 r64,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `setcc a64 w8 r8`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shl a64 w32 r32,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shl a64 w64 r64,cl`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shl a64 w64 r64,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shl a64 w8 r8,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shr a64 w32 r32,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shr a64 w64 r64,cl`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shr a64 w64 r64,imm8:1`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shr a64 w64 r64,imm8:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `shrd a64 w64 r64,r64,cl`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `sub a64 w64 r64,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `sub a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `test a64 w32 r32,r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `test a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `test a64 w8 r8,imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w32 r32,r32`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 m[reg+0],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 m[reg+int],r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 r64,m[reg+idx*1+0]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 r64,m[reg+idx*1+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 r64,m[reg+int]`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w64 r64,r64`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w8 m[reg+idx*1+int],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
- `xor a64 w8 m[reg+int],imm:int`: 60 steps, 2 states, stops {'stop pc reached': 6}
