## Forms: 1170 runs, 7 forms

| quantity | count |
|---|---|
| kraken_steps | 11700 |
| model_steps | 11700 |
| undef_steps | 7110 |
| leaves | 29610 |
| a_eval_pass | 11700 |
| a_runner_pass | 35100 |
| b_pass | 11700 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 0 |
| c_demonic | 4045 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 11700 |
| mirror_eval_equal | 35100 |
| block_equal | 1170 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 1170 |
| programs_not_run | 0 |
| forms | 7 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 7 / 7

(form x flag class) cells meeting the same target: 18 / 34 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: stop pc reached: 1170

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `add a64 w64 r64,imm:int` | 90 | 900 | 30 | 3 | 1 | 0 | 195242 |
| `cmp a64 w64 r64,imm:int` | 90 | 900 | 30 | 3 | 2 | 0 | 193815 |
| `shl a64 w64 r64,cl` | 180 | 1800 | 60 | 3 | 7 | 0 | 332297 |
| `shl a64 w64 r64,imm8:int` | 180 | 1800 | 60 | 3 | 2 | 0 | 375983 |
| `shr a64 w64 r64,cl` | 360 | 3600 | 120 | 3 | 9 | 0 | 780943 |
| `shrd a64 w64 r64,r64,cl` | 180 | 1800 | 60 | 3 | 12 | 0 | 369745 |
| `sub a64 w64 r64,imm:int` | 90 | 900 | 30 | 3 | 1 | 0 | 195455 |
Cells below the target only by the number of choice sources: 4; of these, missing exactly `trivial` or exactly `ones`: 4


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|
| `cmp a64 w64 r64,imm:int` | C0Z0S0O1 | 3 | 1 | ones,random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S0O0 | 6 | 2 | ones,random,trivial |
| `shl a64 w64 r64,cl` | C1Z0S1O0 | 51 | 13 | ones,random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O0 | 890 | 60 | random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O1 | 910 | 60 | ones,random |
| `shr a64 w64 r64,cl` | C0Z1S0O1 | 310 | 48 | ones,random |
| `shr a64 w64 r64,cl` | C1Z1S0O0 | 22 | 10 | ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S0O1 | 8 | 5 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C0Z0S1O0 | 30 | 10 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z0S1O1 | 72 | 12 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O0 | 67 | 27 | random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S0O1 | 65 | 27 | ones,random |
| `shrd a64 w64 r64,r64,cl` | C1Z0S0O1 | 27 | 8 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z0S1O0 | 36 | 8 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z0S1O1 | 84 | 15 | ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O0 | 307 | 29 | random,trivial |

### Directed runs: steps of the form in the run's target class

| form | in target | steps | % |
|---|---|---|---|
| `add a64 w64 r64,imm:int` | 900 | 900 | 100 |
| `cmp a64 w64 r64,imm:int` | 897 | 900 | 99 |
| `shl a64 w64 r64,cl` | 700 | 1800 | 38 |
| `shl a64 w64 r64,imm8:int` | 904 | 1800 | 50 |
| `shr a64 w64 r64,cl` | 1290 | 3600 | 35 |
| `shrd a64 w64 r64,r64,cl` | 749 | 1800 | 41 |
| `sub a64 w64 r64,imm:int` | 900 | 900 | 100 |

### Pass 3: the eight short cells (`cells-pass3.tsv`, ext mode, perclass 30, K = 10)

Steps of the form landing in the cell, start states (seeds) and choice sources. "Before" = random
rows (`forms.jsonl.gz`) + directed rows (`directed.jsonl.gz`); "ext" = the rows of this file.

| form | class | before: steps / states / sources | pass-3 ext rows: steps / states / sources |
|---|---|---|---|
| `add a64 w64 r64,imm:int` | C1Z0S0O1 | 3 / 1 / ones,random,trivial | 900 / 30 / ones,random,trivial |
| `cmp a64 w64 r64,imm:int` | C1Z0S1O1 | 6 / 2 / ones,random,trivial | 897 / 30 / ones,random,trivial |
| `sub a64 w64 r64,imm:int` | C1Z0S1O1 | 3 / 1 / ones,random,trivial | 900 / 30 / ones,random,trivial |
| `shl a64 w64 r64,cl` | C1Z1S0O0 | 58 / 6 / random,trivial | 700 / 41 / ones,random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O0 | 59 / 21 / random,trivial | 890 / 60 / random,trivial |
| `shl a64 w64 r64,imm8:int` | C1Z1S0O1 | 67 / 21 / ones,random | 910 / 60 / ones,random |
| `shr a64 w64 r64,cl` | C0Z1S1O1 | 30 / 1 / ones,random,trivial | 1290 / 43 / ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 45 / 3 / ones,random,trivial | 749 / 44 / ones,random,trivial |

`cl` forms, split by the program's count (recomputed from each row's seed with
`genDirected … true`; the regenerated source text matches the stored one in all 240 programs):

| form | class | count ≡ 0 mod 64 (flags kept): steps / states | count ≢ 0: steps / states |
|---|---|---|---|
| `shl a64 w64 r64,cl` | C1Z1S0O0 | 150 / 5 | 550 / 36 |
| `shr a64 w64 r64,cl` | C0Z1S1O1 | 1290 / 43 | 0 / 0 |
| `shrd a64 w64 r64,r64,cl` | C1Z1S0O1 | 450 / 15 | 299 / 29 |

`shr r64,cl` C0Z1S1O1 can only arise from a zero count (a nonzero count gives ZF=1 only with SF=0).
For `shl r64,cl` C1Z1S0O0 and `shrd` C1Z1S0O1 the third choice source comes only from count-0
programs; the nonzero-count steps alone meet steps and states, and their OF is architecturally
undefined, so they are choice-limited like the 81 cells of pass 2.
