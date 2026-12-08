## Forms: 540 runs, 3 forms

| quantity | count |
|---|---|
| kraken_steps | 5400 |
| model_steps | 5400 |
| undef_steps | 0 |
| leaves | 5400 |
| a_eval_pass | 5400 |
| a_runner_pass | 16200 |
| b_pass | 5400 |
| a_eval_fail | 0 |
| a_runner_fail | 0 |
| b_fail | 0 |
| a_eval_error | 0 |
| a_runner_none | 0 |
| c_demonic | 0 |
| canonsucc_fail | 0 |
| mirror_handle_differ | 0 |
| mirror_eval_differ | 0 |
| mirror_handle_equal | 5400 |
| mirror_eval_equal | 16200 |
| block_equal | 540 |
| block_differ | 0 |
| block_skipped | 0 |
| failures | 0 |
| runs | 540 |
| bad_runs | 0 |
| encodable_not_true | 0 |
| programs_not_run | 0 |
| forms | 3 |

Forms meeting >= 100 steps of the form, >= 10 start states, all 3 choice sources: 3 / 3

(form x flag class) cells meeting the same target: 15 / 15 (class `-` = form neither writes nor reads flags; a form's operand size is part of its key)

Stop reasons: stop pc reached: 540

| form | runs | steps of form | start states | choices | flag classes | bad runs | ms |
|---|---|---|---|---|---|---|---|
| `shl a64 w64 r64,cl` | 144 | 1440 | 48 | 3 | 4 | 0 | 504833 |
| `shr a64 w64 r64,cl` | 252 | 2520 | 84 | 3 | 7 | 0 | 940935 |
| `shrd a64 w64 r64,r64,cl` | 144 | 1440 | 48 | 3 | 4 | 0 | 559319 |
Cells below the target only by the number of choice sources: 0; of these, missing exactly `trivial` or exactly `ones`: 0


### (form x flag class) cells below the target

| form | class | steps | start states | choices |
|---|---|---|---|---|

### Directed runs: steps of the form in the run's target class

| form | in target | steps | % |
|---|---|---|---|
| `shl a64 w64 r64,cl` | 1440 | 1440 | 100 |
| `shr a64 w64 r64,cl` | 2520 | 2520 | 100 |
| `shrd a64 w64 r64,r64,cl` | 1440 | 1440 | 100 |

### Round 1: the 15 zero-count-only cells (cells-pass4.tsv, cnt0 mode, perclass 12, K = 10)

| form | class | before: steps / states / sources | new rows: steps / states / sources |
|---|---|---|---|
| `shl a64 w64 r64,cl` | C0Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shl a64 w64 r64,cl` | C0Z1S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shl a64 w64 r64,cl` | C1Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shl a64 w64 r64,cl` | C1Z1S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C0Z0S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C0Z0S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C0Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z0S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z0S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shr a64 w64 r64,cl` | C1Z1S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C0Z1S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S1O0 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
| `shrd a64 w64 r64,r64,cl` | C1Z1S1O1 | 0 / 0 /  | 360 / 12 / ones,random,trivial |
