## Mutation self-test (rows: mutations.jsonl.gz)

| suite | mutation | program / form | runs | caught | violated clause of the closest leaf, or failure kind |
|---|---|---|---|---|---|
| forms | `flag:add` | `add a64 w64 r64,r64` | 36 | 36 | R.flags.cf x36 |
| forms | `flag:cmp` | `cmp a64 w64 r64,r64` | 36 | 36 | R.flags.cf x36 |
| forms | `jump:call` | `call a64 w64 rel:label-after` | 36 | 36 | R.pc x36 |
| forms | `jump:jcc` | `jcc a64 w64 label` | 36 | 36 | R.pc x36 |
| forms | `jump:ret` | `ret a64 w64 ` | 36 | 0 |  |
| forms | `merr:add` | `add a64 w64 r64,r64` | 36 | 36 | (b) model error where Kraken steps x36 |
| forms | `mframe:add` | `add a64 w64 r64,r64` | 36 | 36 | (b) Frame fails x36 |
| forms | `store:mov` | `mov a64 w64 m[reg+int],r64` | 36 | 36 | R.dmem x36 |
| forms | `store:push` | `push a64 w64 r64` | 36 | 36 | R.dmem x36 |
| forms | `succ:ret` | `ret a64 w64 ` | 36 | 36 | R.pc x36 |
| xmss | `flag:cmp` | `memcpy` | 12 | 12 | R.flags.cf x12 |
| xmss | `jump:jcc` | `memcpy` | 12 | 12 | R.pc x12 |
| xmss | `merr:cmp` | `memcpy` | 12 | 12 | (b) model error where Kraken steps x12 |
| xmss | `mframe:mov` | `memcpy` | 12 | 12 | (b) Frame fails x12 |
| xmss | `store:mov` | `memcpy` | 12 | 12 | R.dmem x12 |
| xmss | `succ:ret` | `memcpy` | 12 | 12 | R.pc x12 |
