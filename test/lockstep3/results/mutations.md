| suite | mutation | program / form | runs | caught (no R-related leaf) | violated clause of the closest leaf |
|---|---|---|---|---|---|
| forms | `flag:add` | `add a64 w64 r64,r64` | 36 | 36 | R.flags.cf x36 |
| forms | `flag:cmp` | `cmp a64 w64 r64,r64` | 36 | 36 | R.flags.cf x36 |
| forms | `jump:call` | `call a64 w64 rel:label-after` | 36 | 36 | R.pc x36 |
| forms | `jump:jcc` | `jcc a64 w64 label` | 36 | 36 | R.pc x36 |
| forms | `jump:ret` | `ret a64 w64 ` | 36 | 0 |  |
| forms | `store:mov` | `mov a64 w64 m[reg+int],r64` | 36 | 36 | R.dmem x36 |
| forms | `store:push` | `push a64 w64 r64` | 36 | 36 | R.dmem x36 |
| forms | `succ:ret` | `ret a64 w64 ` | 36 | 36 | R.pc x36 |
| xmss | `flag:cmp` | `memcpy` | 12 | 12 | R.flags.cf x12 |
| xmss | `jump:jcc` | `memcpy` | 12 | 12 | R.pc x12 |
| xmss | `store:mov` | `memcpy` | 12 | 12 | R.dmem x12 |
| xmss | `succ:ret` | `memcpy` | 12 | 12 | R.pc x12 |
