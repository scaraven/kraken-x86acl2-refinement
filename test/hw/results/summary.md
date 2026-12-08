## Totals per suite

| suite | vectors | agree | MODEL WRONG | KRAKEN WRONG | COMMON-MODE | other | setup-failure |
|---|---|---|---|---|---|---|---|
| directed | 6385 | 6385 | 0 | 0 | 0 | 0 | 0 |
| forms | 11809 | 11808 | 0 | 0 | 1 | 0 | 0 |
| sweep | 9528 | 9092 | 436 | 0 | 0 | 0 | 0 |
| xmss | 14803 | 14803 | 0 | 0 | 0 | 0 | 0 |
| all | 42525 | 42088 | 436 | 0 | 1 | 0 | 0 |

## Census forms (90 keys of test/census/results/forms-llvm.tsv)

Vectors whose instruction has the form key, over all suites (`nop` and `ret` helpers of the
generated programs included under their own keys).

| form | vectors | forms suite | directed | sweep | xmss | non-agree |
|---|---|---|---|---|---|---|
| `cmp a64 w8 m[reg+int],imm:int` | 260 | 120 | 140 | 0 | 0 | 0 |
| `xor a64 w8 m[reg+idx*1+int],imm:int` | 184 | 120 | 60 | 0 | 4 | 0 |
| `xor a64 w8 m[reg+int],imm:int` | 181 | 120 | 60 | 0 | 1 | 0 |
| `xor a64 w64 m[reg+int],r64` | 219 | 120 | 60 | 0 | 39 | 0 |
| `xor a64 w64 m[reg+0],r64` | 194 | 120 | 60 | 0 | 14 | 0 |
| `cmp a64 w64 r64,imm:int` | 475 | 120 | 120 | 0 | 235 | 0 |
| `add a64 w64 r64,imm:int` | 1262 | 120 | 120 | 0 | 1022 | 0 |
| `sub a64 w64 r64,imm:int` | 276 | 120 | 120 | 0 | 36 | 0 |
| `test a64 w8 r8,imm:int` | 212 | 120 | 60 | 0 | 32 | 0 |
| `and a64 w64 r64,imm:int` | 184 | 120 | 60 | 0 | 4 | 0 |
| `and a64 w8 r8,imm:int` | 180 | 120 | 60 | 0 | 0 | 0 |
| `or a64 w32 r32,imm:int` | 160 | 120 | 40 | 0 | 0 | 0 |
| `cmp a64 w32 r32,imm:int` | 260 | 120 | 140 | 0 | 0 | 0 |
| `xor a64 w64 r64,m[reg+int]` | 399 | 120 | 60 | 0 | 219 | 0 |
| `xor a64 w64 r64,m[reg+idx*1+int]` | 195 | 120 | 60 | 0 | 15 | 0 |
| `xor a64 w64 r64,m[reg+idx*1+0]` | 192 | 120 | 60 | 0 | 12 | 0 |
| `xor a64 w64 r64,r64` | 1649 | 120 | 60 | 0 | 1469 | 0 |
| `and a64 w64 r64,r64` | 720 | 120 | 60 | 0 | 540 | 0 |
| `xor a64 w32 r32,r32` | 244 | 120 | 60 | 0 | 64 | 0 |
| `add a64 w64 r64,r64` | 336 | 120 | 180 | 0 | 36 | 0 |
| `cmp a64 w64 r64,r64` | 1580 | 120 | 140 | 0 | 1320 | 0 |
| `test a64 w64 r64,r64` | 400 | 120 | 60 | 0 | 220 | 0 |
| `sub a64 w64 r64,r64` | 284 | 120 | 140 | 0 | 24 | 0 |
| `or a64 w32 r32,r32` | 244 | 120 | 60 | 0 | 64 | 0 |
| `test a64 w32 r32,r32` | 180 | 120 | 60 | 0 | 0 | 0 |
| `add a64 w32 r32,r32` | 300 | 120 | 180 | 0 | 0 | 0 |
| `or a64 w64 r64,r64` | 180 | 120 | 60 | 0 | 0 | 0 |
| `call a64 w64 r64` | 136 | 120 | 0 | 0 | 16 | 0 |
| `call a64 w64 rel:label-after` | 134 | 120 | 0 | 0 | 14 | 0 |
| `call a64 w64 m[rip+got-after]` | 128 | 120 | 0 | 0 | 8 | 0 |
| `jcc a64 w64 label` | 1596 | 120 | 320 | 0 | 1156 | 0 |
| `jmp a64 w64 rel:label-after` | 144 | 120 | 0 | 0 | 24 | 0 |
| `ret a64 w64 ` | 527 | 480 | 0 | 0 | 47 | 0 |
| `cmovcc a64 w64 r64,r64` | 452 | 120 | 320 | 0 | 12 | 0 |
| `imul a64 w64 r64,r64` | 284 | 120 | 160 | 0 | 4 | 0 |
| `lea a64 w64 r64,m[reg+int]` | 340 | 120 | 0 | 0 | 220 | 0 |
| `lea a64 w64 r64,m[reg+idx*1+0]` | 312 | 120 | 0 | 0 | 192 | 0 |
| `lea a64 w32 r32,m[reg+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `lea a64 w64 r64,m[rip+label-after]` | 146 | 120 | 0 | 0 | 26 | 0 |
| `lea a64 w64 r64,m[reg+idx*1+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `lea a64 w32 r32,m[reg+idx*2+0]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 m[reg+int],imm:0` | 124 | 120 | 0 | 0 | 4 | 0 |
| `mov a64 w8 m[reg+int],imm:int` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 m[reg+int],imm:int` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w16 m[reg+int],imm:0` | 124 | 120 | 0 | 0 | 4 | 0 |
| `mov a64 w8 m[reg+0],imm:0` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w8 m[reg+0],imm:int` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 m[reg+int],r64` | 1186 | 120 | 0 | 0 | 1066 | 0 |
| `mov a64 w64 m[reg+0],r64` | 138 | 120 | 0 | 0 | 18 | 0 |
| `mov a64 w8 m[reg+int],r8` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w32 m[reg+int],r32` | 124 | 120 | 0 | 0 | 4 | 0 |
| `mov a64 w16 m[reg+int],r16` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 m[reg+idx*1+int],r64` | 296 | 120 | 0 | 0 | 176 | 0 |
| `mov a64 w64 m[reg+idx*1+0],r64` | 890 | 120 | 0 | 0 | 770 | 0 |
| `mov a64 w8 m[reg+idx*1+0],r8` | 653 | 120 | 0 | 0 | 533 | 0 |
| `mov a64 w32 m[reg+0],r32` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w8 m[reg+0],r8` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w32 r32,imm:int` | 150 | 120 | 0 | 0 | 30 | 0 |
| `mov a64 w64 r64,imm:int` | 124 | 120 | 0 | 0 | 4 | 0 |
| `mov a64 w64 r64,m[reg+int]` | 1296 | 120 | 0 | 0 | 1176 | 0 |
| `mov a64 w64 r64,m[reg+0]` | 156 | 120 | 0 | 0 | 36 | 0 |
| `mov a64 w64 r64,m[rip+got-after]` | 138 | 120 | 0 | 0 | 18 | 0 |
| `mov a64 w32 r32,m[reg+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 r64,m[reg+idx*1+0]` | 513 | 111 | 0 | 0 | 402 | 1 |
| `mov a64 w32 r32,m[reg+0]` | 124 | 120 | 0 | 0 | 4 | 0 |
| `mov a64 w64 r64,m[reg+idx*1+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `mov a64 w64 r64,r64` | 1157 | 120 | 0 | 0 | 1037 | 0 |
| `mov a64 w32 r32,r32` | 184 | 120 | 0 | 0 | 64 | 0 |
| `movzx8 a64 w32 r32,m[reg+idx*1+0]` | 521 | 120 | 0 | 0 | 401 | 0 |
| `movzx8 a64 w32 r32,m[reg+idx*1+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `movzx16 a64 w32 r32,m[reg+int]` | 120 | 120 | 0 | 0 | 0 | 0 |
| `movzx8 a64 w32 r32,r8` | 124 | 120 | 0 | 0 | 4 | 0 |
| `nopalign a64 w64 16,none` | 116 | 80 | 0 | 0 | 36 | 0 |
| `setcc a64 w8 r8` | 440 | 120 | 320 | 0 | 0 | 0 |
| `shr a64 w64 r64,cl` | 476 | 120 | 160 | 196 | 0 | 0 |
| `shl a64 w64 r64,cl` | 556 | 120 | 240 | 196 | 0 | 0 |
| `rol a64 w64 r64,imm8:1` | 594 | 120 | 320 | 14 | 140 | 0 |
| `shr a64 w64 r64,imm8:1` | 254 | 120 | 120 | 14 | 0 | 0 |
| `rol a64 w64 r64,imm8:int` | 1125 | 120 | 320 | 196 | 489 | 0 |
| `shr a64 w64 r64,imm8:int` | 540 | 120 | 160 | 260 | 0 | 0 |
| `shr a64 w32 r32,imm8:int` | 604 | 120 | 160 | 324 | 0 | 0 |
| `shl a64 w32 r32,imm8:int` | 688 | 120 | 240 | 324 | 4 | 0 |
| `shl a64 w64 r64,imm8:int` | 620 | 120 | 240 | 260 | 0 | 0 |
| `shl a64 w8 r8,imm8:int` | 712 | 120 | 240 | 352 | 0 | 0 |
| `shrd a64 w64 r64,r64,cl` | 556 | 120 | 240 | 196 | 0 | 0 |
| `pop a64 w64 r64` | 196 | 120 | 0 | 0 | 76 | 0 |
| `push a64 w64 r64` | 276 | 120 | 0 | 0 | 156 | 0 |
| `not a64 w64 r64` | 651 | 120 | 0 | 0 | 531 | 0 |
| `inc a64 w64 r64` | 811 | 120 | 160 | 0 | 531 | 0 |
| `inc a64 w8 r8` | 280 | 120 | 160 | 0 | 0 | 0 |

Census forms with no vector: 0 []

Forms outside the census that have vectors (51): `nop a64 w64 ` (863), `rol a64 w16 r16,cl` (238), `rol a64 w16 r16,imm8:1` (14), `rol a64 w16 r16,imm8:int` (224), `rol a64 w32 r32,cl` (196), `rol a64 w32 r32,imm8:1` (14), `rol a64 w32 r32,imm8:int` (196), `rol a64 w64 r64,cl` (196), `rol a64 w8 r8,cl` (238), `rol a64 w8 r8,imm8:1` (14), `rol a64 w8 r8,imm8:int` (224), `ror a64 w16 r16,cl` (238), `ror a64 w16 r16,imm8:1` (14), `ror a64 w16 r16,imm8:int` (224), `ror a64 w32 r32,cl` (196), `ror a64 w32 r32,imm8:1` (14), `ror a64 w32 r32,imm8:int` (196), `ror a64 w64 r64,cl` (196), `ror a64 w64 r64,imm8:1` (14), `ror a64 w64 r64,imm8:int` (196), `ror a64 w8 r8,cl` (238), `ror a64 w8 r8,imm8:1` (14), `ror a64 w8 r8,imm8:int` (224), `sar a64 w16 r16,cl` (238), `sar a64 w16 r16,imm8:1` (14), `sar a64 w16 r16,imm8:int` (224), `sar a64 w32 r32,cl` (196), `sar a64 w32 r32,imm8:1` (14), `sar a64 w32 r32,imm8:int` (196), `sar a64 w64 r64,cl` (196), `sar a64 w64 r64,imm8:1` (14), `sar a64 w64 r64,imm8:int` (196), `sar a64 w8 r8,cl` (238), `sar a64 w8 r8,imm8:1` (14), `sar a64 w8 r8,imm8:int` (224), `shl a64 w16 r16,cl` (238), `shl a64 w16 r16,imm8:1` (14), `shl a64 w16 r16,imm8:int` (224), `shl a64 w32 r32,cl` (196), `shl a64 w32 r32,imm8:1` (14), `shl a64 w64 r64,imm8:1` (14), `shl a64 w8 r8,cl` (238), `shl a64 w8 r8,imm8:1` (14), `shr a64 w16 r16,cl` (238), `shr a64 w16 r16,imm8:1` (14), `shr a64 w16 r16,imm8:int` (224), `shr a64 w32 r32,cl` (196), `shr a64 w32 r32,imm8:1` (14), `shr a64 w8 r8,cl` (238), `shr a64 w8 r8,imm8:1` (14), `shr a64 w8 r8,imm8:int` (224)

## Operand sizes

| size | vectors |
|---|---|
| w16 | 2624 |
| w32 | 6265 |
| w64 | 27778 |
| w8 | 5858 |

## Shift and rotate count sweep

| mnemonic | width | count by | counts | vectors | non-agree |
|---|---|---|---|---|---|
| rol | 8 | cl | 0, 1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 56 |
| rol | 8 | imm | 0, 1, 2, 7, 8, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 66 |
| rol | 16 | cl | 0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 46 |
| rol | 16 | imm | 0, 1, 2, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 46 |
| rol | 32 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| rol | 32 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| rol | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| rol | 64 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| ror | 8 | cl | 0, 1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 58 |
| ror | 8 | imm | 0, 1, 2, 7, 8, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 68 |
| ror | 16 | cl | 0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 48 |
| ror | 16 | imm | 0, 1, 2, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 48 |
| ror | 32 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| ror | 32 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| ror | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| ror | 64 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| sar | 8 | cl | 0, 1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| sar | 8 | imm | 0, 1, 2, 7, 8, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| sar | 16 | cl | 0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| sar | 16 | imm | 0, 1, 2, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| sar | 32 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| sar | 32 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| sar | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| sar | 64 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| shl | 8 | cl | 0, 1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| shl | 8 | imm | 0, 1, 2, 7, 8, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| shl | 16 | cl | 0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| shl | 16 | imm | 0, 1, 2, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| shl | 32 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| shl | 32 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| shl | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| shl | 64 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| shr | 8 | cl | 0, 1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| shr | 8 | imm | 0, 1, 2, 7, 8, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| shr | 16 | cl | 0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 238 | 0 |
| shr | 16 | imm | 0, 1, 2, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 238 | 0 |
| shr | 32 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| shr | 32 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| shr | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |
| shr | 64 | imm | 0, 1, 2, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255 | 210 | 0 |
| shrd | 64 | cl | 0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257, 320 | 196 | 0 |

## Zero-count immediate shifts (the 28 cells lockstep3 did not observe)

Each vector's start flags are the target class; the count is 0 modulo the count mask, so the
CPU keeps the flags. 'classes' counts the distinct CF/ZF/SF/OF classes the CPU produced.

| form | immediates | vectors | classes on the CPU | CPU class = start class | non-agree |
|---|---|---|---|---|---|
| `shl a64 w32 r32,imm8:int` | [0, 32, 64, 96, 128, 160, 192, 224] | 128 | 16 | 128 | 0 |
| `shl a64 w64 r64,imm8:int` | [0, 64, 128, 192] | 64 | 16 | 64 | 0 |
| `shl a64 w8 r8,imm8:int` | [0, 32, 64, 96, 128, 160, 192, 224] | 128 | 16 | 128 | 0 |
| `shr a64 w32 r32,imm8:int` | [0, 32, 64, 96, 128, 160, 192, 224] | 128 | 16 | 128 | 0 |
| `shr a64 w64 r64,imm8:int` | [0, 64, 128, 192] | 64 | 16 | 64 | 0 |

## leanXMSS vectors (lockstep3's states, sampled by stride)

| spec | start states | vectors | non-agree |
|---|---|---|---|
| finalize | 4 | 2000 | 0 |
| keccak_f | 4 | 2000 | 0 |
| layer_read | 4 | 2380 | 0 |
| memcpy | 4 | 817 | 0 |
| memset | 4 | 584 | 0 |
| update | 4 | 1022 | 0 |
| update_absorb | 4 | 2000 | 0 |
| wots_leaf | 4 | 2000 | 0 |
| xmss_verify | 4 | 2000 | 0 |

## Non-agree vectors, grouped

| class | form | model differs on | Kraken differs on | vectors | example (tag/id: text) |
|---|---|---|---|---|---|
| COMMON-MODE | `mov a64 w64 r64,m[reg+idx*1+0]` | model faults, hardware does not | Kraken failure leaf reachable, hardware steps | 1 | forms-3/300: `movq (%rsp,%r13,1), %rcx` |
| MODEL WRONG | `rol a64 w16 r16,cl` | dest GPR | - | 26 | sweep-12/149: `rolw %cl, %bx` |
| MODEL WRONG | `rol a64 w16 r16,cl` | dest GPR,flag.CF | - | 20 | sweep-10/149: `rolw %cl, %r10w` |
| MODEL WRONG | `rol a64 w16 r16,imm8:int` | dest GPR | - | 30 | sweep-0/156: `rolw $255, %di` |
| MODEL WRONG | `rol a64 w16 r16,imm8:int` | dest GPR,flag.CF | - | 16 | sweep-0/152: `rolw $17, %r11w` |
| MODEL WRONG | `rol a64 w8 r8,cl` | dest GPR | - | 34 | sweep-10/137: `rolb %cl, %dl` |
| MODEL WRONG | `rol a64 w8 r8,cl` | dest GPR,flag.CF | - | 22 | sweep-12/134: `rolb %cl, %r13b` |
| MODEL WRONG | `rol a64 w8 r8,imm8:int` | dest GPR | - | 42 | sweep-0/141: `rolb $31, %bl` |
| MODEL WRONG | `rol a64 w8 r8,imm8:int` | dest GPR,flag.CF | - | 24 | sweep-0/144: `rolb $255, %al` |
| MODEL WRONG | `ror a64 w16 r16,cl` | dest GPR | - | 24 | sweep-10/193: `rorw %cl, %ax` |
| MODEL WRONG | `ror a64 w16 r16,cl` | dest GPR,flag.CF | - | 24 | sweep-10/190: `rorw %cl, %ax` |
| MODEL WRONG | `ror a64 w16 r16,imm8:int` | dest GPR | - | 18 | sweep-0/198: `rorw $63, %ax` |
| MODEL WRONG | `ror a64 w16 r16,imm8:int` | dest GPR,flag.CF | - | 30 | sweep-0/197: `rorw $31, %ax` |
| MODEL WRONG | `ror a64 w8 r8,cl` | dest GPR | - | 24 | sweep-14/181: `rorb %cl, %r15b` |
| MODEL WRONG | `ror a64 w8 r8,cl` | dest GPR,flag.CF | - | 34 | sweep-12/178: `rorb %cl, %dl` |
| MODEL WRONG | `ror a64 w8 r8,imm8:int` | dest GPR | - | 28 | sweep-0/187: `rorb $127, %dl` |
| MODEL WRONG | `ror a64 w8 r8,imm8:int` | dest GPR,flag.CF | - | 40 | sweep-0/185: `rorb $31, %r15b` |

## Annotations

| annotation | vectors |
|---|---|
| model leaves a flag undefined | 15504 |
|   every undefined bit's CPU value given by some source | 15504 |
|   the CPU's undefined bits jointly given by one source | 11901 |
| model fault (every source) | 1 |
| Kraken failure leaf reachable | 1 |

## Mutation self-test

| mutation of every model result | vectors it applies to | caught (not agree) | classes |
|---|---|---|---|
| flag | 42524 | 42524 | {'MODEL WRONG': 42524, 'mutation-not-applicable': 1} |
| store | 5722 | 5722 | {'mutation-not-applicable': 36803, 'MODEL WRONG': 5722} |
| rip | 42524 | 42524 | {'MODEL WRONG': 42524, 'mutation-not-applicable': 1} |

The counts above include the vectors that already differ without mutation (the 436 MODEL WRONG ones), and a catch on those is no evidence; the table below counts only vectors that agree without mutation.

Among the vectors that agree without mutation (the informative count), per mutated item:

| mutation | mutated item | baseline-agree vectors | caught |
|---|---|---|---|
| flag | AF | 4224 | 4224 |
| flag | CF | 6466 | 6466 |
| flag | DF | 6595 | 6595 |
| flag | OF | 5208 | 5208 |
| flag | PF | 6596 | 6596 |
| flag | SF | 6494 | 6494 |
| flag | ZF | 6505 | 6505 |
| store | store | 5722 | 5722 |
| rip | rip | 42088 | 42088 |
