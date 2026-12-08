| mnemonic | width | masked count | flag | cases | CPU value 1 | rules that hold in every case |
|---|---|---|---|---|---|---|
| and | 8 | - | AF | 180 | 0 | 0 |
| and | 64 | - | AF | 904 | 0 | 0 |
| imul | 64 | - | AF | 284 | 15 | unchanged |
| imul | 64 | - | PF | 284 | 14 | unchanged |
| imul | 64 | - | SF | 284 | 14 | unchanged |
| imul | 64 | - | ZF | 284 | 11 | unchanged |
| or | 32 | - | AF | 404 | 0 | 0 |
| or | 64 | - | AF | 180 | 0 | 0 |
| rol | 8 | 2..w-1 | OF | 56 | 20 | msb(result)^CF |
| rol | 8 | rot>w | OF | 182 | 96 | msb(result)^CF |
| rol | 16 | 2..w-1 | OF | 70 | 20 | msb(result)^CF |
| rol | 16 | rot>w | OF | 168 | 90 | msb(result)^CF |
| rol | 32 | >1 | OF | 168 | 68 | msb(result)^CF |
| rol | 64 | >1 | OF | 1153 | 424 | msb(result)^CF |
| ror | 8 | 2..w-1 | OF | 56 | 22 | msb(result)^msb-1(result) |
| ror | 8 | rot>w | OF | 182 | 58 | msb(result)^msb-1(result) |
| ror | 16 | 2..w-1 | OF | 70 | 26 | msb(result)^msb-1(result) |
| ror | 16 | rot>w | OF | 168 | 48 | msb(result)^msb-1(result) |
| ror | 32 | >1 | OF | 168 | 44 | msb(result)^msb-1(result) |
| ror | 64 | >1 | OF | 224 | 58 | msb(result)^msb-1(result) |
| sar | 8 | 1 | AF | 98 | 98 | 1 |
| sar | 8 | >1 | AF | 238 | 238 | 1 |
| sar | 8 | >1 | OF | 238 | 0 | 0, msb(result)^msb-1(result), msb(input)^msb(result) |
| sar | 16 | 1 | AF | 98 | 98 | 1 |
| sar | 16 | >1 | AF | 238 | 238 | 1 |
| sar | 16 | >1 | OF | 238 | 0 | 0, msb(result)^msb-1(result), msb(input)^msb(result) |
| sar | 32 | 1 | AF | 98 | 98 | 1 |
| sar | 32 | >1 | AF | 168 | 168 | 1 |
| sar | 32 | >1 | OF | 168 | 0 | 0, msb(result)^msb-1(result), msb(input)^msb(result) |
| sar | 64 | 1 | AF | 70 | 70 | 1 |
| sar | 64 | >1 | AF | 224 | 224 | 1 |
| sar | 64 | >1 | OF | 224 | 0 | 0, msb(result)^msb-1(result), msb(input)^msb(result) |
| shl | 8 | 1 | AF | 98 | 98 | 1 |
| shl | 8 | >1 | AF | 598 | 598 | 1 |
| shl | 8 | >1 | CF | 182 | 20 | msb(result)^CF |
| shl | 8 | >1 | OF | 598 | 182 | msb(result)^CF |
| shl | 16 | 1 | AF | 98 | 98 | 1 |
| shl | 16 | >1 | AF | 238 | 238 | 1 |
| shl | 16 | >1 | CF | 168 | 20 | msb(result)^CF |
| shl | 16 | >1 | OF | 238 | 46 | msb(result)^CF |
| shl | 32 | 1 | AF | 98 | 98 | 1 |
| shl | 32 | >1 | AF | 532 | 532 | 1 |
| shl | 32 | >1 | OF | 532 | 194 | msb(result)^CF |
| shl | 64 | 1 | AF | 160 | 160 | 1 |
| shl | 64 | >1 | AF | 829 | 829 | 1 |
| shl | 64 | >1 | OF | 829 | 278 | msb(result)^CF |
| shr | 8 | 1 | AF | 98 | 98 | 1 |
| shr | 8 | >1 | AF | 238 | 238 | 1 |
| shr | 8 | >1 | CF | 182 | 16 | msb(result)^CF |
| shr | 8 | >1 | OF | 238 | 0 | 0, msb(result), msb(result)^msb-1(result) |
| shr | 16 | 1 | AF | 98 | 98 | 1 |
| shr | 16 | >1 | AF | 238 | 238 | 1 |
| shr | 16 | >1 | CF | 168 | 14 | msb(result)^CF |
| shr | 16 | >1 | OF | 238 | 0 | 0, msb(result), msb(result)^msb-1(result) |
| shr | 32 | 1 | AF | 98 | 98 | 1 |
| shr | 32 | >1 | AF | 448 | 448 | 1 |
| shr | 32 | >1 | OF | 448 | 0 | 0, msb(result), msb(result)^msb-1(result) |
| shr | 64 | 1 | AF | 403 | 403 | 1 |
| shr | 64 | >1 | AF | 654 | 654 | 1 |
| shr | 64 | >1 | OF | 654 | 0 | 0, msb(result), msb(result)^msb-1(result) |
| shrd | 64 | 1 | AF | 102 | 102 | 1 |
| shrd | 64 | >1 | AF | 378 | 378 | 1 |
| shrd | 64 | >1 | OF | 378 | 82 | msb(result)^msb-1(result) |
| test | 8 | - | AF | 212 | 0 | 0, msb(input)^msb(result) |
| test | 32 | - | AF | 180 | 0 | 0, msb(input)^msb(result) |
| test | 64 | - | AF | 400 | 0 | 0, msb(input)^msb(result) |
| xor | 32 | - | AF | 244 | 0 | 0 |
| xor | 64 | - | AF | 2435 | 0 | 0 |
