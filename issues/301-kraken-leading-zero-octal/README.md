# Issue 301 (I-301): Kraken reads a numeric literal with a leading zero as decimal; GNU as and LLVM MC read it as octal

Status: CONFIRMED (GNU as 2.42 and LLVM MC 23.1.1, Kraken's parser executed at the pin
`scaraven/kraken@f714b538` = AeneasVerif/kraken `main` 5b3a3cbd + PR #274). Found by gate G-parse
(`test/gparse/`, `doc/evidence/gparse.md`). Not filed anywhere. The local number 301 is not
AeneasVerif/kraken#301 (I-1a).

**Fixed upstream after our pin.** AeneasVerif/kraken#217 (x86-64, merged 2026-12-09), #354
(merged 2026-12-11) and commit 5b0489cc ("AArch64: read a leading 0 as octal") make both parsers
read a leading `0` as octal through `getAsmNat` (`Kraken/Parser.lean:53` on main 2d43729d). The
misreading of `010` is therefore present only at our pin f714b538. What remains on main: when the
digits after the `0` are not all octal, `getAsmNat` falls back to `n.getNat`, so `08` = 8, `09` = 9,
`1_000` = 1000 and `0o17` = 15, all of which GNU as 2.42 and LLVM MC 23.1.1 reject (checked by
evaluating a verbatim copy of `getAsmNat`). 

**Dropped (2026-12-15): not to be filed.** The leading-zero misreading is fixed upstream; the
residual spellings were judged not worth an issue. The record below is kept.

## Record: the finding at our pin f714b538 (written with Claude Code)

### Where (at the pin)

At AeneasVerif/kraken `main` 5b3a3cbd:

* x86-64: `syntax num : x64_const` (`Kraken/X64/Parser/Syntax.lean:22`); `elabConstExpr` takes
  `n.getNat` (`Kraken/X64/Parser/Elab.lean:164-166`).
* AArch64: `syntax num : aarch64_int` (`Kraken/AArch64/Parser/Syntax.lean:50`); `evalInt` takes
  `n.getNat` (`Kraken/AArch64/Parser/Elab.lean:635-637`).

Lean's `num` token reads `010` as 10, `0o17` as 15 and `1_000` as 1000.

### Kraken against the assemblers

`repro.sh` runs `Kraken.X64.Parser.parse` and `Kraken.AArch64.Parser.parse` (`X64.lean`,
`AArch64.lean`) and assembles the same lines with GNU as 2.42 (`as --64`, `aarch64-linux-gnu-as`)
and LLVM MC 23.1.1 (`clang -c -x assembler`). Output: `repro.out`.

| line | Kraken | GNU as | LLVM MC |
|---|---|---|---|
| `movq $010, %rax` | `mov` with `ConstExpr.int64 10` | `48 c7 c0 08 00 00 00` (`$0x8`) | `48 c7 c0 08 00 00 00` |
| `movq $1_000, %rax` | 1000 | rejected (`junk '_000' after expression`) | rejected |
| `movq $0o17, %rax` | 15 | rejected (`junk 'o17' after expression`) | rejected |
| `add x0, x1, #010` | `ADD_e` with immediate 10 | `91002020` (`#0x8`) | `91002020` |
| `mov x0, #010` | `MOVZ` with 10 | `d2800100` (`#0x8`) | `d2800100` |
| `add x0, x1, #1_000` | 1000 | rejected | rejected |
| `add x0, x1, #0o17` | 15 | rejected | rejected |

For the x86-64 line, the encoder of our refinement project
(`KrakenRefinement.Enc.encodeAtX`, which is proved against ACL2 x86isa) encodes Kraken's AST to
`48 c7 c0 0a 00 00 00`; the two assemblers emit `48 c7 c0 08 00 00 00`, which differs in one byte
(the immediate).

The same holds wherever a literal appears: displacements, data words, `.align 010` (Kraken: 10,
the assemblers: 8) and scales (`(%rax,%rbx,010)`: Kraken rejects scale 10, the assemblers read 8).
In the differential test's two seed runs of 200,000 generated x86-64 lines each, 9,100 (line,
assembler) rows disagree this way, checked on bytes or, for lines our encoder does not cover, by
running the assembler's bytes on the CPU against Kraken's interpreter. No other disagreement was
found.
