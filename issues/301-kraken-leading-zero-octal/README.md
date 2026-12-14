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
evaluating a verbatim copy of `getAsmNat`). The draft below reports only that residual gap.

Below is a draft for a new AeneasVerif/kraken issue (residual spellings only). Nothing was posted.
Duplicate search (2026-12-14): no open or closed issue covers `08`, `_` or `0o`.

---

**Title:** Parsers accept number spellings that GNU as and LLVM reject (`08`, `09`, `1_000`, `0o17`)

<!-- your own text here -->

---

<details>
<summary>Generated report (written with Claude Code)</summary>

## Summary

#217, #354 and 5b0489cc made both parsers read a leading `0` as octal, as GNU as does. One gap remains in `getAsmNat` (`Kraken/Parser.lean:53`): when the digits after the `0` are not all octal, it falls back to Lean's `n.getNat`. Lean's `num` token also accepts `_` separators and the `0o` prefix. So Kraken assigns a value to text that both assemblers reject:

| text | Kraken (main 2d43729d `getAsmNat`) | GNU as 2.42 | LLVM MC (clang 23.1.1) |
|---|---|---|---|
| `$08` / `#08` | 8 | error: junk `8' after expression | error: invalid octal number |
| `$09` / `#09` | 9 | error | error: invalid octal number |
| `$1_000` / `#1_000` | 1000 | error: junk `_000' | error: unexpected token |
| `$0o17` / `#0o17` | 15 | error: junk `o17' | error: unexpected token |
| `$010` (for comparison) | 8 | 8 | 8 |
| `$0b101` (for comparison) | 5 | 5 | 5 |

The same results hold for x86 (`movq $v, %rax`) and AArch64 (`add x0, x1, #v`).

This is not a silent miscompilation. A proof about such a program is about a text that no assembler builds, which is the same kind of point as the power-of-two `.align` remark in #303.

## Reproducer

```
printf 'movq $08, %%rax\n' > x.s && as --64 x.s           # Error: junk `8' after expression
printf 'add x0, x1, #08\n' > a.s && aarch64-linux-gnu-as a.s   # Error: unexpected characters ...
```

The Kraken column comes from evaluating `getAsmNat`, copied verbatim from main (`getAsmNat-main.lean`, output `getAsmNat-main.out`), on each literal: `010 ↦ 8, 08 ↦ 8, 09 ↦ 9, 0o17 ↦ 15, 0b101 ↦ 5, 1_000 ↦ 1000`.

## Possible change

In `getAsmNat`, throw on a leading `0` followed by a non-octal digit, and on `_` and `0o`. The accepted forms would then be exactly the assemblers' decimal, `0x`, `0b` and octal forms.

## Context

Found while building a text-level differential of Kraken's parsers against GNU as and LLVM MC. It generates assembler text rather than printing ASTs, and uses an encoder proved against a reference ISA model.

</details>

---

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
