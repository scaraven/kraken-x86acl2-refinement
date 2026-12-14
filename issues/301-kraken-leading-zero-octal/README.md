# Issue 301 (I-301): Kraken reads a numeric literal with a leading zero as decimal; GNU as and LLVM MC read it as octal

Status: CONFIRMED (GNU as 2.42 and LLVM MC 23.1.1, Kraken's parser executed at the pin
`scaraven/kraken@f714b538` = AeneasVerif/kraken `main` 5b3a3cbd + PR #274). Found by gate G-parse
(`test/gparse/`, `doc/evidence/gparse.md`). Not filed anywhere. The local number 301 is not
AeneasVerif/kraken#301 (I-1a).

Below is a draft for a new AeneasVerif/kraken issue. Nothing was posted.

---

<!--
DRAFT: a new issue for https://github.com/AeneasVerif/kraken. Not posted.
Duplicate search: not done yet. Before posting, search the open and closed issues for "octal",
"leading zero", "numeric literal", "num token", "0o", "underscore".

Suggested title:
  Parser reads `010` as ten; GNU as and LLVM MC read it as eight (x86-64 and AArch64)

Kraken CONTRIBUTING.md ("Automatically generated content") requires:
  - generated prose in GitHub text goes inside a <details> block;
  - the workflow and the parts it produced are disclosed;
  - the author has reviewed, understood and can defend everything;
  - a human reply gets a human reply.
So, before posting:
  1. Rewrite the visible part above the <details> block in your own words.
  2. Fill in the disclosure line: say what you checked yourself.
  3. Run the reproducer (issues/301-kraken-leading-zero-octal/repro.sh) and compare with repro.out.
  4. Delete this HTML comment.
-->

Kraken's x86-64 and AArch64 parsers read numeric literals with Lean's `num` token, so `010` is ten.
GNU as and LLVM MC read a leading `0` as octal, so `010` is eight. A program whose text says
`movq $010, %rax` is therefore verified with the value 10, and the binary assembled from the same
text loads 8. Kraken also accepts `1_000` and `0o17`, which both assemblers reject.

Compilers rarely emit such literals, so the impact is mostly on hand-written assembly. Possible
fix: in `elabConstExpr` (x86-64) and `evalInt` (AArch64), reject a `num` atom whose source text
has a leading `0` followed by a digit, a `0o` prefix or a `_`, or read the leading-zero form as
octal as the assemblers do.

Disclosure: Claude Code (Claude Opus 5.5) wrote the differential test that found this, the
reproducer and everything inside the details block. I checked: _<fill in>_.

<details>
<summary>generated explanation</summary>

### Where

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

### Related completeness gap (AArch64)

`cmp x0, #-4` is rejected by Kraken (`immediate -4 out of range [0, 4095]`). Both assemblers
accept it as `cmn x0, #4` (`b100101f`); `cmn x0, #4` parses in Kraken.

</details>
