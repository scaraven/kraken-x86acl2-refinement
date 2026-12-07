# Gate G-enc: Kraken's printers vs GNU as and LLVM MC vs `Enc.encode`

The gate prints generated Kraken instructions, assembles them with two assemblers and compares
the bytes with the concrete encoder `KrakenRefinement.Enc.encode`. The encoder runs at the same
address with the same label values. Every disagreement is classified.

```
test/genc/setup.sh WORK                     # Lake project: Kraken from this repo, Gen.lean linked
(cd WORK && timeout 2400 lake build genc)
timeout 1800 python3 -I test/genc/drive.py WORK 1 3000   # seed 1, 3000 cases; ~10 s after the build
cp WORK/out/check.txt test/genc/results.txt
```

Tools:
* GNU as 2.42 (Ubuntu binutils) and GNU ld.
* LLVM MC 23.1.1, run through `rustc 1.99.1` `global_asm!` (`rustc_as.sh`), with AT&T or Intel
  syntax.
* GOTPCREL relaxation is off in both.

## Files

* `Gen.lean` (exe `genc`) has two modes.
  * `genc gen SEED N OUT` writes `OUT/cases.json`.
  * `genc check SEED N OUT` regenerates the same cases and reads the assembled bytes. It
    classifies each case for each (assembler, printer) pair and prints the result.
* `drive.py` writes one assembly file per (assembler, printer) pair, with one section per case:
  `cN_b: .org 0x7f+k; int3; cN_s: <text>; cN_e: .org 0x100; cN_f:`.
  * When the assembler or the linker rejects a case, the case is dropped and the file is
    assembled again.
  * The file is linked with GNU ld (`-Ttext=0x400000 --no-relax`), so `ext@GOTPCREL` gets a real
    GOT slot.
  * The bytes of case N are `[cN_s, cN_e)`.
* `rustc_as.sh` runs LLVM MC on one file. `setup.sh` creates the Lake project.
* `results.txt` holds the output of `genc check 1 3000` (cases.json sha256
  `3a933337…62bad9d`).
* `results-seed2.txt` holds the output of `genc check 2 3000` (`drive.py WORK 2 3000`; cases.json
  sha256 `0ce67c93…6170466`).

## The cases

* **21 directed cases.**
  * #290: `after_current_instruction` in an immediate and in a displacement.
  * #291: a nested right operand.
  * §5.5: `nop n`.
  * Shapes outside the parser image: a rip displacement `int - after`, a rip displacement that is
    a bare label, `.rel (int 5)`, and a GOT slot outside `@GOTPCREL`.
  * Parser-image controls.
* **Seeded random cases**, from a xorshift64* PRNG.
  * 42 operation shapes at all four widths.
  * 8% address size 32.
  * 20% width-less control operations: `jcc`, `jmp`, `call`, `ret`, `nop n`, `.nopalign`, `cld`,
    `std`.
  * Integers come from an extremes list (0, ±1, ±2^7, ±2^15, ±2^31, 2^32, ±2^63, …) or are
    uniform in 8, 32 or 64 bits.
  * 30% of cases are "weird": random `ConstExpr` trees nested on both sides, over numbers, the
    case's labels, `farL`, `before` and `after`. The label coefficient is fixed so that an
    assembler can resolve the tree: 0 or 1 in immediates and displacements, -1 for
    rip-relative, -1 for `rel`.
  * Some forms are invalid on purpose, for example `pushl`, 8-bit `lea` or 32→32 `movsx`. Both
    sides must reject these.
* `roundtrip` records whether `Kraken.X64.Parser.parse (ATT.instr i) = [.instr i]`, that is,
  whether the case is in the parser's image.

## The reference printer

For each case there is one more text, `ref`, which has the same meaning in GNU and LLVM syntax.
It is Kraken's AT&T printer applied to a rewritten AST.
* Each constant is rewritten as a left-nested chain with the same value. Numbers come first,
  then pairs of same-section labels, then `farL`. The printer prints left-nested chains
  correctly, and GNU accepts the chain.
* `before` becomes `cN_s` and `after` becomes `cN_e`.
* `nop n` becomes `.nops n`.
* There is no `ref` text when no assembler spelling exists:
  * a GOT slot outside `x@GOTPCREL(%rip)`;
  * a rip displacement whose label coefficient is not 0 and which is not in the parser's
    `label - after` shape;
  * a `rel` target that is not a plain label.

## Classes (per case and (assembler, printer) pair)

A hint is a choice among equivalent encodings: rel, disp or imm short/long, `swap`, `noAcc`,
`repFirst`, NOP style.

| class | meaning |
|---|---|
| `agree` / `agree(hint)` | the assembled bytes equal `encode` with the default hint, or with another hint |
| `both-reject` | the assembler rejects the text and `encode` gives `none` under every hint |
| `printer` | the bytes differ, but the `ref` text assembles to `encode`'s bytes: the printer changed the meaning |
| `printer(rejected)` | the assembler rejects the printed text, and `ref` assembles to `encode`'s bytes |
| `disagree` | the bytes differ and there is no agreeing `ref` result |
| `enc-none,asm-accepts` | the assembler accepts the text and `encode` gives `none` |
| `asm-rejects` | the assembler rejects the text and `encode` gives bytes, with no agreeing `ref` result |

Each class is split by feature tags. The tags are computed from the AST and name known hazards:
`after(#290)`, `nested(#291)`, `rip-noncanonical`, `rel-noncanonical`, `slot-noncanonical`,
`nop-n(§5.5)`, `aw32`, `imm-oversize`, `disp-oversize`, `setcc-width`, `movx-width`,
`push-width`, `pad>255`.

`doc/evidence/genc.md` maps every class and tag in `results.txt` to a cause: printer bug,
encoder bug, assembler difference, or out of scope.
