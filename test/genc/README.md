# Gate G-enc: Kraken's printers vs GNU as and LLVM MC vs `Enc.encode`

The gate prints generated Kraken instructions, assembles them with two assemblers and compares
the bytes with the concrete encoder `KrakenRefinement.Enc.encode`. The encoder runs at the same
address with the same label values. Every disagreement is classified.

```
test/genc/setup.sh WORK                     # Lake project: Kraken from this repo, Gen.lean linked
(cd WORK && timeout 2400 lake build genc)
timeout 1800 python3 -I test/genc/drive.py WORK 1 3000   # seed 1: 3000 instructions + 600 data words
cp WORK/out/check.txt test/genc/results.txt
python3 -I test/genc/causes.py WORK/out > test/genc/causes.txt   # cause of every non-agreeing row
```

Tools:
* GNU as 2.42 (Ubuntu binutils) and GNU ld.
* LLVM MC 23.1.1, run through `rustc 1.99.1` `global_asm!` (`rustc_as.sh`), with AT&T or Intel
  syntax.
* GOTPCREL relaxation is off in both.

On upstream Kraken (`scaraven/kraken@f714b538`, 2026-12-09; `doc/PORT-KRAKEN-MAIN.md`),
`Gen.lean` defines `hasSlot` itself, since upstream has no `ConstExpr.hasSlot`. The seed-1 run
above (3000 instructions) then reproduces `results.txt` and `causes.txt` byte for byte, apart from
the work directory in two link messages, which `results.txt` writes as `WORK`. The seed-1 mode x
run (below) reproduces `results-x.txt` and `causes-x.txt` byte for byte. The seed-2 runs were not
repeated.

## Files

* `Gen.lean` (exe `genc`) has two modes.
  * `genc gen SEED N OUT` writes `OUT/cases.json`.
  * `genc check SEED N OUT` regenerates the same cases and reads the assembled bytes. It
    classifies each case for each (assembler, printer) pair and prints the result. It also
    writes `OUT/classes.tsv`: one row (variant, case id, class and tags, detail) per case that
    neither agrees nor is rejected by both sides.
* `causes.py OUT` maps every row of `classes.tsv` to one named cause by fixed rules (class,
  tags, variant, case text, assembler message, and for F4, `aw32rip` and data #290 the bytes)
  and prints a count table. A row that no rule matches is printed as `UNMAPPED`; both
  committed runs have none.
* `drive.py` writes one assembly file per (assembler, printer) pair, with one section per case:
  `cN_b: .org 0x7f+k; int3; cN_s: <text>; cN_e: .org 0x100; cN_f:`.
  * When the assembler or the linker rejects a case, the case is dropped and the file is
    assembled again.
  * The file is linked with GNU ld (`-Ttext=0x400000 --no-relax`), so `ext@GOTPCREL` gets a real
    GOT slot.
  * The bytes of case N are `[cN_s, cN_e)`.
* `rustc_as.sh` runs LLVM MC on one file. `setup.sh` creates the Lake project.
* `results.txt` holds the output of `genc check 1 3000` (cases.json sha256
  `c4c20598…388c7215`), `causes.txt` its cause table.
* `results-seed2.txt` holds the output of `genc check 2 3000` (`drive.py WORK 2 3000`; cases.json
  sha256 `3d792ed0…4c440ff9`), `causes-seed2.txt` its cause table.
* `results-addr32.txt` holds the output of `genc check addr32 0` (`drive.py WORK addr32 0`;
  cases.json sha256 `420f46c1…44a63693`): the row set `addr32` of `Gen.lean` (stage E5). First
  the 18 `S_addr32` memory forms at address size 32 × 16 base registers × 4 displacements × with
  and without an index (2304 cases; the indexed rows take each scale 1, 2, 4, 8 in 288 cases),
  then the register-only `…AW` forms `movzx r32, r8/r16/ah..bh` at address size 32 for every
  destination and source (576 cases): 2880 cases, no data cases. 2848 agree under the default
  hint in all six variants; the other 32 (`movzx r8d..r15d, ah..bh`, which need REX and so
  cannot name `ah`..`bh`) are rejected by the encoder and both assemblers (`both-reject`).
  `classes.tsv` is empty and there is no cause table. The result file's "parser-image cases"
  count is 2304, not 2880: the AT&T text of an `…AW` row names no address size, so it parses to
  the `aw = .W64` instruction with the same bytes, and those 576 rows are outside the parser
  image. Selecting the row set does
  not change the seeded sets: `genc gen 1 3000` and `genc gen 2 3000` still give the two
  cases.json hashes above.
* `results-string.txt` holds the output of `genc check string 0` (`drive.py WORK string 0`;
  cases.json sha256 `b0ef27ab…27cbdb58`): the row set `string` of `Gen.lean` (stage E6), the 32
  `S_string` forms (`movs`/`stos`, `rep` and not, widths 8-64, address sizes 64 and 32), no data
  cases. All 32 agree in every variant: under the default hint with GNU as, and with LLVM MC 28
  under the default hint and 4 under another (`agree(hint)`: `rep movsw`/`rep stosw` at both
  address sizes, where LLVM MC emits `f3 66` and the default hint `66 f3`). Selecting the row set
  does not change the seeded sets (`genc gen 1 3000` and `genc gen 2 3000` give the hashes above).
* `classes.tsv` is not committed (about 420 KB per seed); the runs are deterministic, so
  `drive.py` regenerates it.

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
* **Data words** (`Directive.word n e`), `N / 5` of them (600 for N = 3000), with ids
  `N, N+1, …` and their own PRNG stream, so the instruction cases of a seed are the same as
  without them.
  * 16 directed cases: #290 (`L - after`, `after`) and `L - before`; #291 (`10 - (3 - 1)`,
    `L - (L' + 4)`); parser-image controls (`farL`, `farL - 8`, `L - L'`, `-1`, `0x1234`,
    `-2^63`); a value too large for its width (`.short 300000`); a GOT slot; widths 3 and 16.
  * Random cases: width 1, 2, 4 or 8; a number, `farL` (+ offset), `L - L'`, `L - after`, or
    (40%) a random tree as above with label coefficient 0 or 1.
  * There is no encoder for data. The expected bytes are the little-endian value of
    `ConstExpr.interp` over `[addr, addr + n)`, modulo `2^(8n)`; Kraken itself gives a data word
    a size and no bytes (`Directive.interp` only skips it).
  * Printers: `ATT.directive` and the Intel `ToString Directive`; the reference text is
    `ATT.directive` on the rewritten constant (none for a GOT slot or a width outside 1/2/4/8).
  * Classes: `agree`, `printer`, `printer(rejected)`, `disagree`, `asm-rejects`, as for
    instructions. Tags: `after(#290)`, `nested(#291)`, `slot`, `width`, and `value-oversize`
    (the value, with the linked label values, does not fit `n` bytes signed or unsigned).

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

`causes.py` maps every non-agreeing case to a cause (printer bug, assembler or linker
difference, out of scope); a case none of them explains, such as an encoder bug, stays
`UNMAPPED`; `doc/evidence/genc.md` explains each cause.

## Stage E1

`e1/as_check.py` assembles each distinct instruction text of `test/hw/e1/run.out` with GNU as
and compares the bytes with the `Enc.enc` bytes the hardware run used (default hint):
`python3 -I test/genc/e1/as_check.py test/hw/e1/run.out WORK > test/genc/e1/as_check.out`
(61 texts, all agree). `Gen.lean` already generates `adc`/`sbb` and the other E1 operations; it
was not rerun for E1, and LLVM MC was not run on the E1 texts.

## Extension stages (EXTEND-ABC §5.3), in short

G-enc rows were added for the encoder paths the extension changed or first exercised: the row
sets `addr32` (E5) and `string` (E6) above, GNU as on the E1 texts (below), and mode x for the
extended encoder `encodeX` (E9, below). Stages E2, E3, E4, E7, E8 and E11 used `Enc.enc` paths
that the seeded generator already draws and added no rows (E3, E7, E8 and E11 compared their
witness programs' bytes with GNU as instead); stages E10 and E12-E15 left `encodeX` unchanged,
and mode x already covers their forms.

## Mode x (stage E9): SSE, VEX and `mulx` against `encodeX`

```
test/genc/setup.sh WORK                 # links Encoder/Vex.lean too
(cd WORK && timeout 2400 lake build genc)
timeout 1800 python3 -I test/genc/drive.py WORK 1 3000 x   # results in WORK/outx
cp WORK/outx/check.txt test/genc/results-x.txt
python3 -I test/genc/causes.py WORK/outx > test/genc/causes-x.txt
```

`genc genx`/`checkx` (driven by `drive.py ... x`) build their own cases (`genCasesX`: 42
directed, then random) and compare with `encodeX` (`KrakenRefinement/Encoder/Vex.lean`) under
`hintsToTryX` (every scalar hint, without and with `vex3`). The scalar mode is unchanged: its
cases, seeds and outputs are the same as before E9. Its cause tables (`causes.txt`,
`causes-seed2.txt`) gain one legend line, `evex`, because `causes.py` prints every cause's legend;
the counts are unchanged.
* Forms: `movups`, `movaps`, `movdqu`, `movdqa` (xmm; r,r · r,m · m,r), `paddd`, `pshufd`
  (xmm; r,r · r,m), `vmovups`, `vmovdqu` (xmm and ymm; r,r · r,m · m,r, the ymm stores
  included), `vpaddd` (xmm and ymm; r,r,r · r,r,m), `vzeroupper`, `mulx` (32 and 64 bits; r · m).
* Registers 0-15 (VEX.R/X/B, so `c5` and `c4`); each vector register is drawn from 16-31 with
  probability 4% (`genMm`), so about 6% of the random cases contain one (seed 1: 176 of 2958;
  seed 2: 158). Those have no SSE or VEX encoding, the assemblers emit EVEX, `encodeX` gives `none` (cause `evex`). Memory
  operands use the scalar `genMem` (rip, SIB at every scale, absolute, disp classes); 8% of the
  cases use address size 32. No "weird" constants; no data words.
* `checkx` prints, per variant, the class counts and a per-form table (cases, agreeing cases).
* Results: `results-x.txt`/`causes-x.txt` (seed 1, cases.json sha256 `10142b4b…34ad8cf3`) and
  `results-x-seed2.txt`/`causes-x-seed2.txt` (seed 2, `a6313f54…5341d9de8`).
* Assemblers never choose `c4` where `c5` would do, so the random rows never select `vex3`, and
  `genPshufImm` draws 0..255 only. `x/Vex3.lean` has 12 fixed rows for both: ten `{vex3}` texts
  (map `0f` and `0f38`, VEX.R/X/B set, SIB, `mulx` 32 and 64 with memory) and two negative
  `pshufd` immediates. `python3 -I test/genc/x/vex3_check.py WORK2 > test/genc/x/vex3_check.out`
  (repo root, after `lake build KrakenRefinement.Encoder.Vex KrakenRefinement.Encoder.Hints`)
  assembles each text alone with GNU as and LLVM MC and compares: 12 of 12 agree.

## Stage S1: the encoder arms for the operations upstream Kraken added

`s1/Rows.lean` prints one row per text (`text|bytes|alternatives`, the alternatives being the
bytes under the hints `swap`, `noAcc`, `vex3` and `swap` with `vex3`): `tzcnt`, `lzcnt`,
`popcnt`, `bsr` (16/32/64 bits, register pairs, nine memory forms, address size 32), `xchg`
(8-64 bits, register pairs including `ah`..`bh` and `sil`/`r8b`, memory), `rorx`, `shlx`, `shrx`,
`sarx` (register triples, memory, `{vex3}`, immediates 255 and -1) and `vmovaps`/`vmovdqa`
(xmm and ymm register-register, loads, stores, `{vex3}`).
`python3 -I test/genc/s1/check.py WORKDIR > test/genc/s1/check.out` (repo root, after
`lake build KrakenRefinement.Encoder.Vex KrakenRefinement.Encoder.Hints`) assembles each text
alone with GNU as and LLVM MC. Of 919 rows: GNU 855 agree, 32 agree under another hint, 32
rejected by both; LLVM 732, 155, 32; no row differs. The rows rejected by both are the
encoder's `none` cases, such as 8-bit `xchg` mixing `ah`..`bh` with a REX register.

## Round 2 stage S3: `bt`, `bts`, `btc` fixed rows

`s3/Bit.lean` prints 3,600 rows (`bt`, `bts`, `btc` x W64/W32/W16 x 16 base registers x (16
offset registers + the immediates 0, 1, 7, 31, 63, 127, 255, -1, -128)) as Kraken's AT&T text
and `Enc.encodeAt`'s bytes; `btc` gained its encoder arm (`Enc.btcOp`) in S3.
`python3 -I test/genc/s3/bit_check.py WORK > test/genc/s3/bit_check.out` assembles them with GNU
as and LLVM MC (`rustc_as.sh`). Result: the encoder encodes all 3,600; LLVM MC agrees on all
3,600; GNU as agrees on 3,312 and rejects the 288 rows with a negative immediate (its `bt*` imm8
is unsigned).
