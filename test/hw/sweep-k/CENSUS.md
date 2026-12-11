# Sweep K census: every Kraken instruction shape

This census lists every shape: Kraken constructor × width × operand kind × address size (64 or
32) × register bank. `SweepEmit.lean` enumerates the shapes (`gprShapes`, `avxShapes`). The table
below comes from `census.py md census.tsv census.asm check.out`, run on the final run's work
directory (`run.sh`, output in `run.out`).

## Counts

| | shapes |
|---|---|
| total | **1856** |
| checked before (a test/hw directory covers the family × width × kind × aw), all reswept here | 1029 |
| **new**, never checked on hardware before, swept here | **148** |
| not sweepable: no x86 encoding (encoder `none`, and GNU as and LLVM MC both reject the printed text) | 645 |
| not sweepable: PRINTER artefact (the shape is outside the parser's image, the printer drops the width, and the bytes are a different instruction) | 22 |
| not sweepable: bytes exist only as APX (EVEX map 4 / NDD); the EPYC 9254 has no APX | 12 |

Vectors run: **101,623**, in shapes that had bytes. Another 1,920 cases were not run because
their bytes were APX, and 417 because neither assembler accepted the printed text and the encoder
gave no bytes.

Address sizes 16 and 8 are not in the census. In 64-bit mode an address-size prefix gives 32 bits,
so Kraken's `aw16`/`aw8` have no encoding. Widths that an operation ignores still count as
separate shapes, for example `cld`, `nop`, `jcc` and `ret` at each width.

The 148 new shapes, by family:

* `vmovups`/`vmovaps`: 20 each. These are all of W512 (both banks) plus W128/W256 on xmm16-31,
  for every kind and aw.
* `vmovdqu32`/`vmovdqa32`: 12 each. Every memory form at aw32 (W128/256/512, both banks).
* `vpaddd`: 12. All of W512, plus W128/W256 on the hi bank (EVEX).
* `vpsrld`: 8, `vprord`: 6, `vpternlogd`: 6. The memory forms at aw32, plus `vpsrld` rri on the
  hi bank.
* `vmovIn32`/`vmovIn64`/`vmovOut32`/`vmovOut64`: 4 each. The hi bank (EVEX), and aw32.
* `vmovq.W128.rr.hi`: 1.
* `vzeroupper`: 2. Kraken's W256 and W512 spellings; the bytes are the same.
* `addps`/`subps`: 3 each. W128 lo: rr, rm.a64, rm.a32. Kraken's encoder has no form, so the
  bytes come from printer → assembler.
* `btc`: 6. mr/mi at aw32, W16-64.
* `mul`, `imul1`: 2 each. `m.a32` at W8/W16.
* `imul`: 2. `rm.a32` and `rmi.a32` at W16.
* `nop`: 9. Lengths 4, 5, 6, 7, 8, 10, 11, 13 and 14.
* `sha256msg1`/`sha256msg2`/`sha256rnds2`, `pshufb`, `palignr`, `pblendw`: 1 each. `rm.a32`.

## Columns

* **bytes** says where the bytes come from:
  * `enc` means `Enc.encodeAtX` (preferred).
  * `as:same` means GNU as 2.42 and LLVM MC (rustc 1.99 `global_asm`) gave the same bytes for
    Kraken's printed AT&T text.
  * `as:differ` means both assemblers accepted the text but gave different bytes. Both byte
    strings were run, as `~g` and `~l`.
  * `as:gnu-only`/`as:llvm-only` means only one assembler accepted the text.
  * `as:none` means neither did.
  * A shape whose representatives mix sources lists them all.
* **previously checked** lists the earlier `test/hw/<dir>/` directories that covered the shape's
  family at that width, kind and address size, with the dir's vector count in parentheses. The
  rules are `PREV_GPR`/`PREV_AVX` in `census.py`. Some no-bytes rows still show a citation: it
  matched the family/width rule, but the shape itself has no encoding.
* **status** is one of:
  * checked before; reswept
  * NEW: swept here
  * no bytes
  * PRINTER artefact
  * APX-only
* **vectors** and **verdicts** come from `check.py`. The verdicts are:
  * `agree`: everything the runner reads back is equal.
  * `agree-masked`: equal outside the bits Kraken itself leaves `undefined`.
  * `agree-fault`: both fault.
  * `SOUND-diff`: both complete with different results.
  * `SOUND-fault`: Kraken completes and the CPU faults.
  * `COMPL-align`: Kraken raises #GP for a misaligned operand and the CPU completes.
  * `COMPL-nonmem`: Kraken says "AVX nonmem" and the CPU completes.

A shape counts as "no bytes" when none of its 4 census representatives (`SK_CENSUS_PER=4`, random
operands) has bytes. Every no-bytes family checked by hand has no x86 form at all, for example:

* `push`/`pop` at W8/W32;
* `cmovcc`/`lea`/`imul`/`bswap` at W8;
* legacy SSE (`addps`, `movaps`, `pshufb`, ...) on xmm16-31 or at W256/W512;
* `movsx32.W16` (source wider than destination);
* `vmovIn32` at W256/W512.

A shape that has bytes only for rare operand choices could still be misfiled. See SUMMARY.md.

## Table

| shape | width | kinds | aw | bank | bytes | previously checked | status | vectors | verdicts |
|---|---|---|---|---|---|---|---|---|---|
| `mov.W8.rr` | W8 | rr | - | - | as:none/enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 30 | agree 30 |
| `mov.W8.rm.a64` | W8 | rm | a64 | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 37 | agree 37 |
| `mov.W8.rm.a32` | W8 | rm | a32 | - | as:none/enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 35 | agree 35 |
| `mov.W8.ri` | W8 | ri | - | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 40 | agree 40 |
| `mov.W8.mr.a64` | W8 | mr | a64 | - | as:none/enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 34 | agree 34 |
| `mov.W8.mr.a32` | W8 | mr | a32 | - | enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 37 | agree 37 |
| `mov.W8.mi.a64` | W8 | mi | a64 | - | enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W16.rr` | W16 | rr | - | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 40 | agree 40 |
| `mov.W16.rm.a64` | W16 | rm | a64 | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `mov.W16.rm.a32` | W16 | rm | a32 | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `mov.W16.ri` | W16 | ri | - | - | enc | t3/ (1,070), t3/p2 (72) | checked before; reswept | 40 | agree 40 |
| `mov.W16.mr.a64` | W16 | mr | a64 | - | enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `mov.W16.mr.a32` | W16 | mr | a32 | - | enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `mov.W16.mi.a64` | W16 | mi | a64 | - | enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mov.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s2/ (35), t3/p3 (51), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mov.W32.rr` | W32 | rr | - | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W32.rm.a64` | W32 | rm | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `mov.W32.rm.a32` | W32 | rm | a32 | - | enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `mov.W32.ri` | W32 | ri | - | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W32.mr.a64` | W32 | mr | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mov.W32.mr.a32` | W32 | mr | a32 | - | as:same/enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mov.W32.mi.a64` | W32 | mi | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `mov.W32.mi.a32` | W32 | mi | a32 | - | enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `mov.W64.rr` | W64 | rr | - | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W64.rm.a64` | W64 | rm | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `mov.W64.rm.a32` | W64 | rm | a32 | - | enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mov.W64.ri` | W64 | ri | - | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `mov.W64.mr.a64` | W64 | mr | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `mov.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `mov.W64.mi.a64` | W64 | mi | a64 | - | enc | results/ (42,525), s2/ (35), s7/ (468) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `mov.W64.mi.a32` | W64 | mi | a32 | - | enc | addr32/ (37), s7/ (468) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `add.W8.rr` | W8 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 25 | agree 25 |
| `add.W8.rm.a64` | W8 | rm | a64 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 33 | agree 33 |
| `add.W8.rm.a32` | W8 | rm | a32 | - | as:none/as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree 38 |
| `add.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `add.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree 38 |
| `add.W8.mr.a32` | W8 | mr | a32 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 36 | agree 36 |
| `add.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `add.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `add.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `add.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 26, agree-fault 14 |
| `add.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `add.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `add.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `add.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `add.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 25, agree-fault 15 |
| `add.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `add.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `add.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `add.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `add.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `add.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `add.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `add.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `add.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `add.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `add.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `add.W64.rm.a32` | W64 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `add.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `add.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `add.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `add.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `add.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `adc.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 30 | agree 30 |
| `adc.W8.rm.a64` | W8 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `adc.W8.rm.a32` | W8 | rm | a32 | - | as:none/as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 35 | agree 35 |
| `adc.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `adc.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 34 | agree 34 |
| `adc.W8.mr.a32` | W8 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree 37 |
| `adc.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `adc.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `adc.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `adc.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `adc.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `adc.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `adc.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `adc.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `adc.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `adc.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `adc.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `adc.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `adc.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `adc.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `adc.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `adc.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `adc.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `adc.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `adc.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `adc.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `adc.W64.rm.a32` | W64 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `adc.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `adc.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `adc.W64.mr.a32` | W64 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `adc.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `adc.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `sub.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 30 | agree 30 |
| `sub.W8.rm.a64` | W8 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree 37 |
| `sub.W8.rm.a32` | W8 | rm | a32 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 36 | agree 36 |
| `sub.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `sub.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree 37 |
| `sub.W8.mr.a32` | W8 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree 38 |
| `sub.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `sub.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `sub.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `sub.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `sub.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sub.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `sub.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `sub.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `sub.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `sub.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sub.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sub.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `sub.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `sub.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sub.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 27, agree-fault 13 |
| `sub.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `sub.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 26, agree-fault 14 |
| `sub.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sub.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sub.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sub.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `sub.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sub.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `sub.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sub.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sub.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sbb.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 29 | agree 29 |
| `sbb.W8.rm.a64` | W8 | rm | a64 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 36 | agree 36 |
| `sbb.W8.rm.a32` | W8 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree 38 |
| `sbb.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `sbb.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 36 | agree 36 |
| `sbb.W8.mr.a32` | W8 | mr | a32 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 34 | agree 34 |
| `sbb.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `sbb.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `sbb.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `sbb.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sbb.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `sbb.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `sbb.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sbb.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `sbb.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sbb.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sbb.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sbb.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `sbb.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `sbb.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sbb.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sbb.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `sbb.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sbb.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `sbb.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sbb.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sbb.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `sbb.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `sbb.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `sbb.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `sbb.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `sbb.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `and.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 31 | agree-masked 31 |
| `and.W8.rm.a64` | W8 | rm | a64 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree-masked 37 |
| `and.W8.rm.a32` | W8 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 39 | agree-masked 39 |
| `and.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `and.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree-masked 38 |
| `and.W8.mr.a32` | W8 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree-masked 37 |
| `and.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `and.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `and.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree-masked 40 |
| `and.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `and.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `and.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `and.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `and.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `and.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `and.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `and.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `and.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `and.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `and.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `and.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `and.W32.mr.a32` | W32 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `and.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 13, agree-masked 27 |
| `and.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `and.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `and.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `and.W64.rm.a32` | W64 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 3, agree-masked 37 |
| `and.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `and.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `and.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `and.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `and.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `or.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 30 | agree-masked 30 |
| `or.W8.rm.a64` | W8 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 35 | agree-masked 35 |
| `or.W8.rm.a32` | W8 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree-masked 37 |
| `or.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `or.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree-masked 38 |
| `or.W8.mr.a32` | W8 | mr | a32 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 35 | agree-masked 35 |
| `or.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `or.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `or.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree-masked 40 |
| `or.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `or.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 12, agree-masked 28 |
| `or.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `or.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 13, agree-masked 27 |
| `or.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `or.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 12, agree-masked 28 |
| `or.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 3, agree-masked 37 |
| `or.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `or.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `or.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `or.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `or.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `or.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `or.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `or.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `or.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `or.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `or.W64.rm.a32` | W64 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `or.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `or.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `or.W64.mr.a32` | W64 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `or.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `or.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `xor.W8.rr` | W8 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 28 | agree-masked 28 |
| `xor.W8.rm.a64` | W8 | rm | a64 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree-masked 38 |
| `xor.W8.rm.a32` | W8 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree-masked 37 |
| `xor.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 39 | agree-masked 39 |
| `xor.W8.mr.a32` | W8 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 34 | agree-masked 34 |
| `xor.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `xor.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `xor.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `xor.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 2, agree-masked 38 |
| `xor.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 3, agree-masked 37 |
| `xor.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `xor.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `xor.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `xor.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `xor.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `xor.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `xor.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `xor.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 12, agree-masked 28 |
| `xor.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 3, agree-masked 37 |
| `xor.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `xor.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `xor.W64.mr.a32` | W64 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `xor.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `xor.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 15, agree-masked 25 |
| `cmp.W8.rr` | W8 | rr | - | - | as:none/enc | narrow/ (44) | checked before; reswept | 31 | agree 31 |
| `cmp.W8.rm.a64` | W8 | rm | a64 | - | as:none/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree 38 |
| `cmp.W8.rm.a32` | W8 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 35 | agree 35 |
| `cmp.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `cmp.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 35 | agree 35 |
| `cmp.W8.mr.a32` | W8 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree 37 |
| `cmp.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `cmp.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `cmp.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `cmp.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `cmp.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmp.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree 40 |
| `cmp.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `cmp.W16.mr.a32` | W16 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `cmp.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmp.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `cmp.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmp.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `cmp.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 26, agree-fault 14 |
| `cmp.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmp.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmp.W32.mr.a32` | W32 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmp.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmp.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 27, agree-fault 13 |
| `cmp.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmp.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `cmp.W64.rm.a32` | W64 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 26, agree-fault 14 |
| `cmp.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmp.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `cmp.W64.mr.a32` | W64 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `cmp.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 25, agree-fault 15 |
| `cmp.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 27, agree-fault 13 |
| `test.W8.rr` | W8 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 33 | agree-masked 33 |
| `test.W8.rm.a64` | W8 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 38 | agree-masked 38 |
| `test.W8.rm.a32` | W8 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 37 | agree-masked 37 |
| `test.W8.ri` | W8 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `test.W8.mr.a64` | W8 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 39 | agree-masked 39 |
| `test.W8.mr.a32` | W8 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 36 | agree-masked 36 |
| `test.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `test.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `test.W16.rr` | W16 | rr | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree-masked 40 |
| `test.W16.rm.a64` | W16 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `test.W16.rm.a32` | W16 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `test.W16.ri` | W16 | ri | - | - | enc | narrowri/ (43), s6/hint (1,014) | checked before; reswept | 40 | agree-masked 40 |
| `test.W16.mr.a64` | W16 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `test.W16.mr.a32` | W16 | mr | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `test.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `test.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `test.W32.rr` | W32 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `test.W32.rm.a64` | W32 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `test.W32.rm.a32` | W32 | rm | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `test.W32.ri` | W32 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `test.W32.mr.a64` | W32 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `test.W32.mr.a32` | W32 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `test.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `test.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `test.W64.rr` | W64 | rr | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `test.W64.rm.a64` | W64 | rm | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `test.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `test.W64.ri` | W64 | ri | - | - | enc | results/ (lockstep, 42,525), e1/ (151) | checked before; reswept | 40 | agree-masked 40 |
| `test.W64.mr.a64` | W64 | mr | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `test.W64.mr.a32` | W64 | mr | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `test.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `test.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `inc.W8.r` | W8 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `inc.W8.m.a64` | W8 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `inc.W8.m.a32` | W8 | m | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `inc.W16.r` | W16 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `inc.W16.m.a64` | W16 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `inc.W16.m.a32` | W16 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `inc.W32.r` | W32 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `inc.W32.m.a64` | W32 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `inc.W32.m.a32` | W32 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `inc.W64.r` | W64 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `inc.W64.m.a64` | W64 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `inc.W64.m.a32` | W64 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `dec.W8.r` | W8 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `dec.W8.m.a64` | W8 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `dec.W8.m.a32` | W8 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `dec.W16.r` | W16 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `dec.W16.m.a64` | W16 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `dec.W16.m.a32` | W16 | m | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `dec.W32.r` | W32 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `dec.W32.m.a64` | W32 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `dec.W32.m.a32` | W32 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `dec.W64.r` | W64 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `dec.W64.m.a64` | W64 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `dec.W64.m.a32` | W64 | m | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `neg.W8.r` | W8 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `neg.W8.m.a64` | W8 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `neg.W8.m.a32` | W8 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `neg.W16.r` | W16 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `neg.W16.m.a64` | W16 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `neg.W16.m.a32` | W16 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `neg.W32.r` | W32 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `neg.W32.m.a64` | W32 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `neg.W32.m.a32` | W32 | m | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `neg.W64.r` | W64 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `neg.W64.m.a64` | W64 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `neg.W64.m.a32` | W64 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `not.W8.r` | W8 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `not.W8.m.a64` | W8 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `not.W8.m.a32` | W8 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `not.W16.r` | W16 | r | - | - | enc | narrow/ (44) | checked before; reswept | 40 | agree 40 |
| `not.W16.m.a64` | W16 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `not.W16.m.a32` | W16 | m | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `not.W32.r` | W32 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `not.W32.m.a64` | W32 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `not.W32.m.a32` | W32 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `not.W64.r` | W64 | r | - | - | enc | unary2/ (29), results/ | checked before; reswept | 40 | agree 40 |
| `not.W64.m.a64` | W64 | m | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `not.W64.m.a32` | W64 | m | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `mul.W8.r` | W8 | r | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `mul.W8.m.a64` | W8 | m | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-masked 40 |
| `mul.W8.m.a32` | W8 | m | a32 | - | enc |  | NEW: swept here | 40 | agree-masked 40 |
| `mul.W16.r` | W16 | r | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `mul.W16.m.a64` | W16 | m | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `mul.W16.m.a32` | W16 | m | a32 | - | enc |  | NEW: swept here | 40 | agree-fault 7, agree-masked 33 |
| `mul.W32.r` | W32 | r | - | - | enc | unary2/ (29) | checked before; reswept | 40 | agree-masked 40 |
| `mul.W32.m.a64` | W32 | m | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `mul.W32.m.a32` | W32 | m | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `mul.W64.r` | W64 | r | - | - | enc | unary2/ (29) | checked before; reswept | 40 | agree-masked 40 |
| `mul.W64.m.a64` | W64 | m | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `mul.W64.m.a32` | W64 | m | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 3, agree-masked 37 |
| `imul1.W8.r` | W8 | r | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `imul1.W8.m.a64` | W8 | m | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-masked 40 |
| `imul1.W8.m.a32` | W8 | m | a32 | - | enc |  | NEW: swept here | 40 | agree-masked 40 |
| `imul1.W16.r` | W16 | r | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `imul1.W16.m.a64` | W16 | m | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `imul1.W16.m.a32` | W16 | m | a32 | - | as:same/enc |  | NEW: swept here | 40 | agree-fault 7, agree-masked 33 |
| `imul1.W32.r` | W32 | r | - | - | enc | unary2/ (29) | checked before; reswept | 40 | agree-masked 40 |
| `imul1.W32.m.a64` | W32 | m | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `imul1.W32.m.a32` | W32 | m | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `imul1.W64.r` | W64 | r | - | - | enc | unary2/ (29) | checked before; reswept | 40 | agree-masked 40 |
| `imul1.W64.m.a64` | W64 | m | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `imul1.W64.m.a32` | W64 | m | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `movsx8.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W16.rr` | W16 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 39 | agree 39 |
| `movsx8.W16.rm.a64` | W16 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W32.rr` | W32 | rr | - | - | as:none/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 36 | agree 36 |
| `movsx8.W32.rm.a64` | W32 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W64.rr` | W64 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 35 | agree 35 |
| `movsx8.W64.rm.a64` | W64 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx8.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx8.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W16.rr` | W16 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W16.rm.a64` | W16 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W16.rm.a32` | W16 | rm | a32 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W32.rr` | W32 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 38 | agree 38 |
| `movzx8.W32.rm.a64` | W32 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W32.rm.a32` | W32 | rm | a32 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W64.rr` | W64 | rr | - | - | as:none/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 33 | agree 33 |
| `movzx8.W64.rm.a64` | W64 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx8.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx8.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W16.rr` | W16 | rr | - | - | as:gnu-only | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx16.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W32.rr` | W32 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx16.W32.rm.a64` | W32 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `movsx16.W32.rm.a32` | W32 | rm | a32 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `movsx16.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W64.rr` | W64 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx16.W64.rm.a64` | W64 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `movsx16.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `movsx16.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx16.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W16.rr` | W16 | rr | - | - | as:gnu-only | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx16.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W32.rr` | W32 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx16.W32.rm.a64` | W32 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `movzx16.W32.rm.a32` | W32 | rm | a32 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `movzx16.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W64.rr` | W64 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movzx16.W64.rm.a64` | W64 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `movzx16.W64.rm.a32` | W64 | rm | a32 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `movzx16.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx16.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W16.rr` | W16 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W32.rr` | W32 | rr | - | - | as:gnu-only | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx32.W32.rm.a64` | W32 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W32.rm.a32` | W32 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W64.rr` | W64 | rr | - | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 40 |
| `movsx32.W64.rm.a64` | W64 | rm | a64 | - | enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `movsx32.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `movsx32.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx32.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W16.rr` | W16 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W32.rr` | W32 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W32.rm.a64` | W32 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W32.rm.a32` | W32 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W64.rr` | W64 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W64.rm.a64` | W64 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W64.rm.a32` | W64 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx32.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W16.rr` | W16 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W32.rr` | W32 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W32.rm.a64` | W32 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W32.rm.a32` | W32 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W64.rr` | W64 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W64.rm.a64` | W64 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W64.rm.a32` | W64 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movsx64.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W16.rr` | W16 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W16.rm.a64` | W16 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W16.rm.a32` | W16 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W32.rr` | W32 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W32.rm.a64` | W32 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W32.rm.a32` | W32 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W64.rr` | W64 | rr | - | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W64.rm.a64` | W64 | rm | a64 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W64.rm.a32` | W64 | rm | a32 | - | as:none | extmisc/ (54), s5/ (58), t3/ (1,070), s6/, addr32/, s7/ | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movzx64.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W8.r` | W8 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W8.m.a64` | W8 | m | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W8.m.a32` | W8 | m | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W8.i` | W8 | i | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W16.r` | W16 | r | - | - | enc | s6/, t3/ | checked before; reswept | 40 | agree 40 |
| `push.W16.m.a64` | W16 | m | a64 | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `push.W16.m.a32` | W16 | m | a32 | - | as:same/enc | r4-P1/ (127) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `push.W16.i` | W16 | i | - | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 40 |
| `push.W32.r` | W32 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W32.m.a64` | W32 | m | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W32.m.a32` | W32 | m | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W32.i` | W32 | i | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `push.W64.r` | W64 | r | - | - | enc | results/ (42,525) | checked before; reswept | 40 | agree 40 |
| `push.W64.m.a64` | W64 | m | a64 | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `push.W64.m.a32` | W64 | m | a32 | - | as:same/enc | r4-P1/ (127) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `push.W64.i` | W64 | i | - | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 40 |
| `pop.W8.r` | W8 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W8.m.a64` | W8 | m | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W8.m.a32` | W8 | m | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W16.r` | W16 | r | - | - | enc | s6/, t3/ | checked before; reswept | 40 | agree 40 |
| `pop.W16.m.a64` | W16 | m | a64 | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `pop.W16.m.a32` | W16 | m | a32 | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `pop.W32.r` | W32 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W32.m.a64` | W32 | m | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W32.m.a32` | W32 | m | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pop.W64.r` | W64 | r | - | - | enc | results/ | checked before; reswept | 40 | agree 40 |
| `pop.W64.m.a64` | W64 | m | a64 | - | enc | r4-P1/ (127) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `pop.W64.m.a32` | W64 | m | a32 | - | as:same/enc | r4-P1/ (127) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `setcc.W8.r` | W8 | r | - | - | enc | results/, t3/ | checked before; reswept | 40 | agree 40 |
| `setcc.W8.m.a64` | W8 | m | a64 | - | enc | t3/p3 (51) | checked before; reswept | 40 | agree 40 |
| `setcc.W8.m.a32` | W8 | m | a32 | - | enc | t3/p3 (51) | checked before; reswept | 40 | agree 40 |
| `setcc.W16.r` | W16 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `setcc.W16.m.a64` | W16 | m | a64 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 4, SOUND-diff 31, agree 5 |
| `setcc.W16.m.a32` | W16 | m | a32 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 9, SOUND-diff 30, agree 1 |
| `setcc.W32.r` | W32 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `setcc.W32.m.a64` | W32 | m | a64 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 9, SOUND-diff 30, agree 1 |
| `setcc.W32.m.a32` | W32 | m | a32 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 7, SOUND-diff 33 |
| `setcc.W64.r` | W64 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `setcc.W64.m.a64` | W64 | m | a64 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 6, SOUND-diff 34 |
| `setcc.W64.m.a32` | W64 | m | a32 | - | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 40 | COMPL-nonmem 11, SOUND-diff 29 |
| `cmovcc.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `cmovcc.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `cmovcc.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `cmovcc.W16.rr` | W16 | rr | - | - | enc | t3/ (1,070), t3/p2 | checked before; reswept | 40 | agree 40 |
| `cmovcc.W16.rm.a64` | W16 | rm | a64 | - | enc | t3/ (1,070), t3/p2 | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `cmovcc.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc | t3/ (1,070), t3/p2 | checked before; reswept | 40 | agree 25, agree-fault 15 |
| `cmovcc.W32.rr` | W32 | rr | - | - | enc | e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmovcc.W32.rm.a64` | W32 | rm | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `cmovcc.W32.rm.a32` | W32 | rm | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `cmovcc.W64.rr` | W64 | rr | - | - | enc | e1/ (151) | checked before; reswept | 40 | agree 40 |
| `cmovcc.W64.rm.a64` | W64 | rm | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `cmovcc.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `lea.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `lea.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `lea.W16.rm.a64` | W16 | rm | a64 | - | enc | s6/, t3/p3 | checked before; reswept | 40 | agree 40 |
| `lea.W16.rm.a32` | W16 | rm | a32 | - | enc | s6/, t3/p3 | checked before; reswept | 40 | agree 40 |
| `lea.W32.rm.a64` | W32 | rm | a64 | - | enc | results/, addr32/ (37) | checked before; reswept | 40 | agree 40 |
| `lea.W32.rm.a32` | W32 | rm | a32 | - | enc | results/, addr32/ (37) | checked before; reswept | 40 | agree 40 |
| `lea.W64.rm.a64` | W64 | rm | a64 | - | enc | results/, addr32/ (37) | checked before; reswept | 40 | agree 40 |
| `lea.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | results/, addr32/ (37) | checked before; reswept | 40 | agree 40 |
| `adcx.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adcx.W32.rr` | W32 | rr | - | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 40 |
| `adcx.W32.rm.a64` | W32 | rm | a64 | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `adcx.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `adcx.W64.rr` | W64 | rr | - | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 40 |
| `adcx.W64.rm.a64` | W64 | rm | a64 | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `adcx.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `adox.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `adox.W32.rr` | W32 | rr | - | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 40 |
| `adox.W32.rm.a64` | W32 | rm | a64 | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `adox.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `adox.W64.rr` | W64 | rr | - | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 40 |
| `adox.W64.rm.a64` | W64 | rm | a64 | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `adox.W64.rm.a32` | W64 | rm | a32 | - | enc | r4-P5/ (768; address size 32 as probes) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `mulx.W8.rrr` | W8 | rrr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W8.rrm.a64` | W8 | rrm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W8.rrm.a32` | W8 | rrm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W16.rrr` | W16 | rrr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W16.rrm.a64` | W16 | rrm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W16.rrm.a32` | W16 | rrm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `mulx.W32.rrr` | W32 | rrr | - | - | enc | vex/ run_mulx (140) | checked before; reswept | 40 | agree 40 |
| `mulx.W32.rrm.a64` | W32 | rrm | a64 | - | enc | s5/mulx (216), s7/vec (200), t2/a32 (800) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `mulx.W32.rrm.a32` | W32 | rrm | a32 | - | enc | s5/mulx (216), s7/vec (200), t2/a32 (800) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `mulx.W64.rrr` | W64 | rrr | - | - | enc | vex/ run_mulx (140) | checked before; reswept | 40 | agree 40 |
| `mulx.W64.rrm.a64` | W64 | rrm | a64 | - | enc | s5/mulx (216), s7/vec (200), t2/a32 (800) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `mulx.W64.rrm.a32` | W64 | rrm | a32 | - | as:same/enc | s5/mulx (216), s7/vec (200), t2/a32 (800) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `imul.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rri` | W8 | rri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rmi.a64` | W8 | rmi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rmi.a32` | W8 | rmi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.mi.a64` | W8 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.mi.a32` | W8 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W8.rrr` | W8 | rrr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W16.rr` | W16 | rr | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `imul.W16.rm.a64` | W16 | rm | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `imul.W16.rm.a32` | W16 | rm | a32 | - | as:same/enc |  | NEW: swept here | 40 | agree-fault 9, agree-masked 31 |
| `imul.W16.ri` | W16 | ri | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `imul.W16.rri` | W16 | rri | - | - | enc | s6/ (6,779) | checked before; reswept | 40 | agree-masked 40 |
| `imul.W16.rmi.a64` | W16 | rmi | a64 | - | enc | t4/ (914) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `imul.W16.rmi.a32` | W16 | rmi | a32 | - | as:same/enc |  | NEW: swept here | 40 | agree-fault 7, agree-masked 33 |
| `imul.W16.mr.a64` | W16 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W16.mr.a32` | W16 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W16.mi.a64` | W16 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W16.mi.a32` | W16 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W16.rrr` | W16 | rrr | - | - | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `imul.W32.rr` | W32 | rr | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W32.rm.a64` | W32 | rm | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `imul.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `imul.W32.ri` | W32 | ri | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W32.rri` | W32 | rri | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W32.rmi.a64` | W32 | rmi | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `imul.W32.rmi.a32` | W32 | rmi | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `imul.W32.mr.a64` | W32 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W32.mr.a32` | W32 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W32.mi.a64` | W32 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W32.mi.a32` | W32 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W32.rrr` | W32 | rrr | - | - | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `imul.W64.rr` | W64 | rr | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W64.rm.a64` | W64 | rm | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `imul.W64.rm.a32` | W64 | rm | a32 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `imul.W64.ri` | W64 | ri | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W64.rri` | W64 | rri | - | - | enc | results/ (42,525), e1/ | checked before; reswept | 40 | agree-masked 40 |
| `imul.W64.rmi.a64` | W64 | rmi | a64 | - | enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `imul.W64.rmi.a32` | W64 | rmi | a32 | - | as:same/enc | s5/ (58), s7/ (468) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `imul.W64.mr.a64` | W64 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W64.mr.a32` | W64 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W64.mi.a64` | W64 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W64.mi.a32` | W64 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `imul.W64.rrr` | W64 | rrr | - | - | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `shl.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shl.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `shl.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `shl.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shl.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `shl.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `shl.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shl.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `shl.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 5, agree-masked 28 |
| `shl.W16.mc.a32` | W16 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 9, agree-masked 29 |
| `shl.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 7, agree-masked 31 |
| `shl.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 9, agree-masked 27 |
| `shl.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shl.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shl.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 5, agree-masked 29 |
| `shl.W32.mc.a32` | W32 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 13, agree-masked 25 |
| `shl.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 11, agree-masked 24 |
| `shl.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 9, agree-masked 29 |
| `shl.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shl.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shl.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `shl.W64.mc.a32` | W64 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 5, agree-masked 33 |
| `shl.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 13, agree-masked 25 |
| `shl.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 7, agree-masked 28 |
| `shr.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shr.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `shr.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `shr.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shr.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `shr.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `shr.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `shr.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `shr.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 5, agree-masked 30 |
| `shr.W16.mc.a32` | W16 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-fault 7, agree-masked 32 |
| `shr.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 8, agree-masked 28 |
| `shr.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 8, agree-masked 28 |
| `shr.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `shr.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `shr.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 11, agree-masked 25 |
| `shr.W32.mc.a32` | W32 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 8, agree-masked 30 |
| `shr.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-fault 7, agree-masked 32 |
| `shr.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 11, agree-masked 25 |
| `shr.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 10, agree-masked 30 |
| `shr.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shr.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-fault 6, agree-masked 33 |
| `shr.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 9, agree-masked 27 |
| `shr.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 11, agree-masked 27 |
| `shr.W64.mi.a32` | W64 | mi | a32 | - | as:llvm-only/as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 9, agree-masked 29 |
| `sar.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `sar.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `sar.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `sar.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `sar.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-masked 39 |
| `sar.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `sar.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `sar.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `sar.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 10, agree-masked 26 |
| `sar.W16.mc.a32` | W16 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-fault 10, agree-masked 29 |
| `sar.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 8, agree-masked 28 |
| `sar.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 14, agree-masked 24 |
| `sar.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `sar.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `sar.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 10, agree-masked 26 |
| `sar.W32.mc.a32` | W32 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 11, agree-masked 26 |
| `sar.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 1, agree-masked 35 |
| `sar.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 5, agree-masked 29 |
| `sar.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `sar.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `sar.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 8, agree-masked 27 |
| `sar.W64.mc.a32` | W64 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 8, agree-masked 27 |
| `sar.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 3, agree-masked 35 |
| `sar.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 12, agree-masked 22 |
| `rol.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rol.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 11, agree-masked 29 |
| `rol.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `rol.W8.mc.a32` | W8 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `rol.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 11, agree-masked 29 |
| `rol.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 11, agree-masked 29 |
| `rol.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `rol.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rol.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 12, agree-masked 24 |
| `rol.W16.mc.a32` | W16 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 1, agree-fault 12, agree-masked 27 |
| `rol.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 12, agree-masked 23 |
| `rol.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 11, agree-masked 23 |
| `rol.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `rol.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `rol.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 11, agree-masked 24 |
| `rol.W32.mc.a32` | W32 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 12, agree-masked 24 |
| `rol.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 6, agree-masked 27 |
| `rol.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 9, agree-masked 24 |
| `rol.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `rol.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 11, agree-masked 29 |
| `rol.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 10, agree-masked 24 |
| `rol.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 16, agree-masked 20 |
| `rol.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 7, agree-masked 29 |
| `rol.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 8, agree-masked 26 |
| `ror.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `ror.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `ror.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `ror.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `ror.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `ror.W8.mi.a32` | W8 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `ror.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `ror.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `ror.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 7, agree-masked 27 |
| `ror.W16.mc.a32` | W16 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 13, agree-masked 20 |
| `ror.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 9, agree-fault 7, agree-masked 24 |
| `ror.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 7, agree-masked 30 |
| `ror.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `ror.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `ror.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 13, agree-masked 23 |
| `ror.W32.mc.a32` | W32 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 6, agree-masked 28 |
| `ror.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 10, agree-masked 25 |
| `ror.W32.mi.a32` | W32 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 12, agree-masked 22 |
| `ror.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `ror.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `ror.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 7, agree-masked 28 |
| `ror.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 7, agree-masked 30 |
| `ror.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 12, agree-masked 21 |
| `ror.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 15, agree-masked 20 |
| `rcl.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `rcl.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `rcl.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rcl.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `rcl.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `rcl.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `rcl.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `rcl.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `rcl.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 7, agree-masked 27 |
| `rcl.W16.mc.a32` | W16 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 9, agree-fault 7, agree-masked 24 |
| `rcl.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 8, agree-masked 27 |
| `rcl.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 8, agree-masked 25 |
| `rcl.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `rcl.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 9, agree-masked 31 |
| `rcl.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 8, agree-fault 7, agree-masked 25 |
| `rcl.W32.mc.a32` | W32 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 6, agree-masked 29 |
| `rcl.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 8, agree-fault 9, agree-masked 23 |
| `rcl.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 5, agree-masked 29 |
| `rcl.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rcl.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 10, agree-masked 30 |
| `rcl.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 10, agree-masked 24 |
| `rcl.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 14, agree-masked 19 |
| `rcl.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 8, agree-masked 27 |
| `rcl.W64.mi.a32` | W64 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 11, agree-masked 23 |
| `rcr.W8.rc` | W8 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rcr.W8.ri` | W8 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `rcr.W8.mc.a64` | W8 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 13, agree-masked 27 |
| `rcr.W8.mc.a32` | W8 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `rcr.W8.mi.a64` | W8 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 15, agree-masked 25 |
| `rcr.W8.mi.a32` | W8 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 10, agree-masked 30 |
| `rcr.W16.rc` | W16 | rc | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `rcr.W16.ri` | W16 | ri | - | - | enc | rot816/ (728), s6/ (6,779), r4-P4/ | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `rcr.W16.mc.a64` | W16 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 8, agree-masked 26 |
| `rcr.W16.mc.a32` | W16 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 6, agree-masked 27 |
| `rcr.W16.mi.a64` | W16 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 7, agree-fault 8, agree-masked 25 |
| `rcr.W16.mi.a32` | W16 | mi | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 7, agree-masked 31 |
| `rcr.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `rcr.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 14, agree-masked 26 |
| `rcr.W32.mc.a64` | W32 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 9, agree-masked 26 |
| `rcr.W32.mc.a32` | W32 | mc | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 11, agree-masked 25 |
| `rcr.W32.mi.a64` | W32 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 10, agree-fault 7, agree-masked 23 |
| `rcr.W32.mi.a32` | W32 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 9, agree-masked 27 |
| `rcr.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `rcr.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110), results/ sweep | checked before; reswept | 40 | agree 2, agree-masked 38 |
| `rcr.W64.mc.a64` | W64 | mc | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 2, agree-masked 32 |
| `rcr.W64.mc.a32` | W64 | mc | a32 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 7, agree-masked 29 |
| `rcr.W64.mi.a64` | W64 | mi | a64 | - | enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 7, agree-masked 28 |
| `rcr.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4/ (1,532), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 8, agree-masked 28 |
| `shld.W8.rc` | W8 | rc | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W8.mc.a64` | W8 | mc | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W8.mc.a32` | W8 | mc | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W8.mi.a64` | W8 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W8.mi.a32` | W8 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shld.W16.rc` | W16 | rc | - | - | enc | s6/, t4/ (914) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shld.W16.ri` | W16 | ri | - | - | enc | s6/, t4/ (914) | checked before; reswept | 40 | agree 3, agree-masked 37 |
| `shld.W16.mc.a64` | W16 | mc | a64 | - | enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 6, agree-fault 4, agree-masked 30 |
| `shld.W16.mc.a32` | W16 | mc | a32 | - | enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 4, agree-fault 14, agree-masked 22 |
| `shld.W16.mi.a64` | W16 | mi | a64 | - | enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 3, agree-fault 8, agree-masked 29 |
| `shld.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 3, agree-fault 5, agree-masked 32 |
| `shld.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `shld.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 1, agree-masked 39 |
| `shld.W32.mc.a64` | W32 | mc | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 7, agree-masked 31 |
| `shld.W32.mc.a32` | W32 | mc | a32 | - | as:same/enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 13, agree-masked 22 |
| `shld.W32.mi.a64` | W32 | mi | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 12, agree-masked 25 |
| `shld.W32.mi.a32` | W32 | mi | a32 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 7, agree-masked 27 |
| `shld.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `shld.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shld.W64.mc.a64` | W64 | mc | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 9, agree-fault 6, agree-masked 25 |
| `shld.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `shld.W64.mi.a64` | W64 | mi | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 4, agree-masked 33 |
| `shld.W64.mi.a32` | W64 | mi | a32 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 2, agree-masked 35 |
| `shrd.W8.rc` | W8 | rc | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W8.mc.a64` | W8 | mc | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W8.mc.a32` | W8 | mc | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W8.mi.a64` | W8 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W8.mi.a32` | W8 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrd.W16.rc` | W16 | rc | - | - | enc | s6/, t4/ (914) | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shrd.W16.ri` | W16 | ri | - | - | enc | s6/, t4/ (914) | checked before; reswept | 40 | agree 6, agree-masked 34 |
| `shrd.W16.mc.a64` | W16 | mc | a64 | - | enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 2, agree-fault 11, agree-masked 27 |
| `shrd.W16.mc.a32` | W16 | mc | a32 | - | as:same/enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 3, agree-fault 8, agree-masked 29 |
| `shrd.W16.mi.a64` | W16 | mi | a64 | - | enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 4, agree-fault 6, agree-masked 30 |
| `shrd.W16.mi.a32` | W16 | mi | a32 | - | as:same/enc | t4/ (914), t5/ | checked before; reswept | 40 | agree 5, agree-fault 13, agree-masked 22 |
| `shrd.W32.rc` | W32 | rc | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 8, agree-masked 32 |
| `shrd.W32.ri` | W32 | ri | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 5, agree-masked 35 |
| `shrd.W32.mc.a64` | W32 | mc | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 12, agree-masked 22 |
| `shrd.W32.mc.a32` | W32 | mc | a32 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 8, agree-masked 29 |
| `shrd.W32.mi.a64` | W32 | mi | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 8, agree-masked 28 |
| `shrd.W32.mi.a32` | W32 | mi | a32 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 4, agree-fault 3, agree-masked 33 |
| `shrd.W64.rc` | W64 | rc | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 7, agree-masked 33 |
| `shrd.W64.ri` | W64 | ri | - | - | enc | shift2/ (1,110) | checked before; reswept | 40 | agree 4, agree-masked 36 |
| `shrd.W64.mc.a64` | W64 | mc | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 6, agree-fault 8, agree-masked 26 |
| `shrd.W64.mc.a32` | W64 | mc | a32 | - | as:same/enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 2, agree-fault 11, agree-masked 27 |
| `shrd.W64.mi.a64` | W64 | mi | a64 | - | enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 5, agree-fault 6, agree-masked 29 |
| `shrd.W64.mi.a32` | W64 | mi | a32 | - | as:same/enc | s4b/ (432), t5/ (2,700) | checked before; reswept | 40 | agree 3, agree-fault 9, agree-masked 28 |
| `bswap.W8.r` | W8 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bswap.W16.r` | W16 | r | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bswap.W32.r` | W32 | r | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `bswap.W64.r` | W64 | r | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `tzcnt.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `tzcnt.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `tzcnt.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `tzcnt.W16.rr` | W16 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `tzcnt.W16.rm.a64` | W16 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 12, agree-masked 28 |
| `tzcnt.W16.rm.a32` | W16 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `tzcnt.W32.rr` | W32 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `tzcnt.W32.rm.a64` | W32 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `tzcnt.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 12, agree-masked 28 |
| `tzcnt.W64.rr` | W64 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `tzcnt.W64.rm.a64` | W64 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `tzcnt.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `lzcnt.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `lzcnt.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `lzcnt.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `lzcnt.W16.rr` | W16 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `lzcnt.W16.rm.a64` | W16 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 9, agree-masked 31 |
| `lzcnt.W16.rm.a32` | W16 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `lzcnt.W32.rr` | W32 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `lzcnt.W32.rm.a64` | W32 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 5, agree-masked 35 |
| `lzcnt.W32.rm.a32` | W32 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `lzcnt.W64.rr` | W64 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `lzcnt.W64.rm.a64` | W64 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 4, agree-masked 36 |
| `lzcnt.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `bsr.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bsr.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bsr.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bsr.W16.rr` | W16 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `bsr.W16.rm.a64` | W16 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 11, agree-masked 29 |
| `bsr.W16.rm.a32` | W16 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `bsr.W32.rr` | W32 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `bsr.W32.rm.a64` | W32 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `bsr.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 8, agree-masked 32 |
| `bsr.W64.rr` | W64 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-masked 40 |
| `bsr.W64.rm.a64` | W64 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 7, agree-masked 33 |
| `bsr.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `popcnt.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `popcnt.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `popcnt.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `popcnt.W16.rr` | W16 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `popcnt.W16.rm.a64` | W16 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `popcnt.W16.rm.a32` | W16 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `popcnt.W32.rr` | W32 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `popcnt.W32.rm.a64` | W32 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `popcnt.W32.rm.a32` | W32 | rm | a32 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `popcnt.W64.rr` | W64 | rr | - | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 40 |
| `popcnt.W64.rm.a64` | W64 | rm | a64 | - | enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `popcnt.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | s1/ (359), t5/ (2,700) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `btc.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.mr.a64` | W8 | mr | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.mr.a32` | W8 | mr | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.mi.a64` | W8 | mi | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.mi.a32` | W8 | mi | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W16.rr` | W16 | rr | - | - | enc | s3/ (58) | checked before; reswept | 40 | agree-masked 40 |
| `btc.W16.ri` | W16 | ri | - | - | as:none/enc | s3/ (58) | checked before; reswept | 22 | agree-masked 22 |
| `btc.W16.mr.a64` | W16 | mr | a64 | - | enc | r4-P2/ | checked before; reswept | 40 | agree-fault 2, agree-masked 38 |
| `btc.W16.mr.a32` | W16 | mr | a32 | - | enc |  | NEW: swept here | 40 | agree-fault 9, agree-masked 31 |
| `btc.W16.mi.a64` | W16 | mi | a64 | - | as:none/enc | t4/ (914) | checked before; reswept | 22 | agree-fault 3, agree-masked 19 |
| `btc.W16.mi.a32` | W16 | mi | a32 | - | as:none/enc |  | NEW: swept here | 26 | agree-fault 6, agree-masked 20 |
| `btc.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W32.rr` | W32 | rr | - | - | enc | s3/ (58) | checked before; reswept | 40 | agree-masked 40 |
| `btc.W32.ri` | W32 | ri | - | - | enc | s3/ (58) | checked before; reswept | 19 | agree-masked 19 |
| `btc.W32.mr.a64` | W32 | mr | a64 | - | enc | r4-P2/ | checked before; reswept | 40 | agree-fault 10, agree-masked 30 |
| `btc.W32.mr.a32` | W32 | mr | a32 | - | enc |  | NEW: swept here | 40 | agree-fault 5, agree-masked 35 |
| `btc.W32.mi.a64` | W32 | mi | a64 | - | as:none/enc | t4/ (914) | checked before; reswept | 23 | agree-fault 8, agree-masked 15 |
| `btc.W32.mi.a32` | W32 | mi | a32 | - | as:none/as:same |  | NEW: swept here | 24 | agree-fault 4, agree-masked 20 |
| `btc.W32.rm.a64` | W32 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W32.rm.a32` | W32 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W64.rr` | W64 | rr | - | - | enc | s3/ (58) | checked before; reswept | 40 | agree-masked 40 |
| `btc.W64.ri` | W64 | ri | - | - | as:none/enc | s3/ (58) | checked before; reswept | 26 | agree-masked 26 |
| `btc.W64.mr.a64` | W64 | mr | a64 | - | enc | r4-P2/ | checked before; reswept | 40 | agree-fault 6, agree-masked 34 |
| `btc.W64.mr.a32` | W64 | mr | a32 | - | enc |  | NEW: swept here | 40 | agree-fault 10, agree-masked 30 |
| `btc.W64.mi.a64` | W64 | mi | a64 | - | enc | t4/ (914) | checked before; reswept | 26 | agree-fault 3, agree-masked 23 |
| `btc.W64.mi.a32` | W64 | mi | a32 | - | as:llvm-only/enc |  | NEW: swept here | 28 | agree-fault 9, agree-masked 19 |
| `btc.W64.rm.a64` | W64 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `btc.W64.rm.a32` | W64 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `xchg.W8.rr` | W8 | rr | - | - | enc | t1/ (3,697) | checked before; reswept | 32 | agree 32 |
| `xchg.W8.mr.a64` | W8 | mr | a64 | - | enc | t1/ (3,697) | checked before; reswept | 36 | agree 36 |
| `xchg.W8.mr.a32` | W8 | mr | a32 | - | as:none/enc | t1/ (3,697) | checked before; reswept | 36 | agree 36 |
| `xchg.W16.rr` | W16 | rr | - | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 40 |
| `xchg.W16.mr.a64` | W16 | mr | a64 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `xchg.W16.mr.a32` | W16 | mr | a32 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `xchg.W32.rr` | W32 | rr | - | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 40 |
| `xchg.W32.mr.a64` | W32 | mr | a64 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `xchg.W32.mr.a32` | W32 | mr | a32 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `xchg.W64.rr` | W64 | rr | - | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 40 |
| `xchg.W64.mr.a64` | W64 | mr | a64 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `xchg.W64.mr.a32` | W64 | mr | a32 | - | enc | t1/ (3,697) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `rorx.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `rorx.W32.rr` | W32 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `rorx.W32.rm.a64` | W32 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `rorx.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `rorx.W64.rr` | W64 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `rorx.W64.rm.a64` | W64 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `rorx.W64.rm.a32` | W64 | rm | a32 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `shlx.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shlx.W32.rr` | W32 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `shlx.W32.rm.a64` | W32 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `shlx.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `shlx.W64.rr` | W64 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `shlx.W64.rm.a64` | W64 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `shlx.W64.rm.a32` | W64 | rm | a32 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `shrx.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `shrx.W32.rr` | W32 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `shrx.W32.rm.a64` | W32 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `shrx.W32.rm.a32` | W32 | rm | a32 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 33, agree-fault 7 |
| `shrx.W64.rr` | W64 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `shrx.W64.rm.a64` | W64 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `shrx.W64.rm.a32` | W64 | rm | a32 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 27, agree-fault 13 |
| `sarx.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W8.rm.a64` | W8 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W8.rm.a32` | W8 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W16.rr` | W16 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W16.rm.a64` | W16 | rm | a64 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W16.rm.a32` | W16 | rm | a32 | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sarx.W32.rr` | W32 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `sarx.W32.rm.a64` | W32 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `sarx.W32.rm.a32` | W32 | rm | a32 | - | as:same/enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 34, agree-fault 6 |
| `sarx.W64.rr` | W64 | rr | - | - | enc | s1/ run_bmi2 (1,040) | checked before; reswept | 40 | agree 40 |
| `sarx.W64.rm.a64` | W64 | rm | a64 | - | enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `sarx.W64.rm.a32` | W64 | rm | a32 | - | as:same/enc | t2/vec (640), t2/a32 (800) | checked before; reswept | 40 | agree 35, agree-fault 5 |
| `bt.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bt.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bt.W16.rr` | W16 | rr | - | - | enc | t3/ (1,070) | checked before; reswept | 40 | agree-masked 40 |
| `bt.W16.ri` | W16 | ri | - | - | enc | t3/ (1,070) | checked before; reswept | 40 | agree-masked 40 |
| `bt.W32.rr` | W32 | rr | - | - | enc | bt/ (19), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bt.W32.ri` | W32 | ri | - | - | enc | bt/ (19), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bt.W64.rr` | W64 | rr | - | - | enc | bt/ (19), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bt.W64.ri` | W64 | ri | - | - | enc | bt/ (19), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W8.rr` | W8 | rr | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bts.W8.ri` | W8 | ri | - | - | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `bts.W16.rr` | W16 | rr | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W16.ri` | W16 | ri | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W32.rr` | W32 | rr | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W32.ri` | W32 | ri | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W64.rr` | W64 | rr | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `bts.W64.ri` | W64 | ri | - | - | enc | s3/ (58), extmisc/ | checked before; reswept | 40 | agree-masked 40 |
| `cld.W8.-` | W8 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `cld.W16.-` | W16 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `cld.W32.-` | W32 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `cld.W64.-` | W64 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `std.W8.-` | W8 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `std.W16.-` | W16 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `std.W32.-` | W32 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `std.W64.-` | W64 | - | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `jcc.W8.l` | W8 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jcc.W16.l` | W16 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jcc.W32.l` | W32 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jcc.W64.l` | W64 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jmp.W8.l` | W8 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jmp.W8.r` | W8 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `jmp.W8.m.a64` | W8 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `jmp.W8.m.a32` | W8 | m | a32 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 27, agree-fault 13 |
| `jmp.W16.l` | W16 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jmp.W16.r` | W16 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `jmp.W16.m.a64` | W16 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `jmp.W16.m.a32` | W16 | m | a32 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 36, agree-fault 4 |
| `jmp.W32.l` | W32 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jmp.W32.r` | W32 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `jmp.W32.m.a64` | W32 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `jmp.W32.m.a32` | W32 | m | a32 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 28, agree-fault 12 |
| `jmp.W64.l` | W64 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `jmp.W64.r` | W64 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `jmp.W64.m.a64` | W64 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 38, agree-fault 2 |
| `jmp.W64.m.a32` | W64 | m | a32 | - | as:same/enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `call.W8.l` | W8 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `call.W8.r` | W8 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 39, agree-fault 1 |
| `call.W8.m.a64` | W8 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `call.W8.m.a32` | W8 | m | a32 | - | as:same/enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `call.W16.l` | W16 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `call.W16.r` | W16 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `call.W16.m.a64` | W16 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 32, agree-fault 8 |
| `call.W16.m.a32` | W16 | m | a32 | - | as:same/enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `call.W32.l` | W32 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `call.W32.r` | W32 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 40 |
| `call.W32.m.a64` | W32 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `call.W32.m.a32` | W32 | m | a32 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 29, agree-fault 11 |
| `call.W64.l` | W64 | l | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `call.W64.r` | W64 | r | - | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 37, agree-fault 3 |
| `call.W64.m.a64` | W64 | m | a64 | - | enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 31, agree-fault 9 |
| `call.W64.m.a32` | W64 | m | a32 | - | as:same/enc | extmisc/ (54), s7/ (468) | checked before; reswept | 40 | agree 30, agree-fault 10 |
| `ret.W8.-` | W8 | - | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `ret.W16.-` | W16 | - | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `ret.W32.-` | W32 | - | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `ret.W64.-` | W64 | - | - | - | enc | results/ (lockstep programs) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n1` | W64 | n1 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n2` | W64 | n2 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n3` | W64 | n3 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n4` | W64 | n4 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n5` | W64 | n5 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n6` | W64 | n6 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n7` | W64 | n7 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n8` | W64 | n8 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n9` | W64 | n9 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n10` | W64 | n10 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n11` | W64 | n11 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n12` | W64 | n12 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `nop.W64.n13` | W64 | n13 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n14` | W64 | n14 | - | - | enc |  | NEW: swept here | 40 | agree 40 |
| `nop.W64.n15` | W64 | n15 | - | - | enc | extmisc/ (54) | checked before; reswept | 40 | agree 40 |
| `movs.W8.s` | W8 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W8.rep` | W8 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W16.s` | W16 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W16.rep` | W16 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W32.s` | W32 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W32.rep` | W32 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W64.s` | W64 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movs.W64.rep` | W64 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W8.s` | W8 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W8.rep` | W8 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W16.s` | W16 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W16.rep` | W16 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W32.s` | W32 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W32.rep` | W32 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W64.s` | W64 | s | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `stos.W64.rep` | W64 | rep | - | - | enc | rep/ (181) | checked before; reswept | 200 | agree 200 |
| `movups.W128.rr.lo` | W128 | rr | - | lo | enc | sse/ (48) | checked before; reswept | 200 | agree 200 |
| `movups.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `movups.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 148, agree-fault 52 |
| `movups.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 159, agree-fault 41 |
| `movups.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 152, agree-fault 48 |
| `movups.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movups.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovups.W128.rr.lo` | W128 | rr | - | lo | enc | vex/ (82) | checked before; reswept | 200 | agree 200 |
| `vmovups.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 158, agree-fault 42 |
| `vmovups.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `vmovups.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 159, agree-fault 41 |
| `vmovups.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 159, agree-fault 41 |
| `vmovups.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovups.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 148, agree-fault 52 |
| `vmovups.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vmovups.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 167, agree-fault 33 |
| `vmovups.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vmovups.W256.rr.lo` | W256 | rr | - | lo | enc | vex/ (82) | checked before; reswept | 200 | agree 200 |
| `vmovups.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 152, agree-fault 48 |
| `vmovups.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 166, agree-fault 34 |
| `vmovups.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 149, agree-fault 51 |
| `vmovups.W256.mr.a32.lo` | W256 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 158, agree-fault 42 |
| `vmovups.W256.rr.hi` | W256 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovups.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vmovups.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 150, agree-fault 50 |
| `vmovups.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vmovups.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vmovups.W512.rr.lo` | W512 | rr | - | lo | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovups.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vmovups.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:same |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vmovups.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:same |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vmovups.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:same |  | NEW: swept here | 200 | SOUND-fault 5, agree 159, agree-fault 36 |
| `vmovups.W512.rr.hi` | W512 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovups.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vmovups.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 157, agree-fault 43 |
| `vmovups.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 163, agree-fault 37 |
| `vmovups.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | SOUND-fault 5, agree 146, agree-fault 49 |
| `movaps.W128.rr.lo` | W128 | rr | - | lo | enc | sse/ (48) | checked before; reswept | 200 | agree 200 |
| `movaps.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `movaps.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 133, agree-fault 67 |
| `movaps.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 168, agree-fault 32 |
| `movaps.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 136, agree-fault 64 |
| `movaps.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movaps.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovaps.W128.rr.lo` | W128 | rr | - | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 200 |
| `vmovaps.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 142, agree-fault 58 |
| `vmovaps.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 146, agree-fault 54 |
| `vmovaps.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 160, agree-fault 40 |
| `vmovaps.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 150, agree-fault 50 |
| `vmovaps.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovaps.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 154, agree-fault 46 |
| `vmovaps.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 150, agree-fault 50 |
| `vmovaps.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vmovaps.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 146, agree-fault 54 |
| `vmovaps.W256.rr.lo` | W256 | rr | - | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 200 |
| `vmovaps.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vmovaps.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 145, agree-fault 55 |
| `vmovaps.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 160, agree-fault 40 |
| `vmovaps.W256.mr.a32.lo` | W256 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovaps.W256.rr.hi` | W256 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovaps.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 164, agree-fault 36 |
| `vmovaps.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 133, agree-fault 67 |
| `vmovaps.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vmovaps.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 138, agree-fault 62 |
| `vmovaps.W512.rr.lo` | W512 | rr | - | lo | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovaps.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vmovaps.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:same |  | NEW: swept here | 200 | agree 139, agree-fault 61 |
| `vmovaps.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:same |  | NEW: swept here | 200 | agree 151, agree-fault 49 |
| `vmovaps.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:same |  | NEW: swept here | 200 | agree 147, agree-fault 53 |
| `vmovaps.W512.rr.hi` | W512 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovaps.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 169, agree-fault 31 |
| `vmovaps.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 152, agree-fault 48 |
| `vmovaps.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 171, agree-fault 29 |
| `vmovaps.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 136, agree-fault 64 |
| `vmovdqa.W128.rr.lo` | W128 | rr | - | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 200 |
| `vmovdqa.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vmovdqa.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 151, agree-fault 49 |
| `vmovdqa.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 159, agree-fault 41 |
| `vmovdqa.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 140, agree-fault 60 |
| `vmovdqa.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W256.rr.lo` | W256 | rr | - | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 200 |
| `vmovdqa.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 162, agree-fault 38 |
| `vmovdqa.W256.rm.a32.lo` | W256 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 145, agree-fault 55 |
| `vmovdqa.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | t2/vec (640) | checked before; reswept | 200 | agree 154, agree-fault 46 |
| `vmovdqa.W256.mr.a32.lo` | W256 | mr | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 146, agree-fault 54 |
| `vmovdqa.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqa.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W128.rr.lo` | W128 | rr | - | lo | enc | sse/ (48) | checked before; reswept | 200 | agree 200 |
| `movdqu.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `movdqu.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 165, agree-fault 35 |
| `movdqu.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 167, agree-fault 33 |
| `movdqu.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 157, agree-fault 43 |
| `movdqu.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqu.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W128.rr.lo` | W128 | rr | - | lo | enc | sse/ (48) | checked before; reswept | 200 | agree 200 |
| `movdqa.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `movdqa.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 153, agree-fault 47 |
| `movdqa.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | sse/mem (384), s7/vec (200) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `movdqa.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 146, agree-fault 54 |
| `movdqa.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `movdqa.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W128.rr.lo` | W128 | rr | - | lo | enc | vex/ (82) | checked before; reswept | 200 | agree 200 |
| `vmovdqu.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `vmovdqu.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 166, agree-fault 34 |
| `vmovdqu.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 169, agree-fault 31 |
| `vmovdqu.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vmovdqu.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W256.rr.lo` | W256 | rr | - | lo | enc | vex/ (82) | checked before; reswept | 200 | agree 200 |
| `vmovdqu.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vmovdqu.W256.rm.a32.lo` | W256 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 150, agree-fault 50 |
| `vmovdqu.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | vex/mem (432), s7/vec (200), r4-P4/ymm | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vmovdqu.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `vmovdqu.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovdqu32.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovdqu32.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 170, agree-fault 30 |
| `vmovdqu32.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 151, agree-fault 49 |
| `vmovdqu32.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vmovdqu32.W128.rr.hi` | W128 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W128.rm.a64.hi` | W128 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 165, agree-fault 35 |
| `vmovdqu32.W128.rm.a32.hi` | W128 | rm | a32 | hi | enc |  | NEW: swept here | 200 | agree 167, agree-fault 33 |
| `vmovdqu32.W128.mr.a64.hi` | W128 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 151, agree-fault 49 |
| `vmovdqu32.W128.mr.a32.hi` | W128 | mr | a32 | hi | enc |  | NEW: swept here | 200 | agree 154, agree-fault 46 |
| `vmovdqu32.W256.rr.lo` | W256 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 166, agree-fault 34 |
| `vmovdqu32.W256.rm.a32.lo` | W256 | rm | a32 | lo | enc |  | NEW: swept here | 200 | agree 164, agree-fault 36 |
| `vmovdqu32.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovdqu32.W256.mr.a32.lo` | W256 | mr | a32 | lo | enc |  | NEW: swept here | 200 | agree 153, agree-fault 47 |
| `vmovdqu32.W256.rr.hi` | W256 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W256.rm.a64.hi` | W256 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 165, agree-fault 35 |
| `vmovdqu32.W256.rm.a32.hi` | W256 | rm | a32 | hi | enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vmovdqu32.W256.mr.a64.hi` | W256 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 158, agree-fault 42 |
| `vmovdqu32.W256.mr.a32.hi` | W256 | mr | a32 | hi | enc |  | NEW: swept here | 200 | agree 172, agree-fault 28 |
| `vmovdqu32.W512.rr.lo` | W512 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W512.rm.a64.lo` | W512 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 171, agree-fault 29 |
| `vmovdqu32.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 170, agree-fault 30 |
| `vmovdqu32.W512.mr.a64.lo` | W512 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 171, agree-fault 29 |
| `vmovdqu32.W512.mr.a32.lo` | W512 | mr | a32 | lo | enc |  | NEW: swept here | 200 | SOUND-fault 8, agree 168, agree-fault 24 |
| `vmovdqu32.W512.rr.hi` | W512 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqu32.W512.rm.a64.hi` | W512 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 169, agree-fault 31 |
| `vmovdqu32.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vmovdqu32.W512.mr.a64.hi` | W512 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `vmovdqu32.W512.mr.a32.hi` | W512 | mr | a32 | hi | enc |  | NEW: swept here | 200 | SOUND-fault 5, agree 159, agree-fault 36 |
| `vmovdqa32.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovdqa32.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 135, agree-fault 65 |
| `vmovdqa32.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vmovdqa32.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc |  | NEW: swept here | 200 | agree 144, agree-fault 56 |
| `vmovdqa32.W128.rr.hi` | W128 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W128.rm.a64.hi` | W128 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 160, agree-fault 40 |
| `vmovdqa32.W128.rm.a32.hi` | W128 | rm | a32 | hi | enc |  | NEW: swept here | 200 | agree 144, agree-fault 56 |
| `vmovdqa32.W128.mr.a64.hi` | W128 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 165, agree-fault 35 |
| `vmovdqa32.W128.mr.a32.hi` | W128 | mr | a32 | hi | enc |  | NEW: swept here | 200 | agree 138, agree-fault 62 |
| `vmovdqa32.W256.rr.lo` | W256 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W256.rm.a64.lo` | W256 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vmovdqa32.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 136, agree-fault 64 |
| `vmovdqa32.W256.mr.a64.lo` | W256 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vmovdqa32.W256.mr.a32.lo` | W256 | mr | a32 | lo | enc |  | NEW: swept here | 200 | agree 140, agree-fault 60 |
| `vmovdqa32.W256.rr.hi` | W256 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W256.rm.a64.hi` | W256 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 157, agree-fault 43 |
| `vmovdqa32.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 147, agree-fault 53 |
| `vmovdqa32.W256.mr.a64.hi` | W256 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vmovdqa32.W256.mr.a32.hi` | W256 | mr | a32 | hi | enc |  | NEW: swept here | 200 | agree 141, agree-fault 59 |
| `vmovdqa32.W512.rr.lo` | W512 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W512.rm.a64.lo` | W512 | rm | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 151, agree-fault 49 |
| `vmovdqa32.W512.rm.a32.lo` | W512 | rm | a32 | lo | enc |  | NEW: swept here | 200 | agree 156, agree-fault 44 |
| `vmovdqa32.W512.mr.a64.lo` | W512 | mr | a64 | lo | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 170, agree-fault 30 |
| `vmovdqa32.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 143, agree-fault 57 |
| `vmovdqa32.W512.rr.hi` | W512 | rr | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovdqa32.W512.rm.a64.hi` | W512 | rm | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 152, agree-fault 48 |
| `vmovdqa32.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 138, agree-fault 62 |
| `vmovdqa32.W512.mr.a64.hi` | W512 | mr | a64 | hi | enc | r4-P3/ EmitP3E (12,000) | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vmovdqa32.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 145, agree-fault 55 |
| `subps.W128.rr.lo` | W128 | rr | - | lo | as:same |  | NEW: swept here | 200 | agree 200 |
| `subps.W128.rm.a64.lo` | W128 | rm | a64 | lo | as:same |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `subps.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same |  | NEW: swept here | 200 | agree 145, agree-fault 55 |
| `subps.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `subps.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W128.rr.lo` | W128 | rr | - | lo | as:same |  | NEW: swept here | 200 | agree 200 |
| `addps.W128.rm.a64.lo` | W128 | rm | a64 | lo | as:same |  | NEW: swept here | 200 | agree 175, agree-fault 25 |
| `addps.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same |  | NEW: swept here | 200 | agree 156, agree-fault 44 |
| `addps.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `addps.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W128.rr.lo` | W128 | rr | - | lo | enc | sse/arith (104) | checked before; reswept | 200 | agree 200 |
| `paddd.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | sse/arith mem (144), s7/vec | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `paddd.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 135, agree-fault 65 |
| `paddd.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `paddd.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `pshufb.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | agree 162, agree-fault 38 |
| `pshufb.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 149, agree-fault 51 |
| `pshufb.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufb.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `sha256rnds2.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | COMPL-align 21, agree 152, agree-fault 27 |
| `sha256rnds2.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc |  | NEW: swept here | 200 | COMPL-align 26, agree 156, agree-fault 18 |
| `sha256rnds2.W128.rr.hi` | W128 | rr | - | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256rnds2.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256rnds2.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256rnds2.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256rnds2.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `sha256msg1.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | COMPL-align 21, agree 166, agree-fault 13 |
| `sha256msg1.W128.rm.a32.lo` | W128 | rm | a32 | lo | enc |  | NEW: swept here | 200 | COMPL-align 34, agree 148, agree-fault 18 |
| `sha256msg1.W128.rr.hi` | W128 | rr | - | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg1.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg1.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg1.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg1.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `sha256msg2.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | COMPL-align 18, agree 167, agree-fault 15 |
| `sha256msg2.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | COMPL-align 42, agree 135, agree-fault 23 |
| `sha256msg2.W128.rr.hi` | W128 | rr | - | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg2.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg2.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:apx |  | APX-only bytes (EVEX map 4; this CPU has no APX): not run | 0 |  |
| `sha256msg2.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `sha256msg2.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W128.rri.lo` | W128 | rri | - | lo | enc | sse/arith (104) | checked before; reswept | 200 | agree 200 |
| `pshufd.W128.rmi.a64.lo` | W128 | rmi | a64 | lo | enc | sse/arith mem (144), s7/vec | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `pshufd.W128.rmi.a32.lo` | W128 | rmi | a32 | lo | as:same/enc | t2/a32 (800) | checked before; reswept | 200 | agree 149, agree-fault 51 |
| `pshufd.W128.rri.hi` | W128 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W128.rmi.a64.hi` | W128 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W128.rmi.a32.hi` | W128 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rri.lo` | W256 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rmi.a64.lo` | W256 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rmi.a32.lo` | W256 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rri.hi` | W256 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rmi.a64.hi` | W256 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W256.rmi.a32.hi` | W256 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rri.lo` | W512 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rmi.a64.lo` | W512 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rmi.a32.lo` | W512 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rri.hi` | W512 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rmi.a64.hi` | W512 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pshufd.W512.rmi.a32.hi` | W512 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W128.rri.lo` | W128 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `palignr.W128.rmi.a64.lo` | W128 | rmi | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | agree 147, agree-fault 53 |
| `palignr.W128.rmi.a32.lo` | W128 | rmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 139, agree-fault 61 |
| `palignr.W128.rri.hi` | W128 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W128.rmi.a64.hi` | W128 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W128.rmi.a32.hi` | W128 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rri.lo` | W256 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rmi.a64.lo` | W256 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rmi.a32.lo` | W256 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rri.hi` | W256 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rmi.a64.hi` | W256 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W256.rmi.a32.hi` | W256 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rri.lo` | W512 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rmi.a64.lo` | W512 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rmi.a32.lo` | W512 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rri.hi` | W512 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rmi.a64.hi` | W512 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `palignr.W512.rmi.a32.hi` | W512 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W128.rri.lo` | W128 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `pblendw.W128.rmi.a64.lo` | W128 | rmi | a64 | lo | enc | r4-P3/ (10,000), u2/align (154) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `pblendw.W128.rmi.a32.lo` | W128 | rmi | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 141, agree-fault 59 |
| `pblendw.W128.rri.hi` | W128 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W128.rmi.a64.hi` | W128 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W128.rmi.a32.hi` | W128 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rri.lo` | W256 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rmi.a64.lo` | W256 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rmi.a32.lo` | W256 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rri.hi` | W256 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rmi.a64.hi` | W256 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W256.rmi.a32.hi` | W256 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rri.lo` | W512 | rri | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rmi.a64.lo` | W512 | rmi | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rmi.a32.lo` | W512 | rmi | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rri.hi` | W512 | rri | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rmi.a64.hi` | W512 | rmi | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `pblendw.W512.rmi.a32.hi` | W512 | rmi | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vprord.W128.rri.lo` | W128 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W128.rmi.a64.lo` | W128 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vprord.W128.rmi.a32.lo` | W128 | rmi | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 163, agree-fault 37 |
| `vprord.W128.rri.hi` | W128 | rri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W128.rmi.a64.hi` | W128 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vprord.W128.rmi.a32.hi` | W128 | rmi | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vprord.W256.rri.lo` | W256 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W256.rmi.a64.lo` | W256 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vprord.W256.rmi.a32.lo` | W256 | rmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vprord.W256.rri.hi` | W256 | rri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W256.rmi.a64.hi` | W256 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `vprord.W256.rmi.a32.hi` | W256 | rmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vprord.W512.rri.lo` | W512 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W512.rmi.a64.lo` | W512 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 158, agree-fault 42 |
| `vprord.W512.rmi.a32.lo` | W512 | rmi | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 152, agree-fault 48 |
| `vprord.W512.rri.hi` | W512 | rri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vprord.W512.rmi.a64.hi` | W512 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 148, agree-fault 52 |
| `vprord.W512.rmi.a32.hi` | W512 | rmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vpsrld.W128.rri.lo` | W128 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpsrld.W128.rmi.a64.lo` | W128 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 175, agree-fault 25 |
| `vpsrld.W128.rmi.a32.lo` | W128 | rmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vpsrld.W128.rri.hi` | W128 | rri | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpsrld.W128.rmi.a64.hi` | W128 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 163, agree-fault 37 |
| `vpsrld.W128.rmi.a32.hi` | W128 | rmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vpsrld.W256.rri.lo` | W256 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpsrld.W256.rmi.a64.lo` | W256 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 165, agree-fault 35 |
| `vpsrld.W256.rmi.a32.lo` | W256 | rmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vpsrld.W256.rri.hi` | W256 | rri | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpsrld.W256.rmi.a64.hi` | W256 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vpsrld.W256.rmi.a32.hi` | W256 | rmi | a32 | hi | as:same/enc |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vpsrld.W512.rri.lo` | W512 | rri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpsrld.W512.rmi.a64.lo` | W512 | rmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `vpsrld.W512.rmi.a32.lo` | W512 | rmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vpsrld.W512.rri.hi` | W512 | rri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpsrld.W512.rmi.a64.hi` | W512 | rmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 154, agree-fault 46 |
| `vpsrld.W512.rmi.a32.hi` | W512 | rmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vpaddd.W128.rrr.lo` | W128 | rrr | - | lo | enc | vex/ run_padd (56) | checked before; reswept | 200 | agree 200 |
| `vpaddd.W128.rrm.a64.lo` | W128 | rrm | a64 | lo | enc | s5/vpaddd (324), s7/vec | checked before; reswept | 200 | agree 173, agree-fault 27 |
| `vpaddd.W128.rrm.a32.lo` | W128 | rrm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 168, agree-fault 32 |
| `vpaddd.W128.rrr.hi` | W128 | rrr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpaddd.W128.rrm.a64.hi` | W128 | rrm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vpaddd.W128.rrm.a32.hi` | W128 | rrm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vpaddd.W256.rrr.lo` | W256 | rrr | - | lo | enc | vex/ run_padd (56) | checked before; reswept | 200 | agree 200 |
| `vpaddd.W256.rrm.a64.lo` | W256 | rrm | a64 | lo | enc | s5/vpaddd (324), s7/vec | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `vpaddd.W256.rrm.a32.lo` | W256 | rrm | a32 | lo | enc | t2/a32 (800) | checked before; reswept | 200 | agree 160, agree-fault 40 |
| `vpaddd.W256.rrr.hi` | W256 | rrr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpaddd.W256.rrm.a64.hi` | W256 | rrm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 157, agree-fault 43 |
| `vpaddd.W256.rrm.a32.hi` | W256 | rrm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 162, agree-fault 38 |
| `vpaddd.W512.rrr.lo` | W512 | rrr | - | lo | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpaddd.W512.rrm.a64.lo` | W512 | rrm | a64 | lo | as:same |  | NEW: swept here | 200 | agree 158, agree-fault 42 |
| `vpaddd.W512.rrm.a32.lo` | W512 | rrm | a32 | lo | as:same |  | NEW: swept here | 200 | agree 150, agree-fault 50 |
| `vpaddd.W512.rrr.hi` | W512 | rrr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vpaddd.W512.rrm.a64.hi` | W512 | rrm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vpaddd.W512.rrm.a32.hi` | W512 | rrm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vpternlogd.W128.rrri.lo` | W128 | rrri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W128.rrmi.a64.lo` | W128 | rrmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 159, agree-fault 41 |
| `vpternlogd.W128.rrmi.a32.lo` | W128 | rrmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 155, agree-fault 45 |
| `vpternlogd.W128.rrri.hi` | W128 | rrri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W128.rrmi.a64.hi` | W128 | rrmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 158, agree-fault 42 |
| `vpternlogd.W128.rrmi.a32.hi` | W128 | rrmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 159, agree-fault 41 |
| `vpternlogd.W256.rrri.lo` | W256 | rrri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W256.rrmi.a64.lo` | W256 | rrmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 161, agree-fault 39 |
| `vpternlogd.W256.rrmi.a32.lo` | W256 | rrmi | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vpternlogd.W256.rrri.hi` | W256 | rrri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W256.rrmi.a64.hi` | W256 | rrmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 166, agree-fault 34 |
| `vpternlogd.W256.rrmi.a32.hi` | W256 | rrmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 152, agree-fault 48 |
| `vpternlogd.W512.rrri.lo` | W512 | rrri | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W512.rrmi.a64.lo` | W512 | rrmi | a64 | lo | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 155, agree-fault 45 |
| `vpternlogd.W512.rrmi.a32.lo` | W512 | rrmi | a32 | lo | enc |  | NEW: swept here | 200 | agree 160, agree-fault 40 |
| `vpternlogd.W512.rrri.hi` | W512 | rrri | - | hi | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vpternlogd.W512.rrmi.a64.hi` | W512 | rrmi | a64 | hi | enc | r4-P3/ EmitP3I (9,000) | checked before; reswept | 200 | agree 164, agree-fault 36 |
| `vpternlogd.W512.rrmi.a32.hi` | W512 | rrmi | a32 | hi | enc |  | NEW: swept here | 200 | agree 166, agree-fault 34 |
| `vmovIn8.W128.rr.lo` | W128 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W128.rm.a64.lo` | W128 | rm | a64 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 200 |
| `vmovIn8.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 199, SOUND-fault 1 |
| `vmovIn8.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 400 |
| `vmovIn8.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 400 |
| `vmovIn8.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn8.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W128.rr.lo` | W128 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W128.mr.a64.lo` | W128 | mr | a64 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 200 |
| `vmovOut8.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 200 |
| `vmovOut8.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 398, SOUND-fault 2 |
| `vmovOut8.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 398, agree 2 |
| `vmovOut8.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut8.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W128.rr.lo` | W128 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W128.rm.a64.lo` | W128 | rm | a64 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 155, agree 1, agree-fault 44 |
| `vmovIn16.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 162, agree-fault 38 |
| `vmovIn16.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 328, agree-fault 72 |
| `vmovIn16.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 312, agree-fault 88 |
| `vmovIn16.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn16.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W128.rr.lo` | W128 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W128.mr.a64.lo` | W128 | mr | a64 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 163, agree-fault 37 |
| `vmovOut16.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 200 | SOUND-diff 159, agree-fault 41 |
| `vmovOut16.W128.rr.hi` | W128 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 318, agree-fault 82 |
| `vmovOut16.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:differ |  | PRINTER artefact (outside the parser's image; the printer drops the width) | 400 | SOUND-diff 334, agree-fault 66 |
| `vmovOut16.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut16.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovIn32.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000) | checked before; reswept | 200 | agree 149, agree-fault 51 |
| `vmovIn32.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vmovIn32.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovIn32.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:same |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vmovIn32.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:same |  | NEW: swept here | 200 | agree 146, agree-fault 54 |
| `vmovIn32.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn32.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovOut32.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | r4-P3/ (10,000) | checked before; reswept | 200 | agree 168, agree-fault 32 |
| `vmovOut32.W128.mr.a32.lo` | W128 | mr | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vmovOut32.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovOut32.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:same |  | NEW: swept here | 200 | agree 166, agree-fault 34 |
| `vmovOut32.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:same |  | NEW: swept here | 200 | agree 161, agree-fault 39 |
| `vmovOut32.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut32.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovIn64.W128.rm.a64.lo` | W128 | rm | a64 | lo | enc | r4-P3/ (10,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovIn64.W128.rm.a32.lo` | W128 | rm | a32 | lo | as:same/enc |  | NEW: swept here | 200 | agree 165, agree-fault 35 |
| `vmovIn64.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovIn64.W128.rm.a64.hi` | W128 | rm | a64 | hi | as:differ |  | NEW: swept here | 400 | agree 336, agree-fault 64 |
| `vmovIn64.W128.rm.a32.hi` | W128 | rm | a32 | hi | as:differ |  | NEW: swept here | 400 | agree 318, agree-fault 82 |
| `vmovIn64.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W256.rm.a64.lo` | W256 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W256.rm.a32.lo` | W256 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W256.rm.a64.hi` | W256 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W256.rm.a32.hi` | W256 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rm.a64.lo` | W512 | rm | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rm.a32.lo` | W512 | rm | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rm.a64.hi` | W512 | rm | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovIn64.W512.rm.a32.hi` | W512 | rm | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovOut64.W128.mr.a64.lo` | W128 | mr | a64 | lo | enc | r4-P3/ (10,000) | checked before; reswept | 200 | agree 156, agree-fault 44 |
| `vmovOut64.W128.mr.a32.lo` | W128 | mr | a32 | lo | enc |  | NEW: swept here | 200 | agree 154, agree-fault 46 |
| `vmovOut64.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovOut64.W128.mr.a64.hi` | W128 | mr | a64 | hi | as:differ |  | NEW: swept here | 400 | agree 314, agree-fault 86 |
| `vmovOut64.W128.mr.a32.hi` | W128 | mr | a32 | hi | as:differ |  | NEW: swept here | 400 | agree 342, agree-fault 58 |
| `vmovOut64.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W256.mr.a64.lo` | W256 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W256.mr.a32.lo` | W256 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W256.mr.a64.hi` | W256 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W256.mr.a32.hi` | W256 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.mr.a64.lo` | W512 | mr | a64 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.mr.a32.lo` | W512 | mr | a32 | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.mr.a64.hi` | W512 | mr | a64 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovOut64.W512.mr.a32.hi` | W512 | mr | a32 | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovq.W128.rr.lo` | W128 | rr | - | lo | enc | u2/ (26,000) | checked before; reswept | 200 | agree 200 |
| `vmovq.W128.rr.hi` | W128 | rr | - | hi | as:same |  | NEW: swept here | 200 | agree 200 |
| `vmovq.W256.rr.lo` | W256 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovq.W256.rr.hi` | W256 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovq.W512.rr.lo` | W512 | rr | - | lo | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vmovq.W512.rr.hi` | W512 | rr | - | hi | as:none |  | no bytes (no x86 form: encoder none, GNU as and LLVM MC reject) | 0 |  |
| `vzeroupper.W128` | W128 | - | - | - | enc | vex/ (82) | checked before; reswept | 200 | agree 200 |
| `vzeroupper.W256` | W256 | - | - | - | enc |  | NEW: swept here | 200 | agree 200 |
| `vzeroupper.W512` | W512 | - | - | - | enc |  | NEW: swept here | 200 | agree 200 |
