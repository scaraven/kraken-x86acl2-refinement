# Gate G-parse: Kraken's AT&T parser vs GNU as and LLVM MC, through `Enc`

For each line T of assembly text: Kraken parses T to a program A (or rejects it), the encoder
`KrakenRefinement.Enc.encodeAtX` encodes A, and GNU as and LLVM MC assemble T. Every
(line, assembler) row gets exactly one class. Lines that Kraken parses but `Enc` does not encode
to the assembler's bytes are run on the CPU against Kraken's interpreter. Record:
[doc/evidence/gparse.md](../../doc/evidence/gparse.md).

```
WORK=/path/to/work                           # outside the repository
test/gparse/setup.sh $WORK/W                 # Lake project: a copy of the pinned Kraken, Enc linked
(cd $WORK/W && timeout 2400 lake build gparse)
test/gparse/run.sh $WORK/W $WORK/s1 1 200000 # seed 1: generate, assemble, classify, run on the CPU
test/gparse/run.sh $WORK/W $WORK/s2 2 200000 # seed 2
python3 -I test/gparse/corpus.py $WORK/corpus .lake/packages/Kraken \
  /path/to/leanVM/formal/lean_sig_asm/rustc/asm test/gparse/fixed.txt
test/gparse/run.sh $WORK/W $WORK/corpus corpus
GPARSE_MUTATE=enc test/gparse/run.sh $WORK/W $WORK/m-enc 1 20000   # planted mutations (self-test)
GPARSE_MUTATE=imm test/gparse/run.sh $WORK/W $WORK/m-imm 1 20000
```

Each run prints its `UNMAPPED`, `DISAGREE` and `SEM-DIFF` counts and writes `OUT/report.txt`. A
seed-1 run takes about 100 s on 12 cores (peak RSS about 2 GB). The CPU runs need x86-64 Linux
with AVX-512 (the results here: AMD EPYC 9254).

Tools: GNU as 2.42 (`--64 -mrelax-relocations=no`) and GNU ld (`-Ttext=0x400000 --no-relax`); LLVM
MC 23.1.1, the `clang` shipped with Lean v4.36.0 (`-c -x assembler
--target=x86_64-unknown-linux-gnu -Wa,-mrelax-relocations=no`; override with `GPARSE_CLANG`).

## Pipeline

1. `gen.py SEED N OUT` writes `OUT/cases.jsonl`: for each line its `text`, its `canon` (the
   assembler's meaning in Kraken's core spelling, or null when Kraken has none, tagged
   `nokraken:WHY`) and `kcanon` (Kraken's reading when it differs from the assembler's, e.g. a
   leading-zero literal), with `tags` naming every axis drawn. Its PRNG is its own xorshift64*,
   so a seed gives the same file on every machine.
2. `drive.py OUT` assembles chunks of 4000 lines with each assembler (layout of `test/genc`:
   `cN_b: .org 0x7f+k; int3; cN_s: T; cN_e: .org 0x100; cN_f: int3`, plus `farL` and `ext` in
   another section), drops the lines an assembler or the linker rejects and repeats, links, and
   writes the bytes `[cN_s, cN_e)` and the symbols (`res_{gnu,llvm}_CHUNK.json`).
3. `gparse check` (`GParse.lean`, 12 shards) parses `text`, `canon` and `kcanon` with
   `Kraken.X64.Parser.parse` and encodes each parse at the linked address with the linked labels,
   under the default hint (as genc: the assembler's nop style) and then under every hint of
   `hintsToTryX`. It writes `rows.tsv` (one row per line and assembler) and `kinds.tsv` (the
   syntax node kinds of the parse, for the rule hits).
4. `classify.py select` picks the rows that need a CPU run; `gparse sem` turns each into sweep K
   cases (one instruction, its memory operand placed in the data region, three start states);
   `test/hw/sweep-k/sweep_hw.c` runs the assembler's bytes natively and `check.py` compares the
   CPU with Kraken's `Instr.interp` (`sem.jsonl`). `check.py --mutate` checks that the comparison
   catches a flipped flag, register, vector register, memory byte or rip (`sem-mutate.txt`).
5. `classify.py report` classifies every row (`classes.tsv`: every row that is not `agree`, with
   its check) and prints the class table, the completeness tally by axis and the rule hits.

`corpus.py` writes `cases.jsonl` from real texts instead of the generator: the pinned Kraken's
`Kraken/X64/Test/asm/*.S` and `⸨prog| … ⸩` blocks of `Kraken/X64/Examples/`, leanVM's
`formal/lean_sig_asm/rustc/asm/*x86_64.s`, and `fixed.txt`, the gate's fixed regression lines
(one per finding). Symbols are renamed `farL`; directives the case layout cannot hold are listed
in `corpus-skip.tsv`.

## Classes

Every class but `agree`, `both-reject` and the completeness classes without a Kraken spelling has
a check on bytes or on execution; a row that fails its check falls through to `UNMAPPED`,
`SEM-DIFF` or `DISAGREE`.

| class | meaning | check |
|---|---|---|
| `agree`, `agree(hint)` | `Enc(parse T)` = the assembler's bytes, under the default hint or another | bytes |
| `DISAGREE:P1 …` | a leading-zero literal (`010`): Kraken reads decimal, the assemblers octal (I-301) | bytes = `Enc(parse canon)` and `parse T` = `parse kcanon`; or, where `Enc` refuses, the CPU = Kraken on the canon and ≠ Kraken on T |
| `DISAGREE` | `Enc(parse T)` differs from the bytes, and neither named reason applies (EVEX-only mnemonic read as VEX: the bytes are EVEX and `Enc`'s VEX; `movabs` moffs below) | none: a finding |
| `P3: …` | `nop N`: GNU as reads `nopl N` (an absolute memory operand), LLVM MC rejects it (DESIGN §5.5) | bytes = `0f 1f 04 25 le32(N)` ++ `Enc` of the rest; the LLVM message |
| `kraken-rejects` | Kraken rejects T, the assembler accepts it | bytes = `Enc(parse canon)`, or the CPU = Kraken on the canon |
| `kraken-rejects, no Kraken syntax: WHY` | as above, and Kraken has no spelling for it (segment prefixes, `%eip`, `lock`, …) | none |
| `kraken-only: …` | Kraken accepts what both assemblers reject: `_`, `0o`, `08`, `--` comments, `movabs` read as `mov`, `jmpq label` | `parse T` = `parse canon` (or `kcanon`) |
| `kraken-accepts, Enc refuses, the assembler rejects: MSG` | no instruction exists (`pushb`, `leab`, `%ah` with REX, EVEX-only registers in legacy forms, …) | `Enc` refuses under every hint |
| `GNU as rejects …`, `LLVM MC rejects …` | one assembler rejects, the other agrees with `Enc` | the other assembler's bytes = `Enc` |
| `enc-refuses: WHY; CPU = Kraken`, `enc-other-encoding: WHY; CPU = Kraken` | Kraken parses T, `Enc` has no arm (`addps`, `subps`, zmm, registers 16-31, out-of-range values) or picks another encoding (EVEX mnemonics read as VEX) | the CPU running the assembler's bytes = Kraken's interpreter on 3 start states |
| `…: GNU as encodes it in APX EVEX map 4; the CPU has no APX` | SHA instructions with registers 16-31 | bytes = `62` with map 4, and SIGILL on 3 start states |
| `` `.align N, F` with F > 255 ``, `LLVM MC encodes push $imm … as pushw` | the assembler truncates a value `Enc` refuses | the truncated bytes |
| `` `movabs` with an address `` | the assembler uses the moffs form, `Enc` the ModRM form | same prefixes, register and address in both byte strings |
| `kraken-accepts a data word whose value does not fit` | `.short 70000`, `.short farL`: the assembler or the linker rejects it | the literal is outside the word's range, or the linker's overflow message |
| `…, not run: WHY` | the CPU run is not possible (a label, an absolute or rip-relative address, more than one instruction) | none: listed as a gap |
| `SEM-DIFF (…)` | the CPU and Kraken differ on a row above | none: a finding |
| `UNMAPPED` | no rule applies | none: a finding |

## Planted mutations

`GPARSE_MUTATE=enc` flips the last byte of every instruction `Enc` produces; `GPARSE_MUTATE=imm`
makes the parser read the first `$N` of every line as `$N+1`. Either must turn rows into
`DISAGREE`, `SEM-DIFF` or `UNMAPPED`; the results are in `results/mutate-*.txt`.

## Results

`results/` holds, for seeds 1 and 2 (200,000 lines each) and the corpus, `report.txt` (class
table, completeness by axis, hits per syntax rule of `Kraken/X64/Parser/Syntax.lean`, examples)
and `sem-check.txt` / `sem-mutate.txt`; `results/SHA256SUMS` lists the hashes of each run's
`cases.jsonl`, `rows.tsv`, `classes.tsv` and `sem.jsonl`, which a rerun reproduces byte for byte.
