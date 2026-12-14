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
test/gparse/run.sh $WORK/W $WORK/m-none 1 20000                    # planted mutations (self-test)
GPARSE_MUTATE=enc test/gparse/run.sh $WORK/W $WORK/m-enc 1 20000
GPARSE_MUTATE=imm test/gparse/run.sh $WORK/W $WORK/m-imm 1 20000
python3 -I test/gparse/escapes.py $WORK/m-none $WORK/m-enc enc       # mutated rows not flagged
python3 -I test/gparse/escapes.py $WORK/m-none $WORK/m-imm imm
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
   syntax node kinds of the parse of the line and of the canon, for the rule hits and the
   completeness tally).
4. `classify.py select` picks the rows that need a CPU run; `gparse sem` turns each into sweep K
   cases (one instruction, its memory operand placed in the data region, three start states);
   `test/hw/sweep-k/sweep_hw.c` runs the assembler's bytes natively and `check.py` compares the
   CPU with Kraken's `Instr.interp` (`sem.jsonl`). `check.py --mutate` checks that the comparison
   catches a flipped flag, register, vector register, memory byte or rip (`sem-mutate.txt`).
5. `classify.py report` classifies every row (`classes.tsv`: every row that is not `agree`, with
   its check) and prints the class table, a table of class groups, the completeness tally by
   generator axis and by syntax rule of the canon's parse, and the rule hits.

`corpus.py` writes `cases.jsonl` from real texts instead of the generator: the pinned Kraken's
`Kraken/X64/Test/asm/*.S` and `⸨prog| … ⸩` blocks of `Kraken/X64/Examples/`, leanVM's
`formal/lean_sig_asm/rustc/asm/*x86_64.s`, and `fixed.txt`, the gate's fixed regression lines
(one per finding). `X@GOTPCREL` is renamed `ext@GOTPCREL` (the layout's GOT slot) and every other
symbol `farL`, so the lexing of the real label and symbol names is not exercised; directives the
case layout cannot hold are listed in `corpus-skip.tsv`.

## Classes

Every row gets one class by the fixed rules of `classify.py`. A row that no rule explains is
`UNMAPPED`; a row whose bytes contradict a parse is `DISAGREE`. Where `Enc` produces bytes for the
parse of the line or of its canon and they differ from the assembler's, only a byte-checked named
difference (`evex_vs_vex`, `moffs_same`, the `nop N` form) keeps the row out of `DISAGREE`, before
any CPU run; and where `Enc` encodes the canon to the assembler's bytes but not the parse of the
line, the row is `DISAGREE` unless it is P1 (`parse T` = `parse kcanon`). A CPU run counts as a check only if at least one of its three start states completes
on both sides and they agree (`agree`, `agree-masked`); runs where both sides fault on every state
form a class without a check.

| class | meaning | check |
|---|---|---|
| `agree`, `agree(hint)` | `Enc(parse T)` = the assembler's bytes, under the default hint or another | bytes |
| `DISAGREE:P1 …` | a leading-zero literal (`010`): Kraken reads decimal, the assemblers octal (I-301) | `parse T` = `parse kcanon`, and: bytes = `Enc(parse canon)`; or the `nop N`, moffs or truncated form of the canon's value; or, where `Enc` refuses both readings or encodes them otherwise (`enc-refuses`, `enc-other-encoding` in the name), the CPU = Kraken on the canon and ≠ Kraken on T |
| `DISAGREE` | `Enc(parse T)` or `Enc(parse canon)` differs from the bytes and no named difference applies | none: a finding |
| `P3: GNU as …` | `nop N`: GNU as reads `nopl N` (an absolute memory operand) (DESIGN §5.5) | bytes = `0f 1f 04 25 le32(N)` ++ `Enc` of the rest |
| `P3: LLVM MC rejects …` | LLVM MC rejects `nop N` | the AST is `nop N`, and the message (no bytes) |
| `kraken-rejects` | Kraken rejects T, the assembler accepts it | bytes = `Enc(parse canon)`; or, where `Enc` refuses the canon or it is an EVEX-only mnemonic, the CPU = Kraken on the canon |
| `kraken-rejects, canon: …` | as above, through a named difference of the canon: moffs, `nop N`, truncation, APX | that difference's byte check; for the truncations the bytes are compared with the canon's text only (Kraken rejected the line, and its parse of the canon is not compared: `rows.tsv` holds no AST of the canon) |
| `kraken-rejects, no Kraken syntax: WHY` | Kraken has no spelling for it (segment prefixes, `%eip`, `lock`, …) | none |
| `kraken-rejects, corpus line outside Kraken's grammar` | a mined line Kraken rejects (`.byte`, `.p2align`, `ud2`) | none |
| `kraken-only: …` | Kraken accepts what both assemblers reject: `_`, `0o`, `08`, `--` comments, `movabs` read as `mov`, `jmpq label` | `parse T` = `parse canon` (or `kcanon`); no assembler bytes |
| `kraken-accepts, Enc refuses, the assembler rejects: REASON` | a fixed list of reasons (`REFUSED`), each a predicate on Kraken's AST with the messages it may give: no such width (`pushb`, `pushl`, `leab`, `imulb` with two or three operands), `%ah` with a REX operand, registers 16-31 without EVEX, a vector width the mnemonic lacks, a displacement or immediate beyond its field, a label in an 8- or 16-bit immediate, alignment not a power of 2, `movzx` from 32 bits, 16-bit `adcx`/`adox`; any other row is `UNMAPPED` | `Enc` refuses under every hint; the AST and the message match the reason (no bytes) |
| `GNU as rejects …`, `LLVM MC rejects …` | one assembler rejects with the named message, the other agrees with `Enc`; any other message is `UNMAPPED` | the other assembler's bytes = `Enc` |
| `enc-refuses: WHY; CPU = Kraken`, `enc-other-encoding: WHY; CPU = Kraken` | Kraken parses T, `Enc` has no arm (`addps`, `subps`, zmm, registers 16-31, out-of-range values) or picks the VEX form of an EVEX-only mnemonic | the CPU running the assembler's bytes = Kraken's interpreter on 3 start states |
| `…; not checked: the CPU and Kraken fault on 3 start states` | as above, but no state completes | none |
| `…: GNU as encodes it in APX EVEX map 4; the CPU has no APX` | SHA instructions with registers 16-31 | bytes = `62` with map 4, and SIGILL on 3 start states (no operand check) |
| `` `.align N, F` with F > 255 ``, `LLVM MC encodes push $imm … as pushw` | the assembler truncates a value `Enc` refuses | the truncated bytes (`.align`: `F & 0xff` repeated up to the next multiple of N from the line's address), and Kraken's AST holds the canon's values |
| `` `movabs` with an address `` | the assembler uses the moffs form, `Enc` the ModRM form | same prefixes, register and address in both byte strings; equal bytes after it |
| `kraken-accepts a data word whose value does not fit` | `.short 70000`, `.short farL`: the assembler or the linker rejects it | the literal is outside the word's range, or the linker's overflow message (no bytes) |
| `…, not run: WHY` | the CPU run is not possible (a label, an absolute or rip-relative address, more than one instruction) | none |
| `SEM-DIFF (…)` | the CPU and Kraken differ on a row above | none: a finding |
| `UNMAPPED` | no rule applies | none: a finding |

The report's group table counts the rows of each kind. Its rule table gives, per syntax rule, the
accepted lines with at least one row in a class with a check on bytes or on the CPU (`checked`;
`UNCHECKED` and `checked` in `classify.py` name the others).

## Planted mutations

`GPARSE_MUTATE=enc` flips the last byte of every instruction `Enc` produces; `GPARSE_MUTATE=imm`
makes the parser read the first `$N` of every line as `$N+1`, in the line and in its canon. Each
must turn rows into `DISAGREE`, `SEM-DIFF` or `UNMAPPED`. `escapes.py` lists, by class, the rows
a mutation changed that the gate does not flag: rows with no assembler bytes (`both-reject`,
`kraken-only`, the named reasons for `Enc` refusing), classes whose check is not `Enc`'s bytes
(EVEX-only mnemonics checked on the CPU, `nop N`), rows not run, and CPU runs where the three start
states do not separate the two readings (a shift count beyond the width, a `bt` bit on which the
states agree). The three states are a sample. Results: `results/mutate-*.txt`,
`results/escapes-*.txt`.

## Results

`results/` holds, for seeds 1 and 2 (200,000 lines each) and the corpus, `report.txt` (class
table, groups, completeness by axis and by rule, hits per syntax rule of
`Kraken/X64/Parser/Syntax.lean`, examples)
and `sem-check.txt` / `sem-mutate.txt`; `results/SHA256SUMS` lists the hashes of each run's
`cases.jsonl`, `rows.tsv`, `classes.tsv` and `sem.jsonl`, which a rerun reproduces byte for byte.
