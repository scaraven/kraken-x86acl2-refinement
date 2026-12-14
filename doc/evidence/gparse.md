# Gate G-parse: Kraken's AT&T parser against GNU as and LLVM MC, through `Enc`

This record was written with Claude (Anthropic) under the direction of the repository's author.

The tool, its commands and the class definitions are in `test/gparse/README.md`; the outputs are
in `test/gparse/results/`. Run on 2026-12-14 on an AMD EPYC 9254 (Zen 4), Kraken
`scaraven/kraken@f714b538`, GNU as 2.42, LLVM MC 23.1.1 (the clang shipped with Lean v4.36.0).

## Method

G-enc (`doc/evidence/genc.md`) starts from Kraken's AST and checks the printers. G-parse starts
from text. For each line T, Kraken's `Kraken.X64.Parser.parse` gives a program A or an error;
`Enc.encodeAtX` encodes A at the address and with the labels of the linked ELF; GNU as and LLVM
MC assemble T in the same layout. The encoder is proved against x86isa, so `Enc(A)` stands for
what Kraken's semantics of A executes.

* **Lines.** `gen.py` draws one line per case from a grammar of the forms Kraken's syntax
  accepts, plus forms it does not. Axes (each tagged on the line): number bases (decimal, hex
  in both cases, octal with a leading zero, binary, `0o`, `_`, character literals, `~`,
  sums), signs (`+N`, `- N`), case of mnemonics and registers, whitespace (tabs, around `%`,
  commas, parentheses, leading and trailing), `#`, `/* */` and `--` comments, two statements on
  a line, aliases (`movabs`, `movsxd`/`movslq`, `.2byte`/`.4byte`/`.8byte`/`.int`/`.word`,
  `.balign`/`.p2align`/`.nops`, `repe`, three-operand `imul`, string-instruction operands),
  suffix-less mnemonics, memory operands (no base, no index, no scale, rip-relative,
  `@GOTPCREL`, absolute, address size 32, `%eip`, segment prefixes), symbols and symbol
  differences, `nop N`, `.align` with fill, data words, labels. `corpus.py` adds 5,707 lines
  from real texts: the pinned Kraken's `Kraken/X64/Test/asm/*.S` (82 files) and
  `Kraken/X64/Examples/` (`⸨prog| … ⸩` blocks), leanVM's `signatures-x86_64.s` and
  `wrapper-x86_64.s` (`formal/lean_sig_asm/rustc/asm/`), and the fixed regression line.
* **Hints.** The default hint is the assembler's (genc: `nops` = the assembler's nop style);
  `agree(hint)` is a match under another hint of `hintsToTryX`.
* **Canon.** Each generated line carries `canon`, the assembler's meaning in Kraken's core
  spelling, and `kcanon`, Kraken's reading where the two differ by design (a leading-zero
  literal). When Kraken rejects T, the assembler's bytes are checked against `Enc(parse canon)`.
* **Semantic runs.** When Kraken parses T and `Enc` does not produce the assembler's bytes (it
  has no arm, or picks another encoding), the assembler's bytes run natively
  (`test/hw/sweep-k/sweep_hw.c`) and Kraken's `Instr.interp` runs on the same three start states
  (registers, flags, vector registers and the data region from sweep K's generator; the memory
  operand placed in the data region). `check.py` compares them; its mutation self-test
  (flags, a register, a vector register, a memory byte, rip) catches every case in each run.

## Numbers

Rows per assembler (each line is one row for GNU as and one for LLVM MC). Class groups; every
class with its check is in `results/seed*-report.txt`.

| group | seed 1 GNU | seed 1 LLVM | seed 2 GNU | seed 2 LLVM |
|---|---:|---:|---:|---:|
| `agree`, `agree(hint)` | 132,026 | 131,796 | 132,422 | 132,260 |
| `kraken-rejects`, checked through the canon | 29,329 | 25,170 | 28,921 | 24,848 |
| `kraken-rejects`, no Kraken syntax | 5,266 | 4,828 | 5,103 | 4,706 |
| Kraken accepts, `Enc` refuses, the assembler rejects | 11,189 | 12,120 | 11,396 | 12,348 |
| `both-reject` | 6,858 | 11,455 | 6,839 | 11,309 |
| `Enc` refuses or uses another encoding; CPU = Kraken | 5,521 | 5,430 | 5,475 | 5,360 |
| `kraken-only` (both assemblers reject) | 4,633 | 4,633 | 4,754 | 4,754 |
| **`DISAGREE:P1`** (I-301) | **2,289** | **2,252** | **2,191** | **2,145** |
| not run on the CPU (label, absolute or rip-relative address, several instructions) | 862 | 784 | 831 | 760 |
| one assembler rejects, the other's bytes = `Enc` | 619 | 756 | 631 | 707 |
| P3 (`nop N`) | 554 | 589 | 589 | 622 |
| GNU as emits APX EVEX map 4 (SHA on registers 16-31); SIGILL | 683 | 0 | 685 | 0 |
| truncations (`.align` fill > 255, LLVM `pushw`), `movabs` moffs | 171 | 187 | 163 | 181 |
| `DISAGREE` (unattributed), `SEM-DIFF`, `UNMAPPED` | 0 | 0 | 0 | 0 |
| total | 200,000 | 200,000 | 200,000 | 200,000 |

* **Semantic runs:** 42,111 (seed 1) and 41,118 (seed 2) CPU cases (three per line and
  assembler). Every difference between the CPU and Kraken is in a named class: Kraken run on a
  P1 line (`CPU != Kraken(text)`, `CPU = Kraken(canon)`) or SIGILL on APX bytes. The mutation
  self-test caught 39,140 of 39,140 (seed 1) and 38,161 of 38,161 (seed 2) per kind.
* **Rule hits.** `Kraken/X64/Parser/Syntax.lean` has 690 syntax rules (the `x64_*` categories).
  10 are out of domain: 8 antiquotations (`❰ … ❱`, Lean terms only) and `addps`/`subps` (no `Enc`
  arm; their lines still run on the CPU). Each of the other 680 is hit by at least 100 accepted
  lines in each seed (minimum 207 in seed 1, 207 in seed 2).
* **Corpus:** 5,707 lines, 5,570 `agree` per assembler, 124 lines outside Kraken's grammar
  (`.byte` 152 rows, `.p2align` 92, `ud2` 4; GNU and LLVM together), 10 run on the CPU and equal
  to Kraken, 2 P3, and the regression line `DISAGREE:P1`. 225 lines are not cases
  (`results/corpus-skip.tsv`: CFI, section and symbol directives, strings).
* **Reproducibility.** A second seed-1 run reproduced `cases.jsonl`, `rows.tsv`, `kinds.tsv`,
  `classes.tsv`, `report.txt`, `sem.jsonl` and the CPU results byte for byte
  (`results/SHA256SUMS`). Generation uses its own PRNG.
* **Planted mutations** (seed 1, 20,000 lines; `results/mutate-*.txt`). Unmutated: 0 `DISAGREE`,
  0 `SEM-DIFF`, 0 `UNMAPPED`. `GPARSE_MUTATE=enc` (the last byte of every encoded instruction
  flipped): 26,187 `DISAGREE`, 303 `SEM-DIFF`, 138 `UNMAPPED` rows. `GPARSE_MUTATE=imm` (the
  parser reads the first `$N` as `$N+1`): 2,072 `DISAGREE`, 1,415 `SEM-DIFF`, 51 `UNMAPPED`.

## Findings

**I-301 (P1): a literal with a leading zero is read as decimal.** Minimal reproducer, the
regression line of `fixed.txt` (`results/corpus-report.txt`, row 0):

| | |
|---|---|
| text | `movq $010, %rax` |
| Kraken's AST | `Instr.regular .W64 .W64 (Operation.mov (RegOrMem.reg (Reg.low .rax .W64)) (Operand.imm (ConstExpr.int64 10)))` |
| `Enc` of the AST | `48 c7 c0 0a 00 00 00` |
| GNU as | `48 c7 c0 08 00 00 00` |
| LLVM MC | `48 c7 c0 08 00 00 00` |

The same holds for displacements, data words, `.align`, `nop N` and scales (`(%rax,%rbx,010)`:
Kraken rejects scale 10, both assemblers read 8). Kraken's AArch64 parser has the same rule
(`add x0, x1, #010` is 10; both assemblers emit `91002020`, `#0x8`). Kraken also accepts `0o17`,
`1_000` and `08`, which both assemblers reject (`kraken-only`). Draft issue:
`issues/301-kraken-leading-zero-octal/` (`repro.sh`, `repro.out`); DESIGN §7 and the parser row
of §2.6. It does not affect a proved statement: Claim E compares the ELF's bytes with `Enc` of the
parsed program, so such a literal fails that check (`movq $010` gives `0a` where the ELF has
`08`).

**Known classes, no new bug:**
* P3 (DESIGN §5.5): GNU as reads `nop N` as `nopl N` with an absolute memory operand; LLVM MC
  rejects it.
* Kraken accepts lines that no assembler encodes, and `Enc` refuses them too: `pushb`, `popb`,
  `leab`, `%ah` with a REX operand, registers 16-31 in legacy SSE forms, misaligned `.align`.
* Kraken reads the EVEX-only mnemonics `vmovdqu8`/`16`/`64` and `vmovdqa64` (with xmm or ymm) as
  their VEX forms; the assemblers emit EVEX. The CPU runs agree with Kraken.
* Kraken accepts `sha256*` on xmm16-31. GNU as encodes them with APX (EVEX map 4), which this CPU
  lacks (SIGILL); LLVM MC rejects them.
* One assembler rejects what the other encodes as `Enc` does: GNU as rejects a negative imm8 for
  shifts, `bt` and `palignr`; LLVM MC rejects `movsxd` and `call`/`jmp`/`callq`/`jmpq %reg`
  without `*`.
* Kraken accepts a data word whose value does not fit (`.short 70000`, `.short farL`); the
  assembler or the linker rejects it.

**Completeness** (`kraken-rejects`, tallied by axis in each report): Kraken is case-sensitive
(upper-case mnemonics and registers are the largest groups), and has no syntax for `/* */`
comments, `% reg`, character literals, `~`, sums, number-first constants, segment prefixes,
`%eip`, `lock`, `rex64`, `notrack`, `cqto`, `int3`, `ret $N`, `.balign`, `.p2align`, `.nops`,
`.byte`, `ud2` and `movsxd` to a 16- or 32-bit register.

## Not covered

* Lines whose CPU run is not possible are classified but not checked: a label operand, an
  absolute or rip-relative memory operand, or more than one instruction (862 and 784 rows in
  seed 1; listed in `sem-skip.tsv` of each run).
* Kraken's Intel-syntax parser, the AArch64 parser (beyond I-301's reproducer) and directives
  other than `.align`, the data words, labels and `.text`.
* The completeness classes without a Kraken spelling carry no check: they record a rejection.
* `Enc` is the bridge: a bug that Kraken's parser and `Enc` share (the same wrong reading on both
  sides) would agree here; the assemblers' bytes are the reference only for text they accept.
