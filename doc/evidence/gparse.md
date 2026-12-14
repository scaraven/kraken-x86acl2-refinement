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

Rows per assembler (each line is one row for GNU as and one for LLVM MC), from the group table of
`results/seed*-report.txt`; every class with its check is in the class table there. The runs were
redone after review round 1 (classifier, generator and corpus fixes), so these numbers replace the
first ones. Review round 2 tightened the classifier (below); reclassifying the same runs moved no
row between groups except the split of the truncation group.

| group | check | seed 1 GNU | seed 1 LLVM | seed 2 GNU | seed 2 LLVM |
|---|---|---:|---:|---:|---:|
| `agree`, `agree(hint)` | bytes | 130,946 | 130,713 | 130,886 | 130,716 |
| Kraken rejects; bytes = `Enc(parse canon)` | bytes | 27,661 | 23,701 | 27,584 | 23,687 |
| Kraken rejects; CPU = Kraken(parse canon) | CPU | 1,096 | 1,074 | 1,079 | 1,066 |
| Kraken accepts, `Enc` refuses or uses another encoding; CPU = Kraken | CPU | 6,379 | 6,311 | 6,478 | 6,389 |
| **`DISAGREE:P1`** (I-301) | bytes or CPU | **2,314** | **2,277** | **2,269** | **2,240** |
| truncations (`.align` fill > 255, LLVM `pushw`), `movabs` moffs | bytes | 1,005 | 1,018 | 917 | 930 |
| Kraken rejects; the assembler truncates the canon's value | bytes vs the canon's text (no Kraken parse) | 1 | 2 | 7 | 8 |
| P3, GNU as `nopl N` | bytes | 582 | 0 | 596 | 0 |
| one assembler rejects, the other's bytes = `Enc` | bytes (other row) | 601 | 751 | 592 | 679 |
| Kraken accepts, `Enc` refuses, the assembler rejects: named reason | none (AST and message) | 11,440 | 12,231 | 11,418 | 12,261 |
| `both-reject` | none | 6,660 | 11,237 | 6,745 | 11,231 |
| Kraken rejects, no Kraken spelling | none | 5,112 | 4,708 | 5,138 | 4,722 |
| `kraken-only` (both assemblers reject) | parse T = parse canon, no bytes | 4,037 | 4,037 | 4,192 | 4,192 |
| not run on the CPU (label, absolute or rip-relative address, several instructions) | none | 1,277 | 1,191 | 1,188 | 1,113 |
| GNU as emits APX EVEX map 4 (SHA on registers 16-31) | SIGILL only | 784 | 0 | 818 | 0 |
| P3, LLVM MC rejects `nop N` | none (AST, message) | 0 | 564 | 0 | 588 |
| data word out of range, the assembler or linker rejects | none (range, message) | 89 | 174 | 73 | 158 |
| the CPU and Kraken fault on every start state | none | 16 | 11 | 20 | 20 |
| `DISAGREE` (unattributed), `SEM-DIFF`, `UNMAPPED` | | 0 | 0 | 0 | 0 |
| total | | 200,000 | 200,000 | 200,000 | 200,000 |

The "not run" group includes the `kraken-rejects, canon not run` rows; the APX group includes the
rows where Kraken rejects the line and the canon is an APX form.

* **Semantic runs:** 48,039 (seed 1) and 48,552 (seed 2) CPU cases (three start states per row). The
  runs whose verdict is not `agree` fall in: GNU's APX bytes (`SOUND-fault`, SIGILL); a P1 line run
  with Kraken's reading (`CPU != Kraken(text)`, the canon's run agreeing); and LLVM's `pushw` rows
  (39 `SOUND-diff` runs per seed: the CPU pushes 2 bytes, Kraken 8), whose class is decided by the
  bytes, not by the run. The mutation self-test of `check.py` mutates the cases where both sides
  complete and agree (`agree`, `agree-masked`: 45,092 and 45,503) and caught every one of each kind.
* **Rule hits.** `Kraken/X64/Parser/Syntax.lean` has 690 syntax rules (the `x64_*` categories).
  15 are out of domain: 8 antiquotations (`❰ … ❱`, Lean terms only), `addps`/`subps` (no `Enc` arm;
  their lines still run on the CPU), and `pushb`, `pushl`, `popb`, `popl`, `leab` (no such
  instruction in 64-bit mode; both assemblers reject them and `Enc` refuses, so no line of them
  can reach a byte or CPU check). Each of the other 675 is hit, in each seed, by at least 100
  accepted lines that have a row with a check on bytes or on the CPU (minimum 112 in seed 1, 102
  in seed 2, both `movabsb`), and by at least 205 accepted lines.
* **Completeness** is tallied by the generator's axis and, per row, by the syntax rules of
  Kraken's parse of the canon (a rejected line has no parse of its own); both tables are in the
  reports.
* **Corpus:** 5,707 lines (the 43 `@GOTPCREL` lines of leanVM's texts keep the GOT slot),
  5,570 `agree` or `agree(hint)` rows per assembler, 124 lines outside Kraken's grammar
  (`.byte`, `.p2align`, `ud2`), 10 run on the CPU and equal to Kraken, 2 P3, and the regression
  line `DISAGREE:P1`. 225 lines are not cases (`results/corpus-skip.tsv`: CFI, section and
  symbol directives, strings).
* **Reproducibility.** A second seed-1 run reproduced `cases.jsonl`, `rows.tsv`, `kinds.tsv`,
  `classes.tsv`, `report.txt`, `sem.jsonl` and the CPU results byte for byte
  (`results/SHA256SUMS`). Generation uses its own PRNG.
* **Planted mutations** (seed 1, 20,000 lines; `results/mutate-*.txt`, `results/escapes-*.txt`).
  Unmutated: 0 `DISAGREE`, 0 `SEM-DIFF`, 0 `UNMAPPED`. `GPARSE_MUTATE=enc` (the last byte of every
  encoded instruction flipped): 31,284 `DISAGREE`, 122 `UNMAPPED`; of the 32,928 rows whose `Enc`
  bytes changed, 1,522 are not flagged. `GPARSE_MUTATE=imm` (the parser reads the first `$N` as
  `$N+1`): 3,509 `DISAGREE`, 296 `SEM-DIFF`, 88 `UNMAPPED`; of the 4,980 rows whose parse changed,
  1,089 are not flagged. The unflagged rows are in classes with no assembler bytes (`both-reject`,
  `kraken-only`, the named reasons for `Enc` refusing), classes whose check is not `Enc`'s bytes
  (EVEX-only mnemonics and P1 lines checked on the CPU, `nop N`), rows not run, and 21 `imm` rows
  whose CPU runs do not separate the two readings: shift counts beyond the width give the same
  result, and `bt $255` against `bt $256` on a 16-bit register agrees on the three start states. The
  three start states are a sample: a reviewer's `addps`→`subps` mutation was missed by 2 of 70 rows
  (their twin rows were caught). A reviewer's register perturbation, an external review run that no
  command of this repository regenerates (`GPARSE_MUTATE` has only the `enc` and `imm` modes; seed
  1, 20,000 lines, a register of the text changed after assembling), found 42 rows of leading-zero
  lines that the P1 CPU-run class held although Kraken's parse was not its predicted reading; since
  round 2 that class requires parse T = parse kcanon, and a line whose canon `Enc` encodes to the
  bytes while `Enc` of its own parse does not is `DISAGREE` without a CPU run: the 42 rows are now
  22 `DISAGREE` and 20 `SEM-DIFF`, and 2 further rows of that run (not run on the CPU: an absolute
  address) are `DISAGREE`.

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

The same holds for displacements, data words, `.align`, `nop N`, `movabs` addresses and scales
(`(%rax,%rbx,010)`: Kraken rejects scale 10, both assemblers read 8). Kraken's AArch64 parser has
the same rule (`add x0, x1, #010` is 10; both assemblers emit `91002020`, `#0x8`). Kraken also
accepts `0o17`, `1_000` and `08`, which both assemblers reject (`kraken-only`). Draft issue:
`issues/301-kraken-leading-zero-octal/` (`repro.sh`, `repro.out`); DESIGN §7 and the parser row
of §2.6. It does not affect a proved statement: Claim E compares the ELF's bytes with `Enc` of the
parsed program, so such a literal fails that check (`movq $010` gives `0a` where the ELF has
`08`).

**Known classes, no new bug:**
* P3 (DESIGN §5.5): GNU as reads `nop N` as `nopl N` with an absolute memory operand; LLVM MC
  rejects it.
* Kraken accepts lines that no assembler encodes, and `Enc` refuses them too. The reasons are a
  fixed list (`REFUSED` in `classify.py`): `pushb`, `pushl`, `popb`, `popl`, `leab` and two- and
  three-operand `imulb`; `%ah`-`%dh` with an operand that needs REX; registers 16-31 in a form
  without EVEX; ymm or zmm where the mnemonic has no such width; displacements beyond 32 bits;
  immediates beyond their field (shift counts of 256, `pushq $2147483648`); a label in an 8- or
  16-bit immediate (the assembler or the linker reports the overflow); `.align` with a count that
  is not a power of 2; `movzx` from a 32-bit register; 16-bit `adcx`/`adox`.
* Kraken reads the EVEX-only mnemonics `vmovdqu8`/`16`/`64` and `vmovdqa64` (with xmm or ymm) as
  their VEX forms; the assemblers emit EVEX. The CPU runs agree with Kraken.
* Kraken accepts `sha256*` on xmm16-31. GNU as encodes them with APX (EVEX map 4), which this CPU
  lacks (SIGILL); LLVM MC rejects them.
* One assembler rejects what the other encodes as `Enc` does: GNU as rejects a negative imm8 for
  shifts, `bt` and `palignr`; LLVM MC rejects `movsxd` and `call`/`jmp`/`callq`/`jmpq %reg`
  without `*`.
* LLVM MC encodes `push $imm` with an immediate beyond 32 bits as `pushw` with the immediate
  truncated; GNU as rejects it; `Enc` refuses.
* Kraken accepts a data word whose value does not fit (`.short 70000`, `.short farL`); the
  assembler or the linker rejects it.

**Completeness** (`kraken-rejects`, tallied in each report by generator axis and by the canon's
syntax rules): Kraken is case-sensitive (upper-case mnemonics and registers are the largest
groups), and has no syntax for `/* */` comments, `% reg`, character literals, `~`, sums,
number-first constants, segment prefixes, `%eip`, `lock`, `rex64`, `notrack`, `cqto`, `int3`,
`ret $N`, `.balign`, `.p2align`, `.nops`, `.byte`, `ud2` and `movsxd` to a 16- or 32-bit register.

## Not covered

* Classes without a check on bytes or execution (counted in the table above): both assemblers
  reject; no Kraken spelling; Kraken accepts and both the assembler and `Enc` refuse (named from
  the AST and the message, no bytes); `kraken-only` (two Kraken parses compared, no assembler
  bytes); P3 on LLVM; data words that do not fit; CPU runs where both sides fault on every start
  state; GNU's APX bytes (SIGILL, no operand compared).
* Lines whose CPU run is not possible: a label operand, an absolute or rip-relative memory
  operand, or more than one instruction (1,277 and 1,191 rows in seed 1, 1,188 and 1,113 in seed
  2, `kraken-rejects, canon not run` included; listed in `sem-skip.tsv` of each run).
* The CPU runs use three start states per row, a sample: a misreading that the three states do not
  separate is missed (see the planted mutations).
* The corpus renames every symbol (`X@GOTPCREL` to `ext@GOTPCREL`, any other to `farL`) and mines
  only the `⸨prog| … ⸩` blocks of the Examples, so the lexing of real label and mangled symbol
  names is not exercised.
* Kraken's Intel-syntax parser, the AArch64 parser (beyond I-301's reproducer) and directives
  other than `.align`, the data words, labels and `.text`.
* `Enc` is the bridge: a bug that Kraken's parser and `Enc` share (the same wrong reading on both
  sides) would agree here; the assemblers' bytes are the reference only for text they accept.
