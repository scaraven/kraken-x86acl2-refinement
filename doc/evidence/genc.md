# Gate G-enc: printers and assemblers against `Enc.encode`

The tool, the method and the class definitions are in `test/genc/README.md`. The raw output is
`test/genc/results.txt`; `test/genc/causes.txt` gives the cause of every case that neither
agrees nor is rejected by both sides (rules in `test/genc/causes.py`). That run used seed 1:
3000 instructions (21 directed, 2979 random; 2158 in the parser's image, that is,
`parse (ATT.instr i) = [i]`) and 600 data words (16 directed, 584 random; 250 in the parser's
image).

Tools:
* GNU as 2.42 and GNU ld.
* LLVM MC 23.1.1, via `rustc 1.99.1` `global_asm!`, in AT&T and Intel syntax.
* `Enc.encode` from `KrakenRefinement/Encoder/Core.lean`, at the address the linker gave each
  case and with the labels from the linked ELF. Data words need no encoder: their expected bytes
  are the little-endian value of `ConstExpr.interp` over `[addr, addr + n)`.

## What the gate shows

1. **The reference text agrees with `encode`, and no encoder bug was found.**
   * The reference text has the same meaning in assembler syntax (README).
   * Assembled from it, the instruction bytes equal `encode` in 2172 cases with GNU and 2167
     with LLVM (2159 / 2140 with the default hint, 13 / 27 with another hint). Both sides
     reject 663 (GNU) and 660 (LLVM) cases.
   * Every remaining case has a cause in `causes.txt` (table below; no row is unmapped). None
     is a case where `encode` produces bytes that the assembler, given an unambiguous text,
     encodes differently.
   * During development the gate found one encoder difference. LLVM puts the `rep` prefix
     before the operand-size prefix (`f3 66 ab`), and GNU puts it after (`66 f3 ab`). This
     became the `repFirst` hint. The ELF check is unchanged after the hint was added (1817/1819).
   * At address size 32 `encode` takes a displacement modulo `2^32`, as Kraken's
     `AddrExpr.interp` and the hardware do (#1893, `adcx 4294967295(%r15d,%r14d,2), %r15` →
     `67 66 4f 0f 38 f6 7c 77 ff`, the assemblers' bytes).
   * The causes are checked against the bytes where a rule could hide an encoder bug: F4 needs
     `encode`'s bytes to be the assembler's with a `67` prefix in front, `aw32rip` needs a
     `(%rip)` operand, and data #290 needs a printed `.` and a value off by a non-zero multiple
     of the word's width. A row that fails its check is left unmapped.

2. **#290 and #291 are flagged, in instructions and in data words.** Counts by cause (from
   `causes.txt`; a case is counted once, under the first matching rule):

   | variant | #290 | #291 | `nop n` (§5.5) | data #290 | data #291 |
   |---|---|---|---|---|---|
   | GNU, AT&T | 120 | 58 | 74 | 136 | 56 |
   | LLVM, AT&T | 121 | 56 | 74 | 135 | 53 |
   | GNU, Intel | 119 | 0 | 0 | 136 | 0 |
   | LLVM, Intel | 121 | 0 | 0 | 133 | 0 |

   The Intel printer parenthesises every subexpression, so it has no #291; it prints `after`
   as `.` like the AT&T printer (#290). A data word with both bugs (its value is not off by a
   multiple of the width) counts under #291 for AT&T.

   Directed reproducers (`results.txt`, GNU and AT&T):
   * #290: `movq $., %rax` assembles to the instruction's start address. The AST means
     `after_current_instruction`. `encode` gives the address 7 bytes later, and the reference
     `movq $c0_e, %rax` agrees with `encode`.
   * #291: the AST is `10 - (3 - 1)`, printed as `movq $10-3-1, %rax`. The assembler gives 6
     and `encode` gives 8. Likewise `movq 64-16-8(%rsp)` gives disp 0x28 against 0x38.
   * §5.5: the AT&T printer prints `nop 5` and `nop 13`. GNU reads these as
     `nopl 5`/`nopl 13` with an absolute memory operand: 8 bytes, `0f 1f 04 25 05 00 00 00`.
     LLVM rejects them as ambiguous. This happens in the parser image too: 65 GNU cases and 54
     LLVM cases. The Intel printer prints `.nops n`, which is correct.
   * Data #290: both printers print `after_current_instruction` and `before_current_instruction`
     as the same text `.`, so the printer is not injective on data words. Kraken never evaluates
     a data word's expression (`Directive.interp` skips `.word`), so a value needs a convention:
     the gate takes the word to span `[addr, addr + n)`. Under it, `.word 8 (L - after)` prints
     as `.quad c3000_f-.`, the assembler (for which `.` is the word's start) emits `0x80`, and
     the AST's value is `0x78` (off by 8, #3000); `.word 8 after` prints as `.quad .` (#3002).
   * Data #291: `.word 8 (10 - (3 - 1))` prints as `.quad 10-3-1` (6, the AST means 8, #3004);
     `.word 4 (L - (L' + 4))` prints as `.long c3005_f-c3005_b+4` (`04 01 00 00` against
     `fc 00 00 00`, #3005).

3. **Parser image.** Parse → print → assemble agrees with `encode` (or with the data value), or
   both reject:
   * Instructions, reference text: 2073 of 2158 (GNU) and 2061 of 2158 (LLVM). The other 85 /
     97 are 60 oversized immediates, 17 `.align` fills above 255, 2 aw32 cases with oversized
     immediates, 1 (GNU) or 7 (LLVM) oversized displacements (all out of scope, F2), 5 GNU
     rejections of a negative 8-bit count, and 11 LLVM rejections of `.nops 0`.
   * Instructions, Kraken's own AT&T printer: 2008 (GNU) and 2007 (LLVM). The difference is the
     `nop n` cases.
   * Data words: 234 of 250 (GNU) and 214 of 250 (LLVM), with the reference text and with both
     Kraken printers alike. The other 16 / 36 are values too large for their width, which the
     assemblers reject (`dataBig`; GNU accepts some of them with a warning, and then its
     truncated bytes agree with Kraken's low bytes).

## Causes of every disagreement (`causes.txt`, seed 1)

Instruction variants first, then data variants. `ref` is the reference text.

| cause | GNU ref | LLVM ref | GNU AT&T | LLVM AT&T | GNU Intel | LLVM Intel | data: ref G/L | data: AT&T G/L | data: Intel G/L |
|---|---|---|---|---|---|---|---|---|---|
| P290 printer bug #290 | 0 | 0 | 120 | 121 | 119 | 121 | 0 / 0 | 136 / 135 | 136 / 133 |
| P291 printer bug #291 (AT&T) | 0 | 0 | 58 | 56 | 0 | 0 | 0 / 0 | 56 / 53 | 0 / 0 |
| P55 printer bug §5.5 (`nop n`) | 0 | 0 | 74 | 74 | 0 | 0 | | | |
| F1 Intel `push` width 16 | 0 | 0 | 0 | 0 | 1 | 1 | | | |
| F3 rip disp outside the parser's shape | 14 | 14 | 11 | 16 | 8 | 3 | | | |
| F3 `rel` target not a label | 0 | 0 | 8 | 8 | 10 | 4 | | | |
| F4 aw32 lost | 3 | 3 | 4 | 4 | 7 | 3 | | | |
| F5 Intel symbolic shift count | 0 | 0 | 0 | 0 | 1 | 0 | | | |
| GOT slot outside `@GOTPCREL` | 1 | 1 | 1 | 1 | 1 | 0 | 1 / 1 | 1 / 1 | 1 / 1 |
| F6 `.Nbyte`, N ∉ {1,2,4,8} | | | | | | | 2 / 2 | 2 / 2 | 2 / 2 |
| spell: a prefix sums two labels | 0 | 0 | 12 | 9 | 55 | 0 | 0 / 0 | 3 / 3 | 41 / 26 |
| llvmIntel: LLVM Intel parser | | | | | | 155 | | | |
| negimm8: GNU rejects negative imm8 | 8 | 0 | 8 | 0 | 8 | 0 | | | |
| nops0: LLVM rejects `.nops 0` | 0 | 13 | 0 | 0 | 0 | 13 | | | |
| reloc32: `R_X86_64_32` for a signed value | 3 | 3 | 1 | 2 | 1 | 0 | 1 / 1 | 0 / 0 | 0 / 0 |
| relocAw32: aw32 disp outside 32 bits | 2 | 2 | 1 | 1 | 2 | 0 | | | |
| trunc: oversized value, tagged (F2) | 85 | 91 | 85 | 91 | 85 | 91 | | | |
| truncTag: oversized value, tag misses (F2) | 3 | 2 | 2 | 1 | 3 | 0 | | | |
| dataBig: data value too large, rejected | | | | | | | 103 / 132 | 103 / 132 | 103 / 132 |
| isaWidth: width the ISA lacks | 27 | 25 | 23 | 22 | 15 | 6 | | | |
| aw32rip: aw32 rip-relative not covered | 19 | 19 | 15 | 15 | 15 | 15 | | | |

What each cause is:
* **P290, P291, P55**: known printer bugs (#290, #291, DESIGN §5.5). Meaning changes.
* **F1, F3, F4, F5, F6**: printer findings, below. F3 cases in the reference columns have no
  reference text (no assembler spelling exists), so the assembler "rejects" them there.
* **GOT slot**: `slot(ext)` outside the `x@GOTPCREL(%rip)` shape has no assembler spelling
  (#13 for instructions, `.quad slot(ext)` for data).
* **spell**: the printed text has the AST's meaning, but a prefix of it adds two labels of the
  same section (`c_f + c_f - c_b - …`), which an assembler cannot evaluate ("invalid operands",
  "expected relocatable expression", "too complex"). The reference text orders the terms so
  that every prefix is evaluable. Printer limitation, no meaning change.
* **llvmIntel**: LLVM MC's Intel parser rejects Kraken's label differences, `OFFSET (a - b)` and
  `[r + (b - a)]` ("unexpected token!", "cannot use more than one symbol in memory operand"),
  and `.` in an expression ("unknown token in expression"). GNU accepts them. Meaning unchanged;
  no spelling of a label difference was found that LLVM's Intel parser accepts.
* **negimm8**: GNU rejects negative 8-bit counts and offsets (`shld $-5`, `rcl $-1`, `bt $-5`,
  and #1962 at aw32). LLVM accepts them and agrees with `encode`.
* **nops0**: LLVM rejects `.nops 0`. GNU emits nothing and agrees. A size-0 directive cannot be
  in a layout anyway (`instrSize_pos`, as in I-2).
* **reloc32**: the value fits a sign-extended imm32 (or a 4-byte data word), and `encode` encodes
  it, but the assemblers emit `R_X86_64_32` (unsigned) and ld fails with "relocation truncated"
  (#543 `imull $-2147483648+c543_b, %ebp`; #423, #1658; data #3363 seed 1, #3308 seed 2).
* **relocAw32**: at address size 32 Kraken uses the displacement modulo `2^32`, and so does
  `encode`. GNU and LLVM refuse a value outside 32 bits for the 32-bit field (relocation
  truncated, or "value too large for field of 4 bytes"; #837, #2549).
* **trunc, truncTag**: `encode` refuses a value that does not fit its field; the assemblers keep
  the low bits (F2). `truncTag` are the cases where the AST tag `imm-oversize`/`disp-oversize`
  misses the oversize because labels cancel (#1869, #1971, #2051; LLVM #2561 `jmp *…`, an
  absolute address above `2^31` that LLVM truncates to a different, sign-extended address).
* **dataBig**: a data value that does not fit `n` bytes; GNU warns and truncates numbers (and
  then agrees), LLVM rejects them ("out of range literal value"), and both reject labels that
  do not fit (relocation truncated).
* **isaWidth**: ASTs the ISA lacks: `setcc` of width ≠ 8, `movsx` 32→32, `push` of 8 or 32 bits.
  `encode` gives `none`. Some printed forms are accepted by an assembler; the Intel printer drops
  the width of `push`, which then assembles as a 64-bit push.
* **aw32rip**: `addr32` rip-relative (eip-relative) is valid x86; `encode` does not cover it.
  The printer drops the aw32 anyway (F4).
* Seed 2 (`causes-seed2.txt`) has one more cause, **asmForm**: for `movq $e, %r14` with a
  symbolic `e` whose value needs 64 bits, the assemblers fix the imm32 form before the value is
  known and then reject it; `encode` uses `movabs` (#2922).

## New findings, with minimal reproducers

Kraken checkout: this repo's `.lake/packages/Kraken`. `ATT` is `Kraken.X64.ATT.instr`.

**F1. The Intel printer drops the 16-bit width of `push` with an immediate.** This changes the
meaning, and the instruction is in the parser image.
```lean
def i : Instr := .regular .W64 .W16 (.push (.imm (.int64 2)))
#eval Kraken.X64.ATT.instr i   -- "pushw $2"   (correct: 66 6a 02)
#eval toString i               -- "push 2"     (GNU and LLVM: 6a 02, a 64-bit push)
```

**F2. Assemblers silently truncate operands that Kraken's parser accepts.** Kraken's model
reads each of these as written. In every case `encode` refuses, so the refinement does not
depend on this. It does contradict the assumption that "the assembler rejects what does not
fit". Measured with LLVM MC 23.1.1 (rustc 1.99.1):
```
incq 8891928072367800985     -> 48 ff 04 25 99 82 ce 69   (address 0x69ce8299, no diagnostic)
movl $1, 4294967296          -> c7 04 25 00 00 00 00 ...  (address 0)
movl $1, 4294967295          -> c7 04 25 ff ff ff ff ...  (address -1 sign-extended)
andl $1002057477822110378, %eax -> 25 aa 5a 1c 8a         (no diagnostic)
.align 4, 300                -> 2c 2c                     (both assemblers, no diagnostic)
```
GNU as rejects the absolute addresses. It warns but accepts oversized immediates and base+disp
(`lea -4547545529856664635(%r9), %ebx` → disp `0x3cfa5bc5`, "shortened").

**F3. rip and `rel` constants outside the parser's shapes print with another meaning.**
* `.mem ⟨rip, none, int 4096 - after⟩` prints as `4096(%rip)`. That text means a disp of
  4096, while the AST's disp is `4096 - after`.
* `.mem ⟨rip, none, label L⟩` prints as `L(%rip)`.
* `.jmp (.rel (int 5))` prints as `jmp 5`.
These are known in spirit: the printer is only claimed correct on the parser's image.

**F4. aw32 is lost** when the memory operand has no register or uses rip.
Case #165 in `results.txt` is an address-size-32 `shrd` with the absolute address 2147483647.
It prints as `shrd $1, %ebx, 2147483647`, which assembles without `67`. Cases #867
(`testl $farL, 36`) and #2451 (`jmp *farL`) behave the same way.

**F5. The Intel printer prints a symbolic shift count without `OFFSET`.** In Intel syntax a bare
symbol is a memory operand. `Operand.toStr` in `PrintIntel.lean` adds `OFFSET` for this reason,
but the `ToString ShiftCountExpr` instance does not. The instruction is in the parser image. Found
by seed 2 (case #312, `llvm_intel`, class `enc-none,asm-accepts []`); seed 1 has it too (#122,
GNU Intel, `shrd DWORD PTR […], ebx, (((c122_b + 19) + …) - c122_b)`: "operand size mismatch").
```lean
def k : Instr := .regular .W64 .W64 (.shl (.reg .rbx) (.imm8 (.label "L")))
#eval Kraken.X64.ATT.instr k   -- "shlq $L, %rbx"
#eval toString k               -- "shl rbx, L"
-- parse (ATT.instr k) = [.instr k]: true
```
Assembling `a2: shl rbx, b2` (Intel syntax):
* LLVM MC 23.1.1 accepts it, with no diagnostic, as the APX NDD form `shl rbx, QWORD PTR [b2], 1`:
  `62 f4 e4 18 d1 24 25 <abs32 b2>`. This is a different instruction.
* GNU as 2.42 rejects it: "operand size mismatch for `shl'".
* A label difference `(b2 - a2)` is read as an immediate by GNU (`48 c1 e3 04`). LLVM rejects it
  ("cannot use more than one symbol in memory operand").

The impact is small: a label used as a shift count must fit in 8 bits, and `encode` refuses
#312 because its label value does not fit. The fix is
`| .imm8 v => (Operand.imm (w := .W8) v).toStr` (or `OFFSET` for every non-integer count). The
reproducers are `test/genc/repro-f5.lean` (printer) and `test/genc/repro-f5-intel.s` (assemble
with `rustc_as.sh repro-f5-intel.s o intel`, or with GNU as after adding
`.intel_syntax noprefix`).

**F6. Data words of a width other than 1, 2, 4 or 8 bytes print as a directive no assembler
knows.** `dataWordDirective` (both printers) prints `.word n e` as `.{n}byte`, citing "the GNU
`.<n>byte` spelling"; GNU as 2.42 has `.2byte`, `.4byte` and `.8byte` only. The AST is outside
the parser image (the parser never produces `.word 3`).
```lean
#eval Kraken.X64.ATT.directive (.word 3 (.int64 5))   -- ".3byte 5"
-- GNU as 2.42: "unknown pseudo-op: `.3byte'"; LLVM MC 23.1.1: "unknown directive"
-- likewise ".16byte 5" (#3014, #3015 in results.txt)
```

## Seed 2 (`test/genc/results-seed2.txt`, `causes-seed2.txt`)

The same tool was run with seed 2: 3000 instructions (2163 in the parser image) and 600 data
words (251 in the parser image); cases.json sha256 `3d792ed0…4c440ff9`. Every non-agreeing case
maps to a cause; no row is unmapped.
* Reference text: `agree` 2191 / 2181, `agree(hint)` 15 / 25, both reject 653 / 657 (GNU / LLVM).
* Parser image, reference text: agree or both reject in 2098 (GNU) and 2100 (LLVM) of 2163 cases.
  The rest are oversized immediates, displacements and fills (out of scope, F2), GNU's
  negative-imm8 rejections and LLVM's `.nops 0` rejection, as for seed 1.
* Kraken's printers on the parser image: 2037 / 2042 (AT&T) and 2094 / 2053 (Intel).
* Data words: reference text agrees in 489 / 461 of 600; parser image 226 / 207 of 251, the
  rest values too large for their width (`dataBig`). #290 is flagged in 134 / 132 (AT&T) and
  134 / 133 (Intel) data cases, #291 in 50 / 50 (AT&T), under the data-word convention above.
* One data case is `disagree` (#3097, `.long -4294967296-2--989301090-12+.-c3097_b`): #291 and
  #290 change the value into one that fits 4 bytes, while the AST's value (and so the reference
  text) does not fit and is rejected; `causes.py` files it under #291 (the value is not off by a
  multiple of 4, so the #290 check fails).
* No new encoder disagreement. Every `disagree` is aw32 with an absolute address (F4, 4 cases),
  or a rip or `rel` constant outside the parser's shape (F3).
* New classes compared with seed 1 come from new tag combinations of known causes, and from two
  cases:
  * F5 (above).
  * #2608, `rcrb $.-b-.-.+b+b, %r10b`. Its value `b - after` is about -147. `encode` refuses
    it as oversized, and GNU truncates it to `6d`. This is the `imm-oversize` tag missing a case
    where labels cancel (Known risk, as #1869 in seed 1).
* F1 shows again (#1069, `pushw $c1069_f-c1069_b` → Intel `push OFFSET (…)` → `68 00 01 00 00`).

## Mode x: SSE, VEX and `mulx` (stage E9)

`test/genc/results-x.txt` and `causes-x.txt` (seed 1), `results-x-seed2.txt` and
`causes-x-seed2.txt` (seed 2): 3000 cases each against `encodeX` (`Encoder/Vex.lean`), 42
directed and 2958 random (README, "Mode x").
* Every form the encoder covers agrees with both assemblers on its assembled cases (per-form
  table in the results); no case is `disagree` except the known F4 rows (aw32 lost by the
  printer; `causes.py` checks that `encodeX`'s bytes are the assembler's with `67` in front).
* Seed 1, `gnu_ref`: 2558 agree, 57 agree(hint), 276 both-reject; `llvm_ref`: 2509, 106, 258.
  Seed 2, `gnu_ref`: 2594, 64, 254; `llvm_ref`: 2537, 121, 239.
* Causes of the other rows (both seeds, every variant): F4, `relocAw32`, `trunc`, `aw32rip`, as
  in the scalar runs, and the new `evex` (a vector register 16-31: the assemblers emit EVEX,
  which `encodeX` does not cover). 0 unmapped.
* LLVM MC swaps the two sources of a register-register `vpaddd` to reach the two-byte VEX
  prefix; `encodeX` has that encoding under the `swap` hint (the sum is the same).
* The scalar mode was rerun after E9 (seeds 1 and 2): its `cases.json` is unchanged (sha256
  `c4c20598…388c7215` for seed 1) and its output equals `results.txt`/`results-seed2.txt` except
  for the work-directory path in linker messages. `causes.txt`/`causes-seed2.txt` were
  regenerated: the counts are unchanged, the legend gained the `evex` line.
* Fixed rows (`test/genc/x/`, `vex3_check.out`): the `vex3` hint, which no assembler picks on
  its own, on ten `{vex3}` texts (maps `0f`/`0f38`, VEX.R/X/B, SIB, `mulx`), and two negative
  `pshufd` immediates: `encodeAtX` equals GNU as and LLVM MC on all 12.

## Stage T4 (round 3): `btc` with a memory destination (`test/genc/t4/`)

Stage T4 added the encoder arm `Enc.btcAnyOp` (`0f bb /r` and `0f ba /7 ib` with a memory
destination). `BtcMem.lean` prints 3,630 fixed rows: `btc` at widths 64, 32 and 16, address sizes
64 and 32, on 51 memory operands (every base register with no displacement, a byte and a dword
displacement; an index with each scale; `rip`-relative; index only; absolute), with the offset
registers `rax`, `rcx`, `r9`, `r15` and the immediates 0, 1, 7, 31, 63, 127, 255.
`btcm_check.py` (command in its header) assembles the texts with GNU as and LLVM MC; result
`btcm_check.out`:
* 3,597 rows encode; the 33 that do not are `64(%rip)` at address size 64, where the shared
  `Enc.memMod` needs a label to resolve a `rip` displacement (the same for every operation).
* GNU as and LLVM MC each agree with `encodeAt` on 3,564 rows and differ on none. The other 33
  are the absolute rows at address size 32: the AT&T text cannot show the address size there,
  and `encodeAt`'s bytes are the assembler's with a `67` prefix in front (cause F4 above).

## Stage U2 (round 3): the 26 register forms with hand-written semantics (`test/genc/u2/`)

Stage U2 added the encoder arms `u2Forms` (`KrakenRefinement/Encoder/Vex.lean`) for the register
forms of `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2`, VEX
`vmovd`/`vmovq` and `vpsrld` by an immediate, and EVEX `vmovdqu32`, `vmovdqa32`, `vprord`,
`vpternlogd` and `vpsrld zmm`. `Rows.lean` prints 2,009 rows: the six legacy operations over 48
register pairs and seven immediates; the VEX moves with all 16 general registers; `vmovq` and
`vpsrld` over 48 pairs, with `{vex3}` rows; the EVEX operations at three widths over 96 register
triples from 0-31; 192 `vmovdqu32`/`vmovdqa32` register moves under the `swap` hint, written
`vmovdqu32.s`/`vmovdqa32.s` so that both assemblers emit the `7F` form; and 9 control rows.
`check.py` (command in its header) assembles each text with GNU as 2.42 and LLVM MC; result
`check.out`:
* GNU as and LLVM MC each agree with the encoder on 2,000 rows (the 192 `swap` rows byte-equal to
  the encoder's `7F` bytes) and differ on none.
* The 9 control rows are `enc-none,asm-accepts` by design: memory operands, xmm16 and up in
  VEX-only forms, and EVEX `vpsrld` on xmm, which the encoder refuses.
* The first run found that both assemblers write `vmovq xmm, xmm` as `66 0F D6` when only that
  form fits the two-byte VEX prefix; the encoder now does the same.

## Caveats

* Two seeds (1 and 2), 3000 instructions and 600 data words each. Shapes outside the generator
  are not tested in the scalar mode: AVX and `mulx` (see mode x), every operand form of every operation, scales and indexes
  combined with every base, and `byteArray` directives.
* `nop n` goes up to n = 40 and `.nopalign` up to 64, so GNU's padding of 88 bytes or more,
  which starts with a jump (`Encoder/Nops.lean`), is not exercised; `nops .gnu` does not model it.
* `agree(hint)` means some hint in the fixed list reproduces the assembler. The default hint is
  the shortest form. The ELF check showed that the eight leanXMSS functions need no other hint.
* The causes are assigned by the fixed rules of `causes.py`, written by reading the examples;
  the tags they use are computed from the AST, the rest from the assembler messages and, for
  F4, `aw32rip` and data #290, from the bytes and text. Other rules can still be too coarse (a
  case counts under the first rule that matches), but no case is left without a cause.
