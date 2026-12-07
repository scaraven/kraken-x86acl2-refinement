# Gate G-enc: printers and assemblers against `Enc.encode`

The tool, the method and the class definitions are in `test/genc/README.md`. The raw output is
`test/genc/results.txt`. That run used seed 1 and 3000 cases: 21 directed cases and 2979 random
ones. 2158 of the cases are in the parser's image, that is, `parse (ATT.instr i) = [i]`.

Tools:
* GNU as 2.42 and GNU ld.
* LLVM MC 23.1.1, via `rustc 1.99.1` `global_asm!`, in AT&T and Intel syntax.
* `Enc.encode` from `KrakenRefinement/Encoder/Core.lean`, at the address the linker gave each
  case and with the labels from the linked ELF.

## What the gate shows

1. **The reference text agrees with `encode`, and no encoder bug was found.**
   * The reference text has the same meaning in assembler syntax (README).
   * Assembled from it, the bytes equal `encode` in 2168 cases with GNU and 2163 cases with
     LLVM. That is 13 and 27 cases more than the default hint alone matches.
   * Both sides reject 665 cases (GNU) and 662 cases (LLVM).
   * Every remaining case falls into one of the causes in the table below. None is a case where
     `encode` produces bytes that the assembler, given an unambiguous text, encodes differently.
   * During development the gate found one encoder difference. LLVM puts the `rep` prefix
     before the operand-size prefix (`f3 66 ab`), and GNU puts it after (`66 f3 ab`). This
     became the `repFirst` hint. The ELF check is unchanged after the hint was added (1817/1819).

2. **#290 and #291 are flagged.** The four printer variants report these cases as `printer` or
   `printer(rejected)`.

   | variant | printer cases | with `after(#290)` | with `nested(#291)` | `nop n` (§5.5) |
   |---|---|---|---|---|
   | GNU, AT&T | 267 | 120 | 149 | 74 |
   | LLVM, AT&T | 256 | 121 | 148 | 61 |
   | GNU, Intel | 182 | 119 | 137 | 0 |
   | LLVM, Intel | 264 | 121 | 152 | 0 |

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

3. **Parser image, reference text.** Parse → print → assemble agrees with `encode`, or both
   reject, in 2069 of 2158 cases (GNU) and 2057 of 2158 (LLVM). Every one of the other 89 or
   101 cases has an out-of-scope or assembler cause from the table:
   * 60 oversized immediates;
   * 17 cases of `.align` with a fill above 255;
   * 5 (GNU) or 11 (LLVM) cases of oversized absolute or aw32 displacements;
   * 2 cases that are both aw32 and oversized immediates;
   * GNU only: 5 cases where GNU rejects a negative 8-bit count;
   * LLVM only: 11 cases where LLVM rejects `.nops 0`.

   With Kraken's own AT&T printer the counts are 2004 (GNU) and 2003 (LLVM). The difference is
   the `nop n` cases.

## Causes of every disagreement in `results.txt`

| cause | classes / tags | count (GNU / LLVM, reference) | notes |
|---|---|---|---|
| **printer bug** (meaning changes) | `printer*` with `after(#290)`, `nested(#291)`, `nop-n` | see table above | #290, #291, §5.5 (known) |
| **printer bug, new**: rip displacement outside the parser's shape | `disagree`/`asm-rejects` with `rip-noncanonical` (no reference text exists) | 6 / 6 | the AST rip disp `4096 - after` (target 4096) prints as `4096(%rip)`, which an assembler reads as disp 4096 (target `after + 4096`). The AST disp `L` (target `after + L`) prints as `L(%rip)`, which means disp `L - after` (target `L`). Directed #10 and #11 |
| **printer bug, new**: `rel` target that is not a label | `printer` with `rel-noncanonical` | in the printer counts | `.rel (int 5)` (target `after + 5`) prints as `jmp 5`, an absolute target. Reference `jmp 5+c12_e` agrees with `encode` (#12) |
| **printer bug, new**: aw32 lost | `disagree [aw32]` with no register; `enc-none [aw32]` with rip | 3 + 15 | an address-size-32 operand with no register (`shrd $1, %ebx, 2147483647`, `jmp *farL`) or with `rip` prints without `addr32`. The assemblers emit no `67`; `encode` emits `67` (and refuses aw32 rip, see out of scope) |
| **printer bug, new**: GOT slot outside `@GOTPCREL` | `asm-rejects [slot-noncanonical]` | 1 / 1 | `movq $slot(ext), %rax` cannot be assembled (#13) |
| **printer bug, new (Intel)**: `push` width 16 | `printer []` (GNU and LLVM, Intel) | 1 | `pushw $2` (W16 push of an immediate) prints in Intel as `push 2`. Both assemblers emit the 64-bit `6a 02`; `encode` gives `66 6a 02`. The case is in the parser image. Reproducer below |
| **printer incompatibility (Intel, LLVM)** | `printer(rejected)` on `llvm_intel` | 261, 33 of them in the parser image | LLVM MC's Intel parser rejects Kraken's label differences, `OFFSET (a - b)` and `[r + (b - a)]`, with "unexpected token!" (27) and "cannot use more than one symbol in memory operand" (6). GNU accepts them. The meaning is unchanged, and no spelling of a label difference was found that LLVM's Intel parser accepts |
| **assembler difference** | `asm-rejects []` | 5 / 0 in the parser image | GNU rejects negative 8-bit counts and offsets (`shld $-5`, `rcl $-1`, `bt $-5`). LLVM accepts them and agrees with `encode` |
| **assembler difference** | `asm-rejects [nop-n]` | 0 / 13 | LLVM rejects `.nops 0`. GNU emits nothing and agrees. A size-0 directive cannot be in a layout anyway (`instrSize_pos`, as in I-2) |
| **assembler/linker limitation** | `asm-rejects []`, #543 | 1 / 1 | `imull $-2147483648+c543_b, %ebp`: the value fits sign-extended imm32, and `encode` encodes it. Both assemblers emit `R_X86_64_32` (unsigned), and ld fails with "relocation truncated" |
| **out of scope: silent truncation** | `enc-none,asm-accepts` with `imm-oversize`, `disp-oversize`, `pad>255` | 63 + 1 + 19 (GNU), 63 + 7 + 19 (LLVM) | `encode` refuses a value that does not fit its field. The assemblers keep the low bits. LLVM gives no diagnostic for immediates, absolute addresses or fills. GNU warns "shortened" for immediates and base+disp, rejects absolute addresses above 32 bits, and gives no diagnostic for fills. See finding F2 |
| **out of scope: invalid width** | `setcc-width`, `movx-width`, `push-width` | 20 + 2 + 10 | ASTs the ISA lacks: `setcc` of width ≠ 8, `movsx` 32→32 (Kraken's comment requires `w' < w ∧ w' < 32`), `push` of 8 or 32 bits. `encode` gives `none`. The AT&T printer prints a form that GNU or LLVM accepts in some cases. The Intel printer drops the width of `push`, which then assembles as a 64-bit push |
| **out of scope: aw32 rip** | `enc-none,asm-accepts [aw32]` | 15 | `addr32` rip-relative (eip-relative) is valid x86. `encode` does not cover it. The printer drops the aw32 anyway (see above) |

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
by seed 2 (case #312, `llvm_intel`, class `enc-none,asm-accepts []`).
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
#312 because its label value does not fit. The fix is `| .imm8 v => (Operand.imm (w := .W8) v).toStr`
(or `OFFSET` for every non-integer count). The reproducers are `test/genc/repro-f5.lean` (printer) and
`test/genc/repro-f5-intel.s` (assemble with `rustc_as.sh repro-f5-intel.s o intel`, or with GNU as after
adding `.intel_syntax noprefix`).

## Seed 2 (`test/genc/results-seed2.txt`)

The same tool was run with seed 2 and 3000 cases (cases.json sha256 `0ce67c93…6170466`); 2163
of the cases are in the parser image.
* Reference text: `agree` 2187 / 2177, `agree(hint)` 15 / 25, both reject 656 / 660 (GNU / LLVM).
* Parser image, reference text: agree or both reject in 2094 (GNU) and 2096 (LLVM) of 2163 cases.
  The rest are oversized immediates, displacements and fills (out of scope, F2), GNU's
  negative-imm8 rejections and LLVM's `.nops 0` rejection, as for seed 1.
* Kraken's printers on the parser image: 2033 / 2038 (AT&T) and 2090 / 2051 (Intel).
* No new encoder disagreement. Every `disagree` is aw32 with an absolute address (F4, 4 cases),
  or a rip or `rel` constant outside the parser's shape (F3).
* New classes compared with seed 1 come from new tag combinations of known causes, and from two
  cases:
  * F5 (above).
  * #2608, `rcrb $.-b-.-.+b+b, %r10b`. Its value `b - after` is about -147. `encode` refuses
    it as oversized, and GNU truncates it to `6d`. This is the `imm-oversize` tag missing a case
    where labels cancel (Known risk, as #1869 in seed 1).
* F1 shows again (#1069, `pushw $c1069_f-c1069_b` → Intel `push OFFSET (…)` → `68 00 01 00 00`).

## Caveats

* Two seeds (1 and 2), 3000 cases each. Shapes outside the generator are not tested: AVX, `mulx`, every
  operand form of every operation, and scales and indexes combined with every base.
* `agree(hint)` means some hint in the fixed list reproduces the assembler. The default hint is
  the shortest form. The ELF check showed that the eight leanXMSS functions need no other hint.
* The cause column was assigned by hand from the tags and the listed examples. The tags are
  computed from the AST. The table is not an automatic proof that each case has that cause.
