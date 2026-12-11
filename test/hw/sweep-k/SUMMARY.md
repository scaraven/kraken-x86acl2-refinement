# Sweep K: Kraken's `Instr.interp` against the CPU, every shape

* CPU: AMD EPYC 9254 (Zen 4).
* Kraken: scaraven/kraken@f714b538 (`.lake/packages/Kraken`).
* Run: `run.sh WORKDIR 24 > run.out`.
* Per-vector results: `cmp.jsonl.gz`. Rows that agree are compact. Every other row carries the
  bytes, Kraken's two outcomes, the CPU line and the differing fields.
* Shape list: `CENSUS.md`.

## Method

1. **Emit.** `SweepEmit.lean` runs interpreted, in 24 shards. For each shape it generates
   random start states, mixed with edge values:
   * GPRs, the DF bit, zmm0-31 from 12 lane patterns (special floats included), and a seeded
     8 KiB data region;
   * memory operands inside the region, misaligned, straddling its end page, or (aw32 only) near
     and across 2^32;
   * every addressing form, including `rip`-relative at aw32 and absolute disp32;
   * strings with counts 0, 1, 2, 3, 7, 17 and 64, random upper count/pointer bits at aw32, and
     pointers that wrap at 2^32.

   It prints the bytes and Kraken's `Instr.interp` outcome twice: once with every `undefined`
   choice set to 0, once with every choice set to all ones.
   * Bytes come from `Enc.encodeAtX` where it has a form (77,687 vectors).
   * Otherwise they come from Kraken's AT&T printer, assembled by GNU as 2.42 and LLVM MC
     (`assemble.py`). Both agree for 19,003 vectors. Where they differ, or only one accepts,
     each result runs as its own vector: 2,520 GNU, 2,413 LLVM.
2. **Run.** `sweep_hw.c` is a native runner without ptrace.
   * It places the bytes so they end at a page end, with an unmapped page after them.
   * It loads the start state and runs the instruction.
   * Execution then traps on the guard page or at the control-flow target, or the instruction
     faults.
   * The SIGSEGV handler records GPRs, rip and flags, then dumps zmm0-31 and the changed memory.
3. **Check.** `check.py` compares the CPU with Kraken:
   * rip;
   * the flags CF PF AF ZF SF OF DF;
   * 16 GPRs;
   * zmm0-31, all 512 bits;
   * every changed memory byte;
   * fault versus completion.

   Bits that differ between Kraken's two outcomes are Kraken-`undefined`. They are masked, and
   such vectors are counted separately as `agree-masked`.

## Totals (101,623 vectors: 1,177 swept shapes plus 22 printer-artefact shapes)

| verdict | vectors |
|---|---|
| agree | 69,509 |
| agree-masked (equal outside Kraken-`undefined` bits) | 14,184 |
| agree-fault (both fault) | 13,183 |
| SOUND-fault (Kraken completes, CPU faults) | 26 |
| SOUND-diff (both complete, results differ) | 4,513 |
| COMPL-align (Kraken #GP on alignment, CPU completes) | 162 |
| COMPL-nonmem (Kraken `unimplemented "AVX nonmem"`, CPU completes) | 46 |
| COMPL-unimpl (other `unimplemented`) | 0 |

By census status:

* **Checked before, reswept** (1,029 shapes): 69,585 vectors.
  47,669 agree, 13,819 agree-masked, 8,037 agree-fault, 60 COMPL-align (I-130).
* **New** (148 shapes): 26,998 vectors.
  21,830 agree, 365 agree-masked, 4,678 agree-fault, **23 SOUND-fault (I-300)**,
  102 COMPL-align (I-130).
* **Printer artefact** (22 shapes): 5,040 vectors.
  4,513 SOUND-diff, 3 SOUND-fault, 46 COMPL-nonmem, 10 agree, 468 agree-fault.

Every disagreement is triaged into a class: see the `CLASS` lines in `run.out`. No row is
UNTRIAGED.

| class | vectors |
|---|---|
| **KRAKEN SOUNDNESS, I-300** (`issues/300-kraken-a32-zmm-store-4g-wrap/`) | 23 SOUND-fault |
| AMD-vs-Intel, I-130 (existing, `issues/130-kraken-sha-align-amd/`) | 162 COMPL-align |
| PRINTER | 4,513 SOUND-diff, 46 COMPL-nonmem, 3 SOUND-fault |

**I-300 (KRAKEN SOUNDNESS).**
* What: a `vmovdqu32` or `vmovups` zmm store at aw32, with EA in `[2^32-32, 2^32)`.
* Zen 4 puts the upper 32-byte half at `(EA+32) mod 2^32` and faults in page 0.
* Kraken writes `[EA, EA+64)` linearly and completes.
* The native reproducer `a32wrap.c` confirms the fault.
* Intel was not verified.

**I-130 (AMD-vs-Intel).**
* What: a misaligned memory operand to `sha256msg1`, `sha256msg2` or `sha256rnds2`.
* Zen 4 completes. Kraken raises #GP, as Intel and the SDM do.
* New in this rerun: the aw32 forms, 102 vectors.

**PRINTER.**
* Shapes: `vmovIn8`, `vmovIn16`, `vmovOut8`, `vmovOut16`, and `setcc` W16/32/64 with a memory
  operand.
* Kraken's parser never produces these shapes. It gives `setcc` only at W8, and `vmovd`/`vmovq`
  only at 32/64.
* The printer prints `vmovd` or `setcc` without the width, so the bytes are a different
  instruction.
* A script checked every one of these rows. Each differs only in bytes beyond the narrow width,
  or because the 4-byte access faults at the page end. The 10 that agree have values that happen
  to coincide.

There is no KRAKEN COMPLETENESS finding beyond I-130. No vector had an `unimplemented` outcome
on a form the CPU runs. The `bt`/`bts` W8 forms that Kraken refuses have no x86 encoding.

### Masked vectors (agree-masked, 14,184)

These come from the families with Kraken-`undefined` flags or values:
* `and`, `or`, `xor`, `test` (AF);
* `bsr`, `lzcnt`, `tzcnt`;
* `bt`, `bts`, `btc`;
* `mul`, `imul1`, `imul`;
* `shl`, `shr`, `sar`, `rol`, `ror`, `rcl`, `rcr`, `shld`, `shrd`.

A bit is masked only when Kraken's two runs (choices 0 and all ones) differ there. Nothing else
is masked.

## Self-test (harness mutation)

`check.py --mutate KIND` works on the 83,693 vectors where Kraken completes and the comparison
agrees (agree plus agree-masked). For each vector it perturbs Kraken's expectation in one field
and counts how many times the comparison reports a difference.

| mutation | caught | n/a | missed |
|---|---|---|---|
| flag (flip one compared flag) | 82,711 | 982 (every compared flag is masked) | 0 |
| reg (change one GPR) | 83,693 | 0 | 0 |
| zmm (overwrite a zmm register with a pattern) | 83,693 | 0 | 0 |
| mem (change one written byte, or add one) | 83,599 | 94 (no location to perturb) | 0 |
| rip | 83,693 | 0 | 0 |

**No-op runner.** With `SK_NOOP=1` the CPU runs `66 90` instead of the instruction. Of the
88,232 vectors where Kraken completes, 84,736 differ and 3,496 match.

In every match the instruction's real effect equals the start state. Examples:
* `nop` (600);
* shift or rotate count 0;
* `rep` with count 0;
* `jcc` not taken, `cmovcc` not taken;
* `cld` with DF already 0;
* `bt`, or `cmp`/`test` when the flags are already equal;
* a move of an equal value;
* `vpsrld` with counts of 32 or more on zero lanes;
* `addps`/`subps` on NaN or zero patterns.

So the comparison does see when the instruction is not run.

## What was not covered, and why

* **APX-only shapes** (12 shapes, 1,920 vectors): three-register `imul` (NDD), and SHA on
  xmm16-31. Both assemblers emit EVEX map 4 for these, and this CPU has no APX.
* **No-bytes shapes** (645): these have no x86 encoding.
  * A shape counts as no-bytes when none of its 4 random census representatives has bytes.
  * A shape that has bytes only for rare operand choices could therefore be misfiled.
  * None was found when checking by hand.
* **417 vectors** where neither assembler accepts the printed text and the encoder gives no
  bytes.
* **MXCSR.**
  * Every vector runs with MXCSR = 0x1f80.
  * The runner reports MXCSR, but `check.py` does not compare it, because Kraken does not model
    the status flags (upstream #307).
  * Rounding modes, DAZ/FTZ and unmasked exceptions were not swept. The `addps`/`subps`
    agreement holds only under the default MXCSR.
* **Intel.** Nothing was run on Intel. Testing I-300 needs an Intel CPU with AVX-512, and the
  project's Intel machine (i7-12650H) has none.
* **Control flow.**
  * `jmp`/`call` targets are canonical non-executable or unmapped addresses.
  * The non-canonical class I-1 (upstream #301) is already known and was not regenerated.
  * Relative targets stay in rel32 range. Forms whose printed text GNU as would read as absolute
    are marked NOBYTES.
* **nopalign** (upstream #303) was not swept.
* **Page-0 effects.** Where I-300's wrapped upper half lands cannot be observed, because page 0
  is unmappable (`vm.mmap_min_addr = 65536`). Only the fault address shows the wrap.
* **State not compared:**
  * EFLAGS bits outside CF PF AF ZF SF OF DF;
  * opmask registers k0-7 (no EVEX masking is generated);
  * x87 state;
  * segment bases.
* **Edge states:** only one start state per vector. There are 40 vectors per shape (200 for AVX
  and string shapes), so rare value combinations can be missed.

## Files

* `SweepEmit.lean`: shapes, generator, Kraken execution.
* `sweep_hw.c`: the runner.
* `assemble.py`: printer text → GNU as / LLVM MC bytes.
* `mkinput.py`: builds the runner input.
* `check.py`: comparison, triage, self-tests.
* `census.py`: writes CENSUS.md.
* `run.sh`: the whole pipeline.
* `run.out`: output of the final run.
* `cmp.jsonl.gz`: per-vector verdicts.
