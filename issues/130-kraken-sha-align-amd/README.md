# Issue 130 (I-130): Kraken faults on a misaligned SHA memory operand; this AMD CPU does not

Status: CONFIRMED on hardware (AMD EPYC 9254, Zen 4), Kraken executed. Not filed anywhere.
Found in round 3 stage U2 (hand-written SDM semantics), comparison (c).

## The disagreement

Kraken's `sha256rnds2`, `sha256msg1` and `sha256msg2` read a memory source with
`checkAlign := true` (`.lake/packages/Kraken/Kraken/X64/Semantics.lean`, the `.sha256*` arms of
`AvxOperation.interp`): a source address that is not 16-byte aligned ends Kraken's step in
`gp_unaligned` (#GP). On this CPU the three instructions complete at every misaligned offset
tested (1, 4, 8, 12, 15, 24, 63 from a 64-byte boundary), while `pshufb`, `palignr`, `pblendw`
(the other legacy SSE forms of the stage) and `vmovdqa32` fault there as Kraken says.

The Intel SDM (December 2023 text, SHA256RNDS2/SHA256MSG1/SHA256MSG2 pages, "Other Exceptions:
See Table 2-21, 'Type 4 Class Exception Conditions'") assigns these instructions the legacy-SSE
alignment #GP for a misaligned 16-byte memory operand, which is what Kraken implements; the
Zen 4 hardware does not raise it. So Kraken follows the Intel documentation and differs from this
AMD processor. No Intel CPU was tested.

## Evidence

`test/hw/u2/align/run_align.out` (`test/hw/u2/align/run_align.sh`): 14 memory forms x 11 offsets.
`align_hw.c` runs each form on the CPU at `buf + offset` (a SIGSEGV is a #GP); `AlignKraken.lean`
runs Kraken's `Instr.interp` on the same form and address. They agree on 133 of 154 cases; the 21
cases that differ are exactly the misaligned SHA cases (Kraken `fault`, CPU `ok`).

## Effect

Kraken is stricter than this CPU here: a Kraken proof never reaches the faulting branch, so no
proved Kraken property is contradicted by the CPU. The disagreement concerns memory operands
only, which the stage-U2 manual semantics does not intercept and no proved set contains. A
program that relies on a misaligned SHA load would run on Zen 4 but has no Kraken semantics.

## Handling

None needed for the proofs. If Kraken should describe AMD processors too, the SHA arms would
drop `checkAlign` (accepting both behaviours would need the step to be nondeterministic).

## Stage P3 note (round 4)

Stage P3 proved the SHA256 memory forms over `xstepM` (`instrSimM_sha256rnds2M`,
`instrSimM_sha256msg1M`, `instrSimM_sha256msg2M`). The manual semantics follows the SDM and
Kraken: #GP on a misaligned `m128`. The theorem's content is therefore the aligned operands
Kraken admits; on a misaligned one Kraken's step is `False`. `test/hw/r4-P3/run_p3.out` shows the
disagreement again on 300 misaligned SHA cases (CPU `ok`, Kraken and manual `fault`). Status
unchanged.

## Intel run (2026-12-11)

`test/hw/intel-probe/intel-i7-12650h.out`: on a 12th Gen Intel Core i7-12650H, `sha256msg1`, `sha256msg2` and `sha256rnds2` raise #GP (SIGSEGV) at every misaligned offset tested (1, 4, 8, 12, 15) and complete when aligned. Kraken's `checkAlign := true` matches this Intel CPU and the SDM.

Status: **AMD-only difference**. Kraken models Intel. It does not describe Zen 4, where the misaligned forms complete. Nothing to file against Kraken unless Kraken wants to cover AMD; that would take a nondeterministic alignment check.
