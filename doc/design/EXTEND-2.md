# Extension round 2: stages as landed

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 2** (2026-12-09). Its design decisions are stated in
[DESIGN.md](../DESIGN.md) §10 and §8; its results, with those of the other rounds, in
[RESULTS.md](../RESULTS.md).

Round 1 (groups A, B, C) is recorded in [EXTEND-ABC.md](EXTEND-ABC.md). Its §1.7 defines the
form space, says how cells are counted and lists the residue this round draws on; its §5.3
records each round-1 stage as landed. This file holds the same record for round 2: one section
per stage (S1, S2, S3, S4, S4b, S5, S6, S7, in merge order), each written by its stage, and a
final section, "Round 2 summary", with the totals and the not-done items of every stage. Round 2
runs on top of the port to upstream Kraken ([../PORT-KRAKEN-MAIN.md](../PORT-KRAKEN-MAIN.md)).
`KR/` is `KrakenRefinement/`.

Cells are counted as in EXTEND-ABC §1.7: operation × width × operand kind, at address size 64;
for `test`, `r,[m]` and `[m],r` encode the same (`85 /r`, `84 /r`) and count once. A (cell,
mode) variant is a memory cell at one further addressing mode (base+index, rip-relative,
base-less) or at address size 32.

Upstream Kraken (`scaraven/kraken@f714b538`) has operations the fork `kevaundray/kraken@6930e39c`
did not: `tzcnt`, `lzcnt`, `popcnt`, `bsr`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`,
`vmovaps` and `vmovdqa`. Until round 2 none of them was in an instruction set
(`KR/Ext/UpstreamOps.lean`). Round 2 adds forms of them in stages. Each stage appends batches to
`S_A`/`S_B` (`KR/Ext/Set.lean`) or `S_C` (`KR/Ext/SetX.lean`) under the protocol of
`KR/Ext/Set.lean`, and narrows the guard in `UpstreamOps.lean` to the forms that stay out.

## Stage S1 as landed

**Proved: 32 cells** — 24 in batch `S_bitCount` in `S_A` (the bit counts, below) and 8 in batch
`S_bmi2` in `S_C` (`shlx`, `sarx`, `shrx`, `rorx`, see "BMI2" below).

**Batch `S_bitCount` in `S_A` (24 cells)** (`Sim/Forms/BitCount.lean`):
`tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits, with a source register of the
destination's width (4 operations × 3 widths × `r,r`: 12 cells; every destination and source
register, the REX registers included, and every address-size tag) or a memory source
`[b + e]` / `[b + x*s + e]` at address size 64 (4 × 3 × `r,[m]`: 12 cells; every destination,
base, index other than `rsp`, scale, displacement and hint, through `krAddrIx`). Encodings:
`[66] [F3] [REX] 0F BC|BD|B8 /r` and `[66] [REX] 0F BD /r`, mod = 11 or a memory ModRM with or
without SIB.

The predicates are `TzcntRR64`, `TzcntRR32`, `LzcntRR64`, `LzcntRR32`, `PopcntRR64`,
`PopcntRR32`, `BsrRR64` and `BsrRR32` (`Sim/Forms/BitCount/Forms.lean`), and `TzcntRR16`,
`LzcntRR16`, `PopcntRR16` and `BsrRR16` (`Sim/Forms/BitCount/Forms16.lean`), and `TzcntRM64` …
`BsrRM16` (`Sim/Forms/BitCount/MemForms.lean`). The count is the number of these predicates, each one operation, one
width and one operand kind (`grep -c '^def .*R[RM]\(64\|32\|16\) ' Sim/Forms/BitCount/*.lean`:
8 + 4 + 12).

What the proofs show, per operation (Kraken `Semantics.lean`, model `Out/Bit.lean`):
- `tzcnt`, `lzcnt`: the result is `BitVec.ctz`/`BitVec.clz` in Kraken and the model's fuelled
  recursions `tzcnt`/`lzcnt`; `Model/Forms/BitCount/Spec.lean` relates both to `tzFrom`/`lzFrom`
  on natural numbers. CF = source zero, ZF = result zero in both. PF, AF, SF and OF are
  undefined in Kraken (∀ status); the model draws them with `undef_flg`, and the proof takes
  Kraken's outcome at the model's bits.
- `popcnt`: the result is `BitVec.cpop` in Kraken and `logcount_int` in the model, both equal to
  `bitCount`. ZF = source zero; CF, PF, AF, SF, OF are cleared in both.
- `bsr`: with a nonzero source the result is the index of the highest set bit in both
  (`toNat_bsr`, `bsr_eq`: `Nat.log2`). With a zero source both Kraken and the model leave the
  destination unchanged, and so did this machine's CPU on the vectors below (Intel documents
  the destination as undefined then, AMD as unchanged). ZF = source zero; the other five flags are
  undefined in Kraken and drawn by the model.
- At 32 bits the result is zero-extended to 64 bits in both. At 16 bits it replaces the low
  word of the destination and bits 16..63 stay, in both (Kraken's `Reg64s.set` of a `.W16`
  register, `nmerge_low16`; the model's `write_rgfi_size` at size 2, `mergeLow16`). The 16-bit
  `tzcnt`/`lzcnt`/`popcnt` carry `66 F3`: the model records `66` in `opr` and `F3` in `rep`, and
  `rep` decides the mandatory prefix (`F3`); `66 0F BD` has mandatory prefix none (`bsr`).
- Memory source: the model reads with `rme_size` (its `inst_ac?` = true only asks for an
  alignment check, which `UserMode64` turns off: `alignment_checking_enabled_p_run`), Kraken with
  `MachineData.load` at `krAddrIx`; `operand_mem_bytes` and `rbAccN_ofBytes` identify the two
  values. The model's exec lemmas (`*_m64/m32/m16_exec_run`, `Model/Forms/BitCount/Exec.lean`)
  take the operand read as a hypothesis; the decode is `decode_mem` (`MemDecode.lean`), the
  prefix scans of none, `F3`, `66`, `66 F3`, each with or without REX.
- The model has no CPUID gating for `tzcnt` and `lzcnt` (its dispatch calls the handlers under
  `F3 0F BC/BD` unconditionally); `popcnt` is gated by `feature_flags_fn [":POPCNT"]`, which is
  the constant 1.

**CPU-feature assumption (new in S1).** The model treats every CPUID feature as present
(`feature_flag_fn = 1`, DESIGN §4.4), so the proofs say nothing about a CPU that lacks one.
26 of the 32 forms of S1 (the 18 `tzcnt`/`lzcnt`/`popcnt` cells and the 8 BMI2 cells) mean what
is proved only on a CPU with **BMI1** (`tzcnt`), **LZCNT** (ABM, `lzcnt`), **POPCNT** and
**BMI2** (`shlx`, `sarx`, `shrx`, `rorx`). On a CPU without them:
- `tzcnt` and `lzcnt` fail **silently**: `F3 0F BC` and `F3 0F BD` run as `bsf` and `bsr` (the
  `F3` prefix is ignored). For example `lzcnt rax, rcx` with rcx = 1 (`F3 48 0F BD C1`) gives
  rax = 63 in Kraken and the model, and rax = 0 as `bsr`, with no fault; a zero source and the
  flags differ as well.
- `popcnt` and the four VEX forms raise #UD instead of computing a value.
This reverses, for `S_ext`/`S_extX`, DESIGN §3.8's policy of keeping feature-dependent forms out
of the proved set; that policy still holds for `S_xmss` and `targetForms`. A program whose
`ProgIn` uses these forms is covered by `headline_ext`/`headline_extX` only together with the
assumption that the target CPU has the four features (this machine, an AMD EPYC 9254, Zen 4, has
all four; the hardware vectors cannot show the other case). DESIGN §2.6, §3.8 and §4.4 record it.

The other 6 cells, `bsr` (`0F BD` without `F3`, 3 widths × 2 operand kinds), need no CPUID
feature but carry a different hardware assumption: with a zero source the proof gives
"destination unchanged" (Kraken and the model agree), which AMD documents and this machine's CPU
(AMD EPYC 9254) showed, while Intel documents the destination as undefined. The `bsr` cells were
checked on this AMD CPU only; on an Intel CPU a program that runs `bsr` on a zero source is
covered only if the CPU also leaves the destination unchanged (DESIGN §3.8, §4.4).

**Encoder.** `Enc.enc` (`Encoder/Core.lean`) now encodes `tzcnt`, `lzcnt`, `popcnt` and `bsr` at
16, 32 and 64 bits, with register and memory sources (`bitCountOp`), and `xchg` (`xchgOp`: `86`/`87
/r` and the accumulator form `90+r`, with hints `noAcc` and `swap`). `Enc.encX`
(`Encoder/Vex.lean`) encodes `rorx`, `shlx`, `shrx`, `sarx` (VEX, register and memory sources)
and `vmovaps`, `vmovdqa` (through `vexMove`, as `vmovups`/`vmovdqu`). The G-enc rows
`test/genc/s1/` (919 rows: every new encoder arm, registers 0-15, the high-byte registers,
nine memory forms, `{vex3}`) compare the bytes with GNU as and LLVM MC: GNU 855 agree, 32 agree
under another hint, 32 rejected by both; LLVM 732, 155, 32; no row differs
(`test/genc/s1/check.out`). Only the 32 forms of this section are in a set; the others are
encoded so that later stages can prove them.

**BMI2: batch `S_bmi2` in `S_C` (8 cells)** (`Sim/Forms/VexBmi2.lean`):
`shlx`, `sarx`, `shrx` (`ShlxRR64` … `ShrxRR32`, `Sim/Forms/Vex/Shx.lean`) and `rorx`
(`RorxRR64`, `RorxRR32`, `Sim/Forms/Vex/Rorx.lean`) at 64 and 32 bits, all operands registers
(4 operations × 2 widths × `r,r`; every register triple or pair, `d` equal to a source included,
every address-size tag and hint, and for `rorx` every immediate expression the encoder admits).
Encodings: `C4 [RXB.02] [W.vvvv.0.pp] F7 /r` with pp = 1 (`shlx`), 2 (`sarx`), 3 (`shrx`) and the
count register in VEX.vvvv; `C4 [RXB.03] [W.1111.0.11] F0 /r ib` (`rorx`). The batch is a VEX
batch, so it goes in `S_C` (`ext_not_vex` needs `S_ext` free of VEX forms), reached only through
`Enc.encX`/`headline_extX`.
- Kraken shifts or rotates the source by the count register or the immediate's low byte masked
  to 6 (64 bits) or 5 (32 bits) bits, writes the destination (zero-extending at 32 bits) and no
  flag. The model (`x86_sarx_shlx_shrx`, `x86_rorx`) does the same: `shx64_run`/`shx32_run`
  (`Model/Forms/Vex/Shx.lean`, generic in pp, result `shxRes`) and `rorx64_run`/`rorx32_run`
  (`Model/Forms/Vex/Rorx.lean`). The value lemmas reuse the shift-family ones (`shl_res`,
  `shr_res`, `sar_res64/32`, `rotate_right_bits_eqN`); at 32 bits the model rotates the
  zero-extended 64-bit source with width 32 and keeps the low 32 bits (`rorx_spec_4`).
- The model's dispatch checks only VEX.L = 0, pp, W and (for `rorx`) vvvv = 1111b, then the
  TYPE-13 exception check and `feature_flags_fn [":BMI2"]`, which is the constant 1.
- Decode: map `0F38` through E12's `decode_vex`; map `0F3A` (`rorx`) through the new
  `vex3_decode_run3`/`decode_vex3a`. The immediate byte is the encoder's `imm8` (Kraken reads
  the low byte of the same value, as for `pshufd`).
- Hardware: `test/hw/s1/run_bmi2.out` (1,040 register cases of the four operations at both
  widths, counts and immediates above the mask: CPU = Kraken = restated, model = Kraken).
- Witness: `Ext/Bmi2Witness.lean`: `bmi2Prog` (the 8 forms, REX registers in every field,
  counts 65/3/33 and immediates 4/35 above the masks; bytes from GNU as), `extXBB` classifier,
  `bmi2_eight_steps` (a Kraken run through all eight instructions to the values the CPU
  computes) and `headline_extX_bmi2_witness` (through `headline_extX`).
- Count: `grep -c '^def \(Shlx\|Sarx\|Shrx\|Rorx\)RR' Sim/Forms/Vex/Shx.lean
  Sim/Forms/Vex/Rorx.lean` = 6 + 2, the 8 disjuncts of `S_bmi2`.

**Hardware vectors, run before the proofs** (`test/hw/s1/`):
- `run.sh`: 359 one-instruction vectors through `RunCases.lean`, the ptrace runner and `hw.py`.
  They cover `tzcnt`, `lzcnt`, `popcnt`, `bsr` at 16, 32 and 64 bits, register and memory sources
  (heap with an index, the stack), and sources 0, 1, the top bit, all ones and mixed values. The
  destination is prefilled with garbage. They also cover `xchg` at 8 to 64 bits, including `ah`..`bh`,
  the `90+r` forms, `hint=swap`/`hint=noacc` and a memory operand. Result: 359 agree (CPU, Kraken
  and the model under its choice sources; flags the model leaves undefined are masked).
  This includes every zero-source `bsr` and the forms not proved here.
- `run_bmi2.sh`: 1,040 `rorx`/`shlx`/`shrx`/`sarx` register cases at 32 and 64 bits on the CPU.
  `vex_gpr_hw.c` runs them, and `check_bmi2.py` compares them with Kraken and with the semantics
  restated in Python: 1,040 agree. `ModelMulx.lean` compares the model with Kraken on the same
  cases: 1,040 agree. Both self-tests fail as expected (288 and 1,025 differ).
No form was found false, so S1 records no new issue.

**Witness.** `Ext/BitCountWitness.lean` lays out `bitCountProg` (26 instructions, every form,
REX and non-REX, every SIB scale; the 141 bytes equal GNU as output), discharges
`ProgIn S_ext`, `Encodable` and `R`, and applies `headline_ext` to a Kraken step of
`tzcnt rax, rcx` from rcx = 8 (rax := 3) (`headline_ext_tzcnt_witness`).
`Ext/BitCountRunWitness.lean` runs Kraken through all 24 forms: `bitCountRunProg` has one
instruction per form (131 bytes, equal to GNU as output), and `bitCountRun_steps` is an
`Eventually step1C` run through all 24 from `startBitCount` (rcx = 0x00F0000000001000, rdx = 0,
rsi = 0x600000, rdi = 1, 16 data bytes mapped at 0x600000, a nonzero value in every
destination). It passes the three register `bsr` with a zero source (destination unchanged),
the 16-bit writes over nonzero destinations (upper 48 bits kept), and the 12 memory forms with
loads from the mapped data (scales 1 to 8, displacements 0 to 14, the memory `bsr` with nonzero
values), ending in `bitCountRunPost` (rax = 14, rbx = 1, r8 = 3, r9 = 62, r10 = 0, r11 = 7,
r12 = 16, r13 = 30, r14 = 0xEEEEEEEEEEEE0008, r15 = 0xFFFFFFFFFFFF0001,
rbp = 0x555555555555000A; `bcRegs11_vals` gives the values after the register phase).
The CPU gives the same values for the same 24 instructions from the same start
(`test/hw/s1/witness_run.c`, `witness_run.out`). `headline_ext_bitCountRun_witness` applies
`headline_ext` to it. `test/headline/Axioms.lean`
instantiates both witnesses with a concrete choice source. The run does not take 6 of the 12
`bsr` branches: the nonzero-source branch of the three register `bsr` and the zero-source branch
of the three memory `bsr` (the per-form effect lemmas are equalities covering both branches, so
those branches are proved, only not run here).

**Guard.** `KR/Ext/UpstreamOps.lean`: `upstreamOpB` no longer flags the 32 proved forms, and
`not_extX_upstream_ops` keeps every conjunct except the four bit-count ones and the four BMI2
ones. The bit-count ones are replaced by two narrower true ones each: no 8-bit form, and no
memory-source form at address size 32 or whose memory operand has no base register
(rip-relative, index only), is in `S_extX`. The BMI2 ones are replaced by two each: no form with
a memory source, and no 8- or 16-bit form, is in `S_extX`. `btc`, `xchg`, `vmovaps` and
`vmovdqa` stay excluded in full.

**Not done in S1** (cells; blocker; estimate):
- the bit counts with a memory source at address size 32 or rip-relative (not counted above; not
  asked for by the stage; `Ext/Addr32*.lean` and `RipRel` would carry them).
- `xchg` r,r at 8 to 64 bits (4 cells) and `[m],r` (4 cells). Opcodes `86`/`87`/`90+r` need
  their dispatch and the two-register write. The hardware vectors agree, the memory form too.
  The memory form needs the read-modify-write library, and whether the model's `x86_xchg`
  matches Kraken without a LOCK assumption was not examined. About one day for r,r.
- `rorx`, `shlx`, `shrx`, `sarx` with a memory source (8 cells). The handlers read the source
  through `x86_operand_from_modr_m_and_sib_bytes`, so the pattern of the bit-count memory forms (exec lemmas over an
  abstract operand read `hrd`, discharged by `operand_mem_bytes`) applies; E15's VEX memory
  decode (`Sim/Forms/Vex/DecodeMem.lean`) covers maps `0F` and `0F38`, `rorx` (`0F3A`) needs its
  analogue. No memory hardware vectors yet. About one day.
- `vmovaps`, `vmovdqa` (xmm and ymm register-register, loads, xmm stores: 10 cells). They use
  `instrSim_vmovRow` (E12, E15) with the aligned handlers (`checkAlign` = true in Kraken). Not
  started: no hardware vectors yet. The ymm stores (2 cells) stay out for I-7. (Round 3 stage T2
  proved the 10 cells; round 4 stage P4 the ymm stores, EXTEND-4.)
- `btc` belongs to stage S3.

Round 3: the bit counts at address size 32 were done by stage T5, `xchg` by stage T1, the BMI2
memory sources and `vmovaps`/`vmovdqa` by stage T2 ([EXTEND-3.md](EXTEND-3.md)).

**Note for later stages: cost of the guard file.** `KR/Ext/UpstreamOps.lean` costs about 56 to
86 CPU-s and 2.3 GB after S1 (`/usr/bin/time lake env lean`, the higher figure on a loaded host),
most of it `extX_not_upstreamOp`, whose proof case-splits over every disjunct of `S_extX` and so
grows with each appended batch. A stage that appends batches and narrows the guard should
measure it; if it passes ~60 CPU-s by much, split the proof per group (`S_ext`, `S_sse`, `S_C`)
so that a new batch re-checks only its own group.

## Stage S2 as landed (`S_memIx`: base+index addressing, residue (a))

EXTEND-ABC §1.7 "Addressing modes" lists, as mode residue (a), seven variants of cells that were
proved only at base+disp: `mov r32, [m]`, `mov [m], r32`, `mov [m], imm` at W64/W32/W16/W8 and
`xor [m], r64`, each with a base and an index register (`mov (%rdi,%rcx,4), %eax`). Stage S2
proves all seven. The existing base+disp predicates (`MovLoad32`, `MovStore32`, `MovMI64`,
`MovMI32`, `MovMI16`, `MovMI8`, `XorMR64`) and `S_xmss`/`S_xmss3a20` are unchanged; the new
forms are new predicates with `ix : Option AddrIndex` in a new batch.

- *Predicates.* `KR/Sim/Forms/MemIx.lean` defines `S_memIx` (a `def`), the disjunction of
  `MovLoad32Ix`, `MovStore32Ix`, `MovMI64Ix`, `MovMI32Ix`, `MovMI16Ix`, `MovMI8Ix`, `XorMR64Ix`
  (the seven forms, `[b + ix + e]` at address size 64, base any register, index none or any
  register and scale; an `rsp` index has no encoding, so `Encodable` excludes it) and
  `MovLoad64Ix`, `MovStore64Ix`. The last two add no instruction to `S_ext`: they are
  `MovLoad ∨ MovLoadIdx` and `MovStore ∨ MovStoreIdx` (both in `S_xmss`) as one predicate each,
  proved from those by `instrSim_mono` (`MemIx/Mov64.lean`). `XorRM64`, `Lea64`, `AdcRM64` and
  `SbbRM64` already have a predicate covering both modes (a disjunction), so nothing was added
  for them. `instrSim_memIx : InstrSimFor Enc.enc S_memIx`. `S_memIx` is appended to `S_A`
  (`KR/Ext/Set.lean`) and `instrSim_memIx` to `instrSim_A` (`KR/HeadlineExt.lean`), one line
  each, plus the import lines.
- *Proofs.* The seven proofs are the address-size-32 proofs of stage E5 without the `67` prefix
  (`MovLoad32A`, `MovStore32A`, `XorMR64A`, `KR/Sim/Forms/Addr32/`) and the base+disp proofs of
  `MovMI64/16/8` (`NarrowMem/MovMI.lean`) and `MovMI32` (`Programs3a20/MovMI32/Sim.lean`), with
  the operand lemmas for either operand (`enc_ashape_ix`, `operand_ix`, stage B4) at Kraken's
  address `krAddrIx`. The `mov [m], imm` proofs reuse the existing model runs
  (`movmi64/16/8_exec_run`, `movmi32_exec_run`), which already take any prefix vector and any
  effective-address run. For `mov r32`/`mov [m], r32` and `xor [m], r64` the older address-64
  model runs fix the prefix vector to `pfOf op _`, so `KR/Model/Forms/MemIx/Run.lean` restates
  E5's `mov67_load32_exec_run`, `mov67_store32_exec_run` and `alu67_eg_mem_run` at
  `adr = 0` and `p4 = false` (`mov_load32_pf_exec_run`, `mov_store32_pf_exec_run`,
  `alu_eg_mem_pf_run`; same proof scripts). Kraken's `xor` outcome is the one with the model's
  AF draw, as for `XorMR64`. The encoder is unchanged (`memMod` already emits the SIB byte).
- *Classifier.* `memIxB` (`MemIx/Classify.lean`, imports only Kraken) and `memIxB_sound`
  (`MemIx/Sound.lean`). `KR/Ext/MemIx.lean` proves `memIx_le_ext` (by `ext_embed`) and
  `progIn_ext_of_memIx`, and `memIxB_cases` checks by kernel evaluation that the classifier
  accepts 17 instances (each of the seven forms with and without an index, plus the 64-bit `mov`
  load and store; `rbp`/`rsp`/`r12`/`r13` bases, REX.X and REX.B registers, scales 1, 2, 4 and 8) and rejects twelve neighbours outside the batch (rip-relative and
  base-less operands, address size 32, `mov [m], r8/r16` and `mov r16, [m]`, `xor` at W32 in both
  directions, `xor [m], imm`, an `add`).
- *Witness.* `KR/Ext/MemIxWitness.lean` (EXTEND-ABC §2.3 (4)) lays out `memIxProg`, one
  instruction of each of the seven forms, each with a nonzero scaled index (scales 1, 2, 4, 8)
  and base `r12` or `r13` (index `r8` for REX.X), at 0x401000 (`memIxImage.check` by
  `decide +kernel`; the 47 bytes equal GNU `as` 2.42 output). `memIx_seven_steps` is a Kraken
  run through all seven instructions from `startMemIx` (r12 = r13 = 0x600000, rcx = r8 = 1,
  rdx = 2, the 80 data bytes `01 .. 50` at 0x600000), no step `False`: the load reads 0x600008,
  the stores write 0x600010, 0x600020, 0x600030, 0x600038, 0x600040, and the `xor` rewrites
  0x600048 for every AF; `memIxMem6_bytes` states the bytes left there.
  `headline_ext_memIx_witness` applies `headline_ext` to the run; `test/headline/Axioms.lean`
  instantiates it with the trivial choice source.
- *Hardware.* `test/hw/s2/` (`run.sh WORKDIR > run.out`, `cmp.jsonl.gz`): 35 one-instruction
  vectors through `RunCases.lean`, `runner.c` and `hw.py`: 28 with an index register (load32 7,
  store32 4, movmi64 3, movmi32 3, movmi16 2, movmi8 4, xor 5; scales 1/2/4/8, bases r12, r13,
  rbp, rsp and legacy registers, index registers rax, rbx, rcx, rdx, rsi, rdi, rbp, r8, r9, r10,
  r12, r13, r14 and r15, negative indexes and displacements, disp32) and
  7 at base+disp. All 35 agree among the model, Kraken and this machine's CPU (AMD EPYC 9254),
  with AF masked for `xor` as model-undefined. `as_check.sh WORKDIR > as_check.out` compares the
  encoder bytes of the 35 cases with GNU `as`: 35 of 35 equal. No G-enc row was added because the
  encoder did not change.
- *Count.* 7 new (cell, mode) variants, the whole of residue (a); the mode residue of EXTEND-ABC
  §1.7 goes from 94 to 87 variants. Listed with `python3 -I test/hw/s2/modes.py > test/hw/s2/modes.out` (from the
  repository root; it prints every `def … (i : Instr) : Prop` that writes a memory operand inline, body on the
  `:=` line or below it, with its `⟨base, idx⟩` pattern; the SSE/VEX memory predicates
  `SseMovLoad`/`SseMovStore`, `SsePadddM`/`SsePshufdM` and `VexMovLoad`/`VexMovStore` take the
  operand through the helpers `memB`/`memV` and are not printed, and all of them take `ix`): after the stage no address-64 predicate admits only base+disp without a
  base+index counterpart. `MovLoad64Ix`/`MovStore64Ix` add 0. No form was found false; no issue
  id was used.
- *Set.* `S_ext` after the stage is `S_ext` before it ∨ `S_memIx` (checked in a scratch file
  against a copy of the old `S_A`); nothing else in the shared files changed.
- *Measured.* 1,268 lines in 9 new Lean files; every file under 7 CPU-s user
  (`/usr/bin/time … lake env lean FILE`; the largest are `MemIx/Mov32Xor.lean`, 6.8 s, and
  `Ext/MemIxWitness.lean`, 5.9 s), peak RSS under 2 GB.

## Stage S3 as landed (lean-sail v6 -> main, I-8 consumed; `S_bts`: `bts`, `btc`)

**The bump.** `vendor/lean-sail` was tag v6 (`c816ea7a`) plus a Lean v4.36 patch. It is now
rems-project/lean-sail `main` at `e4745c82` (= tag v10, 2026-11-09), imported with `git archive`; the only
local change is `lean-toolchain` (v4.34.1 -> v4.36.0, `vendor/lean-sail-v4.36.patch`;
`vendor/lean-sail/PROVENANCE`). The old patch's edit to `ArchSemSequential` is no longer needed:
upstream `30af7f4` makes the same comparison a `Nat`. `diff -r` against a fresh `git archive` of
`e4745c82` differs only in `lean-toolchain`. The model (`vendor/x86isa/Out`) is generated by
Sail, not by lean-sail, and is unchanged (`git diff a425b9d -- vendor/x86isa` is empty); it was
not regenerated. No proof needed a repair.

Main is v6 plus 7 commits: `30af7f4` (finite choice as `Nat`), `2c33d84` (an explicit `open`),
`01bb54c` (`sail_assert`, with `assert` kept as a wrapper), `1e5b216` (an `Inhabited` instance for
Σ-types), `7cb64fa` (`ArchSem`'s `MonadExcept`), `aa16711` (`set_slice_int`; `parse_hex_bits`,
`parse_dec_bits`, `valid_*_bits`; `prerr_*`) and `e4745c8` (toolchain). What the model can see:
`scripts/lean-sail-deps.lean` lists the lean-sail constants (every constant defined in a `Sail*`
module, whatever its namespace) reached from the declarations of `Out.*` through their types and
values, opaque values included (181: `Sail.Common` 55, `Sail.ConcurrencyInterfaceV1` 99,
`Sail.IntRange` 21, `Sail.Sail` 6; `issues/8-model-bts/sail-deps.txt`); no `ArchSem` constant is
among them. 24 of them are outside the `Sail` namespace or are auxiliary proofs (the 21 `IntRange*`
constants, `instHPowInt_sail`, `instGetElem?IntToNatOfNat_sail`, `Sail.BitVec.join1._proof_1`);
`Sail/IntRange.lean` is not touched by v6..main and the other three sit in unchanged text
(`Sail/Sail.lean` 112-118, `Sail/Common.lean` 118). Of the 181, two changed:

- `set_slice_int` (`aa16711`), the I-8 fix. v6 cut the value to the slice width `len` before
  the update; main replaces `len` bits at `lo` and keeps the rest.
  `KR/Model/LeanSailMain.lean` restates v6's definition and evaluates the I-8 example on both
  (`set_slice_int_I8_main`: 2^63; `set_slice_int_I8_v6`: 0). The model reaches it only through
  `changeSlice_int` (`Out/Prelude.lean:408`), whose users are `bts`/`btr`/`btc` (`Out/Bit.lean`
  191, 275, 360, 429), the `div`/`idiv` dividend `rdx:rax` (`Out/Divide.lean` 82, 169; under v6
  the high half was lost), the paging walk (`Out/Prelude.lean` 792, 847, 924; each walk function
  begins with `assert (! app_view)`, and `R` pins `app_view` to true, `Statement/Defs.lean:233`), far `jmp`/`call` gate decoding (`Out/JumpAndLoop.lean`)
  and `Segmentationinst`. None of these was in a proved set before S3: `bts` was excluded for
  I-8, `btr`, `div` and `idiv` are not Kraken operations, and the rest are system paths. All
  of these model forms change meaning, and each change is the fix; only `bts`/`btc` are proved.
- `PreSail.assert` (`01bb54c`) is now `sail_assert p s`, whose body is v6's `assert`
  (`assert_eq_v6`, by `rfl`).

`sailTryCatchE` is reached but the `ConcurrencyInterfaceV1` copy is unchanged (`7cb64fa` changes
the `ArchSem` one). The `parse_*`/`valid_*` and `prerr_*` changes are not reached.

Regression after the bump (`test/hw/s3/rerun-*.out`, `rerun-regress.txt`): `test/hw/extmisc`
50 agree, 4 KRAKEN WRONG (was 47, 4 and 3 MODEL WRONG: the three `bts` vectors of I-8 now
agree; the rest of `run.out` is byte-identical; `extmisc/run.out` stays the v6 run, the I-8
evidence); `test/hw/bt` 19 agree, identical; `e1`, `unary2`,
`shift2`, `addr32`, `rep`, `rot816`, `narrow`, `narrowri` and `movmi32` reproduce their stored
`run.out` byte for byte. `lake build Lockstep3 HwVec ModelSmoke` passes (`ModelSmoke`
reproduces the v4.29 outputs). Lockstep3 was rerun reduced, `forms` only with 2 start states
instead of 12 (`python3 test/lockstep3/run.py forms --work W --jobs 6 --nstates 2 --k 10`, 7 min
wall; `test/lockstep3/results/forms-s3-reduced.md`, per-form rows included): 538 generated
programs (537 run), 90 forms, 5,901 Kraken steps, 0 failures, 0 mirror or block differences, 1 program not run (the I-2 `nopalign` size-0
directive, as in the stored `forms.md`). The full lockstep3 (12 states, directed, xmss) was not
rerun.

**The batch `S_bts`** (`KR/Sim/Forms/Bts.lean`), appended to `S_A` after `S_bt`:

| predicate | form | model handler |
|---|---|---|
| `BtsRR64`, `BtsRR32` | `bts r64, r64`, `bts r32, r32` | `x86_bts_0f_ab` |
| `BtsRI64`, `BtsRI32` | `bts r64, imm`, `bts r32, imm` | `x86_bt_bts_btr_btc_0f_ba` /5 |
| `BtcRR64`, `BtcRR32` | `btc r64, r64`, `btc r32, r32` | `x86_btc_0f_bb` |
| `BtcRI64`, `BtcRI32` | `btc r64, imm`, `btc r32, imm` | `x86_bt_bts_btr_btc_0f_ba` /7 |

Count, the EXTEND-ABC §1.7 way (operation x width x operand kind; register forms have no
address-size or addressing-mode variants): 2 x 2 x 2 = **8 cells**, the 8 predicates listed by
`grep -rhoE "^def [A-Z][A-Za-z0-9]+ \(i : Instr\) : Prop" KrakenRefinement/Sim/Forms/Bts`.
Of EXTEND-ABC's A-8 row, the 4 `bts` cells that were excluded for I-8 are now proved. `btc` was
not in the plan (an upstream Kraken operation, `KR/Ext/UpstreamOps.lean`); its 4 register cells
are added here. `btr` is not a Kraken operation.

- *Model side* (`KR/Model/Forms/Bts/Exec.lean`): `bits_changeSlice_bit` evaluates the model's
  `changeSlice_int x j 1 v` at width `w` to `x ||| 1 <<< j` or `x &&& ~~~(1 <<< j)` under main's
  `set_slice_int` (`set_slice_int_one_eq`); `bts_ab_exec_run`, `btc_bb_exec_run`,
  `bts_ba_exec_run`, `btc_ba_exec_run` and their 32-bit versions run the handlers to
  `btsPost`: the base written with the bit set (or flipped), CF the old bit, PF AF SF OF drawn,
  ZF kept, rip advanced. The `btc` value is `b_not` of the old bit, so the flip lemma takes the
  old bit as a hypothesis.
- *Kraken side* (`KR/Sim/Forms/Bts/Forms.lean`): one `instrEffect` lemma per form. Kraken's `bts`
  takes an immediate offset's low 8 bits, `btc` truncates its `Operand` immediate to the width;
  both are reduced modulo the width, so they agree (`immBit_trunc`), and the model's `imm8` is the
  encoded low byte.
- *Encoder*: `Enc.enc` had no `btc` arm. `Enc.btcOp` (`KR/Encoder/Core.lean`) emits
  `0f bb /r` and `0f ba /7 ib` for a register destination through `btOp`, the code of `bt`/`bts`;
  memory destinations and memory sources still give `none`.
- *Upstream-ops guard* (final state, after `S_bts16` below): `upstreamOpB` keeps `btc` with a
  memory destination, a memory source or width 8, and `not_extX_upstream_ops`' `btc` conjunct is
  replaced by three narrower ones (memory destination, memory source, W8). They are true of
  `S_extX` with `S_bts` and `S_bts16` in it; every other conjunct is unchanged. Through
  `upstreamOpB`, the textually unchanged `extX_not_upstreamOp` also narrows in meaning (it no
  longer speaks of the register `btc` forms at W64/W32/W16).
- *Classifier and witness*: `btsB` and `btsB_sound`; `btsProg` (8 instructions, one per form,
  `btsProg_classified`), `btsB_rejects` (W16 `bts`/`btc`, `btc` with a memory destination or
  source, `bt`). `KR/Ext/BtsWitness.lean`: `btsImage_check` (the encoder's 33 bytes at
  0x401000, by kernel evaluation), `bts_encodable`, `bts_start_R`, `btsRax_first_step` (`bts rax,
  rcx` from rax = 0, rcx = 127 sets bit 63) and `headline_ext_btsRax_witness`; and through a
  `btc` immediate form, `btc_start_R`, `btcR11_first_step` (`btc r11, 0x46` from r11 = 0xff
  clears bit 6) and `headline_ext_btcR11_witness` (added in review round 1); both witnesses are
  instantiated at `trivialChoiceSource` in `test/headline/Axioms.lean`.

**Hardware and encoder evidence.** `test/hw/s3/` (`cases.tsv`, `run.sh`, `run.out`,
`cmp.jsonl.gz`): 58 vectors, `bts` and `btc` at W64, W32 and W16, register and immediate offsets
(below, at and above the width, imm8 with the top bit set at every width, negative register
offsets, the bit already set or clear, REX.B/REX.R, base = offset), run on the CPU, through Kraken
and through the model: **58 agree** (PF AF SF OF masked as model-undefined; the last 8, imm8 255
and 128 at W16 and W64, were added in review round 1). The 18 W16 vectors are the evidence for
`S_bts16` below.
`test/genc/s3/` (`Bit.lean`, `bit_check.py`, `bit_check.out`): 3,600 rows (`bt`, `bts`, `btc` x
W64/W32/W16 x 16 base registers x (16 offset registers + 9 immediates)). `Enc.encodeAt` encodes
all of them; LLVM MC (rustc 1.99.1) agrees on all 3,600 rows (16,080 bytes). GNU as agrees on
3,312 and rejects the other 288, which are the rows with immediates -1 and -128 (GNU as reads
`bt*`'s imm8 as unsigned).

**Size and cost.** 1,128 counted lines (`grep -cv '^\s*$\|^\s*--'`): `Model/Forms/Bts/Exec.lean`
579, `Sim/Forms/Bts/` 380 (Forms 293, Classify 45, Sound 23, `Bts.lean` 19), `Ext/Bts.lean` 47,
`Ext/BtsWitness.lean` 95, `Model/LeanSailMain.lean` 27 (review round 1 added the `btc` witness:
`Ext/BtsWitness.lean` is now 143, 1,176 in all). The full `lake build` after the change
took 5 min 27 s wall on the shared host (it rebuilds everything above `Out`); the full axiom
audit is clean.

**The batch `S_bts16`** (`KR/Sim/Forms/Bts16.lean`; added in a second pass), appended to `S_A`
after `S_bts`: `BtsRR16`, `BtsRI16`, `BtcRR16`, `BtcRI16`, the same handlers at operand size 2
(`66 [REX] 0F AB /r`, `0F BB /r`, `0F BA /5 ib`, `/7 ib`): 2 x 1 x 2 = **4 cells**, so the stage
adds 12 cells in all (the 12 predicates of the `grep` above).

- *Decode*: `decode_66_two` (`KR/Sim/Forms/Bts/Forms16.lean`) is the fetch and decode of
  `66 [REX] 0F op ModRM` with mod = 11, built from `pre1_run`/`pre_66_rex_run` and
  `sse_decode_rr` (the pieces of `decode_sse`), with the prefix vector `pf66 0F n` kept explicit
  so that the handlers see the operand-size override.
- *Model side* (`KR/Model/Forms/Bts/Exec16.lean`): `bts16_ab_exec_run`, `btc16_bb_exec_run`,
  `bts16_ba_exec_run`, `btc16_ba_exec_run`, for any prefix vector with the `66` override and no
  segment or address-size prefix: the low word of the base with the bit set (flipped), written
  through `write_rgfi_size` at size 2, which keeps bits 63:16 (`mergeLow16`).
- *Kraken side*: `Reg64s.set` at W16 is `replaceLow` of the low word; `mergeLow16_eq`
  (`Sim/Forms/Rot816/Sim.lean`) identifies the two.
- *Upstream-ops guard*: the W16 `btc` shapes leave `upstreamOpB`; the width conjunct of
  `not_extX_upstream_ops` becomes `w = .W8 → ...` (the memory conjuncts are unchanged).
- *Classifier and witness*: `bts16B`, `bts16B_sound`, `bts16Prog` (5 instructions,
  `bts16Prog_classified`), `bts16B_rejects` (W32, W8, memory destination or source, `bt`).
  `KR/Ext/Bts16Witness.lean`: `bts16Image_check` (24 bytes, equal to GNU `as` output),
  `bts16Ax_first_step` (`bts ax, cx` from rax = 2^63, rcx = 31 gives rax = 2^63 + 2^15: bit 15
  set, bits 63:16 kept) and `headline_ext_bts16Ax_witness`, instantiated at
  `trivialChoiceSource` in `test/headline/Axioms.lean`.
- *Encoder*: unchanged; the W16 rows of `test/genc/s3/` above already cover it.

Size: 715 counted lines (`Exec16` 268, `Forms16` 249, `Classify16` 27, `Sound16` 19,
`Bts16.lean` 14, `Ext/Bts16.lean` 43, `Ext/Bts16Witness.lean` 95).

**Not done.** `btc` and `bts` with a memory base (bit-string addressing) and `btc` with a memory
source. (Round 3, stage T4: `btc [m], imm8` done; `btc [m], r` not done, I-110 and I-111.)

## Stage S4 as landed (read-modify-write: the memory-operand family, ALU, unary, shifts and rotates)

**What landed.** The batch `S_rmwAlu` (`KR/Sim/Forms/Rmw.lean`), appended to `S_A`:

```
S_rmwAlu i := ∃ (o, w) : BOp × Width, BopMR o w i ∨ BopRM o w i ∨ BopMI o w i
BopMR o w i := ∃ b ix e r, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.reg r))
BopRM o w i := ∃ r b ix e, i = .regular .W64 w (o.mk (.reg r) (.mem ⟨some (.reg b), ix, e⟩))
BopMI o w i := ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))
```

`BOp` is stage E8's `add or and sub xor cmp test`; `w` ranges over W8 W16 W32 W64; the memory
operand is a base register, an optional index (any register the encoder accepts, any scale) and
a displacement, at address size 64 (`krAddrIx`). Every immediate the encoder accepts is covered:
`80 ib` (W8), `81 iw/id` and `83 ib` (W16 W32 W64, either choice of the hint), `F6 ib`/`F7`
(`test`).

**Cells (EXTEND-ABC §1.7 count).** 80 cells are in `S_rmwAlu`:

| op | `[m],r` | `r,[m]` | `[m],imm` | widths | cells |
|---|---|---|---|---|---|
| add, or, and, sub, xor, cmp | yes | yes | yes | 8 16 32 64 | 6 × 3 × 4 = 72 |
| test | yes (`r,[m]` the same cell) | — | yes | 8 16 32 64 | 2 × 4 = 8 |

Of these, 4 were proved before (xor RM64, xor MR64, xor MI8, cmp MI8 in `S_xmss3a20`/round 1),
so **76 cells are new**:

- add: MR8 MR16 MR32 MR64, RM8 RM16 RM32 RM64, MI8 MI16 MI32 MI64 (12)
- or: the same 12; and: the same 12; sub: the same 12
- xor: MR8 MR16 MR32, RM8 RM16 RM32, MI16 MI32 MI64 (9)
- cmp: MR8 MR16 MR32 MR64, RM8 RM16 RM32 RM64, MI16 MI32 MI64 (11)
- test: MR8 MR16 MR32 MR64, MI8 MI16 MI32 MI64 (8)

12 + 12 + 12 + 12 + 9 + 11 + 8 = 76. The 98 binary-ALU memory cells of the §1.7 residue are
these 76 and the 22 `adc`/`sbb` memory cells (below).

**Design.** One read-modify-write library, instantiated per (operation, width) by two
parameters, never per cell:
- model side (`KR/Model/Forms/Rmw/Exec.lean`): `rmw_eg_run`, `rmw_ge_run`, `rmw_ei_run` run the
  E-G, G-E and E-I handlers with a memory operand at any operand size 1/2/4/8 and any operation
  number, to `write_user_rflags; write_iptr` on the state whose memory is `rmwMem n sz σ.mem ea r`
  (the `sz` bytes of the result written at the effective address `ea` it read from; unchanged for
  `cmp`/`test`). The load is `rme_sizeN_run` and the store `wme_sizeN_run` at the same `ea`;
- Kraken side (`KR/Sim/Forms/Rmw/Kraken.lean`): `loadW_all`/`storeW_all` (any width),
  `bop_mr_all`/`bop_mi_all` (the bytes loaded at `A = krAddrIx …` and, for every AF, `memNext`:
  status, store of the result at the same `A`, next directive), `bop_rm_all` (loaded bytes, then
  E8's register successor `bopNext`);
- the library lemma `rmw_finish` (`KR/Sim/Forms/Rmw/Finish.lean`) joins the two: model run to
  `rmwMem`, flags write with Kraken's status for some AF, Kraken's `memNext` for every AF, the
  store window inside Kraken's data memory ⇒ `InstrSimFor`'s conclusion (via `R.of_storeN`);
  `rr_finish_all` is E8's `rr_finish` at every width, for `r,[m]`;
- the arithmetic and flags are shared with the register forms: `bop_spec_all`
  (`KR/Sim/Forms/Rmw/Spec.lean`) is E8's `bop_spec` at W8/W16 and the W32/W64 register-form
  spec lemmas of rounds 0-1 (`gpr_*_spec_4_run`, `gpr_*_spec_8_run`, `logicFlags32`, …) at
  W32/W64;
- decode: `mem_decode` (`KR/Sim/Forms/Rmw/Decode.lean`) over `enc_ashape_ix`/`operand_ix`;
  the immediate shape `enc_bop_mi` (`EncMI.lean`, `ImmMI.lean`) covers the `83`/`81` choice.

**Hardware vectors** (`test/hw/s4/`, run before the proofs): 1532 one-instruction vectors over
the whole S4 cell space (ALU incl. adc/sbb, unary, shifts and rotates, shld/shrd), three memory
shapes (`8(%rdi)`, `3(%r12,%rbx,4)`, and a displacement whose window straddles a page boundary at
widths 16-64; at W8 that shape is the last byte of the page and crosses nothing), 0 cases without
a vector. All 1436 `-in` vectors agree (CPU, Kraken, model); 1252 of them are vectors of admitted
cells, the other 184 belong to cells in no set (72 `shld`/`shrd`, not landed, and 112 narrow
rotates by `cl` with a count within the bound, cells excluded for I-6). The 96 vectors of the
I-6 narrow rotates with masked count above the rotation width are tagged `-out` (90 MODEL WRONG,
6 agree by coincidence): 40 of them by `cl`, 56 by `imm8` (so I-6 is not specific to `cl`; the
narrow batch below admits only literal counts up to the width). Store and flag mutations are caught on every baseline-agree vector
(`mutate.out`).

**Witness** (`KR/Ext/RmwWitness.lean`): `rmwAluProg`, 22 instructions covering every
(operation, kind) and every immediate encoding, laid out at 0x401000 (`rmwAluImage_check`; the
bytes equal GNU `as` output); `headline_ext_addMem_witness` applies `headline_ext` to the run of
`add [rsi], eax` that loads 1 from 0x600000 and stores 6 there. `KR/Ext/RmwKindsWitness.lean`
(close-out) adds one-step Kraken runs, each applied through `headline_ext`, from other directives
of the S4 witness programs, so every operand kind is run in Lean: `add byte [rsi], 5` (`[m],imm`),
`add r8b, [rsi+3]` (`r,[m]`), `test edx, [rsi]` (no store), `sar dword [rbx-4], cl` (shift by
`cl`), `not word [r13]` (flag-free unary) and `shl word [rdi+rcx*4+8], 1` (the `D1` count-1
form).

**`adc`/`sbb` (`S_rmwCarry`, `KR/Sim/Forms/RmwCarry.lean`), appended to `S_A` after
`S_rmwAlu`:**

```
S_rmwCarry i := ∃ (o, w) : COp × Width, CopMR o w i ∨ CopRM o w i ∨ CopMI o w i
```

with `COp = adc | sbb` and `CopMR`/`CopRM`/`CopMI` the `BopMR`/`BopRM`/`BopMI` shapes over
`COp.mk`. 24 cells (2 ops × 3 kinds × 4 widths); `adc`/`sbb r64,[m]` were proved before (A-1,
`S_aluCarry`), so **22 are new**: adc MR8 MR16 MR32 MR64, RM8 RM16 RM32, MI8 MI16 MI32 MI64 (11)
and the same 11 for sbb. With the 76 above this closes the 98 binary-ALU memory cells of the
§1.7 residue. The proofs reuse the library: the model runs are the same `rmw_eg_run`,
`rmw_ge_run`, `rmw_ei_run` (operation numbers 2 and 6); `rmw_finish_st`/`rr_finish_st`
(`KR/Sim/Forms/Rmw/FinishSt.lean`) are `rmw_finish`/`rr_finish_all` stated over the result and
status directly instead of `BOp`; the result/flags lemma `cop_spec_all` (`CarrySpec.lean`) is
stage E1's `gpr_adc_spec_4_run`/`_8_run` (the register forms' lemmas) at W32/W64 and the new
size-1/2 runs `gpr_adc_spec_1_run` & co. (`KR/Model/Forms/AluCarry/Spec816.lean`) at W8/W16; the
carry-in is Kraken's CF through `R` (`cfIn_eq`). Witness `KR/Ext/RmwCarryWitness.lean`:
`rmwCarryProg` (10 instructions, every (operation, kind), every width, bytes equal GNU `as`),
`headline_ext_adcMem_witness` on `adc [rsi], eax` with the carry set (1 + 5 + 1 = 7 stored).

**Unary (`S_rmwUnary`, `KR/Sim/Forms/RmwUnary.lean`), appended to `S_A` after `S_rmwCarry`:**

```
S_rmwUnary i := ∃ (u, w) : UOp × Width, UopM u w i
UopM u w i   := ∃ b ix e, i = .regular .W64 w (u.mk (.mem ⟨some (.reg b), ix, e⟩))
```

with `UOp = inc | dec | not | neg` (stage E8's, `KR/Sim/Forms/Narrow/UnaryK.lean`). 16 cells
(4 ops × 4 widths), **all new** (no earlier batch has a unary memory form). Model side
(`KR/Model/Forms/Rmw/Unary.lean`): `rmw_incdec_run`, `rmw_neg_run`, `rmw_not_run` are the memory
twins of E8's `nincdec_exec_run` & co. The handlers write the flags *before* the store (the E-G
binary handler stores first), so the store is run on the state after the flags write, which keeps
`UserMode64` (`userMode64_flags`). The address is the one the load used, and the fault/read order
is the same as `rmw_eg_run`'s. Sim side (`Rmw/UnaryK.lean`, `Rmw/UnaryMem.lean`):
- `inc dec neg` close with `rmw_finish_st`; `not` (no flags) closes with the new `rmw_finish_keep`;
- the result/flags lemma `arith_spec_all` is E8's `arith_spec` extended to W32/W64 by the register
  forms' `gpr_add_spec_4_run`/`gpr_sub_spec_size4_run`/`_8_run`;
- `inc_kst_all` & co. are E8's lemmas at every width.

Witness `KR/Ext/RmwUnaryWitness.lean`: `rmwUnaryProg` (8 instructions, every op, every width
twice, bytes equal GNU `as`), and `headline_ext_negMem_witness` on `neg dword [rsi]` (1 → `ff ff ff ff`).

**Shifts and rotates at W32/W64 (`S_rmwShift`, `KR/Sim/Forms/RmwShift.lean`), appended to `S_A`
after `S_rmwUnary`:**

```
S_rmwShift i := ∃ (o, W) : SOp × Bool, SopM o (sopW W) i      -- sopW true = W64, false = W32
SopM o w i   := ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)
```

with `SOp = rol | ror | rcl | rcr | shl | shr | sar` (`KR/Sim/Forms/Rmw/ShiftK.lean`) and `c` any
`ShiftCountExpr`: an `imm8` (the encoder's `D1 /k` when the value is 1, else `C1 /k ib`, either
choice of the hint) or `cl` (`D3 /k`). A cell is (operation, width, count kind `imm`/`cl`), as in
`test/hw/s4/cases.tsv`. **28 cells, all new** (no earlier batch has a group-2 memory form):

- W32: rol-imm rol-cl ror-imm ror-cl rcl-imm rcl-cl rcr-imm rcr-cl shl-imm shl-cl shr-imm
  shr-cl sar-imm sar-cl (14)
- W64: the same 14.

Model side (`KR/Model/Forms/Rmw/Shift.lean`): `rmw_grp2_one_run`, `rmw_grp2_ib_run`,
`rmw_grp2_cl_run` run the `D1`/`C1`/`D3` handler with a memory operand at operand size 1/2/4/8.
The handler's order is: operand load at the effective address (the immediate size argument is
irrelevant without RIP-relative addressing), `add_to_iptr`, the count (1, the `ib` byte read
after the displacement, or `cl`), masked with 63 under REX.W and 31 otherwise (`cmask`), the
spec, `write_user_rflags out undef`, and then the store at the same address. Undefined flag bits
are drawn from the choice source, so the conclusion `WurStore` is existential over the six drawn
bits (each equal to `out`'s bit where `undef` is clear) and the choice state. After that come the
store (`wrN`) and `write_iptr`. Sim side:
- `sop_mem_all` (`ShiftK.lean`): Kraken loads `w.bytes` at `kA` and, for every outcome
  `SOp.KOut` (its `undefined` choices included), stores at the same address;
- `SAgree o w` (`ShiftAgree32.lean`, `ShiftAgree64.lean`, 14 lemmas): the model's spec
  `shiftSpecX` on the loaded value agrees with `SOp.KOut` per count class (0, 1, ≥ 2), from
  the register forms' spec lemmas (stage C2 `ShiftSpec*`, stage E3 `Spec32`/`Spec64`);
- `rmw_finish_wur` (`FinishWur.lean`) joins `WurStore` and Kraken's outcomes. It is
  `rmw_finish_st` with the flags drawn rather than given;
- `enc_sop_m` (`ShiftMEnc.lean`) is the encoder's shape (`D1`/`C1 ib`/`D3`, `SCntB`). `cnt_mask`
  and `cnt_one` equate the model's masked count with Kraken's `interpMasked` at W32/W64.
`instrSim_sopM` (`ShiftMem.lean`) puts these together.

Witness `KR/Ext/RmwShiftWitness.lean`: `rmwShiftProg` has 8 instructions covering every
operation, both widths, and counts 1, `imm8` and `cl`; its bytes equal GNU `as` output.
`headline_ext_shlMem_witness` is the witness on `shl dword [rsi], 4` (1 → `10 00 00 00`, for
every choice of the undefined flags).

**Shifts and rotates at W8/W16 (`S_rmwShiftN`, `KR/Sim/Forms/RmwShiftN.lean`), appended to
`S_A` after `S_rmwShift`:**

```
S_rmwShiftN i := ∃ (o, W) : SOp × Bool, SopMN o (sopWN W) i   -- sopWN true = W16, false = W8
SopMN o w i   := ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c) ∧
                   NCount o w c
NCount o w c  := True                                                  -- shl, shr, sar
              |  ∃ v, c = .imm8 (.int64 v) ∧ rotCount v ≤ nBound o w   -- rol ror (8/16), rcl rcr (9/17)
```

`rotCount v` is Kraken's masked count of the literal (its low byte, masked to 5 bits), as in
stage E7's `S_rot816`. A cell is (operation, width, count kind), as above. Of the 28 W8/W16
group-2 cells, **20 are in the batch, all new**:

- `shl shr sar` at W8 and W16, by `imm8` (including the `D0`/`D1` count-1 form) and by `cl`, every
  count: 12 cells;
- `rol ror rcl rcr` at W8 and W16 by a literal `imm8` whose masked value is at most the rotation
  width (8/16 for `rol ror`, 9/17 for `rcl rcr`): 8 cells, each with this count side condition;
- excluded: `rol ror rcl rcr` at W8 and W16 by `cl` (8 cells; I-6, the count is not static).
  (Proved in round 4, EXTEND-4 Stage P4, after the translator fix of I-6: `S_rmwShiftNAll`, every
  count and `cl`, with any address-size-64 operand and at address size 32.)

The count bound is exact for the classifier: `rmwShiftNB_rot_bound` checks, for each of the eight
(rotate, width) pairs and all 256 low bytes of the literal, that the instruction is accepted iff
the masked count is at most 8/16 (`rol ror`) or 9/17 (`rcl rcr`); `rmwShiftNB_rejects` rejects
the narrow rotates by `cl` and `ror byte 9`, `rol word 17`, `rcl byte 10`, `rcr word 18` and
`rcl word 0x3f`. Above the bound the model's rotation is wrong
(`Sim/Forms/Rot816/Excluded.lean`, and the 56 `-out` `imm8` vectors).

Model side: `KR/Model/Forms/Rmw/Shift8M.lean` has `rmw_grp2b_{ib,one,cl}_run`, the byte twins
(`C0`/`D0`/`D2`, operand size 1, count mask 31) of the W32/W64 run lemmas; W16 uses
`rmw_grp2_*_run` at operand size 2 (`66` prefix, mask 31). `KR/Model/Forms/Rmw/ShiftSpecN.lean`
adds the missing narrow spec lemmas: `sar8_spec_*`, `shl16_spec_*`, `shr16_spec_*`,
`sar16_spec_*`, each for counts 0, 1, 2..w-1 and w..31 (for counts of at least the width `shl`/
`shr` leave CF, AF, OF undefined; `sar` sets CF to the sign bit). Sim side:
- `SAgreeN o w` (`ShiftAgreeN.lean`, 14 lemmas `sagree_*8`, `sagree_*16`) is `SAgree` for every
  masked count up to `nBound o w` (31 for the shifts), from stage C2's `shl8_spec_*`/`shr8_spec_*`,
  stage E7's `Rot816/Spec.lean` and the new lemmas; Kraken's outcome relation `SOp.KOut` and
  `sop_mem_all` are pass 3's, unchanged (at W8/W16 Kraken leaves CF undefined for `shl`/`shr`
  counts of at least the width, which `KOut` allows);
- `enc_sop_mw` (`ShiftMNEnc.lean`) is `enc_sop_m` at every width (byte opcodes at W8);
- `instrSim_sopMN` (`ShiftMemN.lean`) is `instrSim_sopM` with `ncount_le` (Kraken's masked count
  is below 32 and at most `nBound`) in place of the W32/W64 mask bound.

Witness `KR/Ext/RmwShiftNWitness.lean`: `rmwShiftNProg` has 12 instructions covering every
operation, both widths, counts 1, `imm8` and `cl`, and the rotates at their largest admitted
counts (`ror byte 8`, `rol word 16`, `rcl byte 9`, `rcr word 17`); its bytes equal GNU `as`
output. `headline_ext_rolMem_witness` is the witness on `rol byte [rsi], 4` (1 → `10`, for every
choice of the undefined OF). Hardware: every admitted narrow cell has `-in` vectors in
`test/hw/s4/`, all agreeing (`shl shr sar` at counts 0, 1, 2, w-1, w, w+1, 17, 31, 33, 255;
rotates at counts up to the bound).

**Not done in S4** (EXTEND-ABC §1.7 residue still open):
- the 8 `shld`/`shrd` memory cells at W32/W64. Hardware vectors for them are in `test/hw/s4/`
  and agree.

## Stage S4b as landed (`S_rmwShxd`: `shld`/`shrd` on memory at W32/W64)

S4b closes the S4 residue above: the 8 `shld`/`shrd` memory cells at W32/W64. The batch
`S_rmwShxd` (`KR/Sim/Forms/RmwShxd.lean`) is appended to `S_A` after `S_rmwShiftN`:

```
S_rmwShxd i := ∃ (l, W) : Bool × Bool, ShxdM l (sopW W) i     -- l = shld; sopW true = W64, false = W32
ShxdM l w i := ∃ b ix e r c,
  i = .regular .W64 w (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r w) c)
```

`shxdOperation l` is `.shld` when `l` and `.shrd` otherwise (stage A-4's `Shift2/Enc.lean`); `c`
is any `ShiftCountExpr` (`imm8` or `cl`); `ix` is an optional index at any scale; the address
size is 64. **Cells (EXTEND-ABC §1.7 count: operation × width × count kind): 8, all new**:

- W32: shld-imm shld-cl shrd-imm shrd-cl (4)
- W64: the same 4.

This is the "memory at W32/W64 (8)" entry of the §1.7 `shld shrd` row. The 8 W16 cells (register
and memory) are still excluded: there Kraken's result and flags are undefined for a masked count
above 16 (the `count > w.bits` branches of the `.shld`/`.shrd` arms of `Operation.interp`,
`Sem:825, 831, 839, 844`).

**Undefined results and flags.** At W32/W64 both sides mask the count to 5/6 bits (Kraken
`interpMasked`; the model's `cmask`, 63 under REX.W, else 31), so Kraken's `count > w.bits` branch
(undefined result and flags) cannot be reached. `shxd_mem_all` discharges it from the mask bound.
For masked count 0, Kraken stores the loaded value back (`s.set dst a`) and keeps the status;
the model's `shld/shrd_spec_*` at count 0 return the operand, `out = f` and `undef = 0`, and the
handler stores the result. So both sides store the same bytes and keep every flag. For count
≥ 1, CF is defined on both sides (the last bit shifted out), as are SF, ZF and PF (from the
result). OF is defined at count 1 and drawn otherwise, and AF is always drawn. The model's
result-undefined flag (the second component of the spec) is `false` for every masked count.

Model side (`KR/Model/Forms/Rmw/Shxd.lean`): `rmw_shxd_ib_run` and `rmw_shxd_cl_run` run
`x86_shld_shrd` (opcodes `0F A4`/`A5`/`AC`/`AD`) on a memory operand at operand size 4/8. The
handler's order is: operand load, the source register, `add_to_iptr`, the count (`ib` after the
displacement, or `cl`), the mask `cmask`, the spec, `write_user_rflags`, then the store at the
same address and `write_iptr`. The conclusion is S4's `WurStore`. Sim side:
- `shxd_mem_all` (`ShxdK.lean`): Kraken loads `w.bytes` at `kA` and, for every outcome
  `ShxdKOut` (masked count 0: same value and status; otherwise the result `shxdV`, CF `shxdCF`, OF
  pinned at count 1, AF and OF otherwise free), stores at the same address;
- `XAgree l w` (`ShxdAgree.lean`, `xagree_shld64`, `xagree_shrd64`, `xagree_shld32`,
  `xagree_shrd32`, `xagree_all`): the model spec `shxdSpec` agrees with `ShxdKOut` for every
  masked count, from stage A-4's and `Shrd64`'s `shld/shrd{32,64}_spec_{zero,one,ge2}`;
- `forms_shxd` (`ShxdEnc.lean`) is the encoder's shape (`0F A4/AC ib`, `0F A5/AD`); the encoder is
  unchanged;
- `instrSim_shxdM` (`ShxdMem.lean`) joins these with S4's `rmw_finish_wur`.

Classifier `rmwShxdB` (`KR/Sim/Forms/Rmw/ClassifyShxd.lean`, imports only Kraken) and
`rmwShxdB_sound`. `KR/Ext/RmwShxd.lean`: `rmwShxd_le_ext`, `rmwShxdProg` (8 instructions, one
per cell; counts 4, 31, 63, 255 and `cl`; operands `[b]`, `[b + d8]`, `[b + x*s + d]` with scales
1, 4 and 8, bases including `rsp`, `rbp`, `r12`, `r13`), `rmwShxdProg_classified`, and
`rmwShxdB_rejects`. `rmwShxdB_rejects` rejects W16 by `cl` and `imm8`, address size 32 at W32
and W64, a rip-relative and a base-less operand, the register form, and `shl [m]`. The guard is
`rmwShxd_not_upstreamOp` (`KR/Ext/UpstreamOps/A.lean`).

Witness `KR/Ext/RmwShxdWitness.lean`: the bytes of `rmwShxdProg` equal GNU `as --64` output
(`rmwShxdImage_check`). `shxd_steps` runs two Kraken steps from `startShxd` (eax = 0xF0000000,
rdx = 0xAB, cl = 8, the dword `1` at 0x600000):
1. `shld dword [rsi], eax, 4` stores `0x1F`;
2. then `shrd qword [rsi], rdx, cl` stores `0xAB00000000000000`.

These results hold for every choice of the undefined flags. `headline_ext_shxdMem_witness` applies
`headline_ext` to that run.

**Hardware** (`test/hw/s4b/`, run before the proofs): 432 vectors, all agree (CPU, Kraken, model).
S4's 72 `shld`/`shrd` vectors had no masked count 0 at a nonzero count, and none with a flag set
on input at a masked count 0 (16 of them run with CF set on input, at counts 2 and 31).
The 432 add, per cell, counts 0, 1, 2, w−1, w, w+1, 2w−1, 96, 127, 128 and 255 (`imm8` also −1
and −128; at W64, 2w−1 is 127 and runs once), with input flags CF ZF SF OF = 0000 and 1111 and
two (memory, source) pairs, on `8(%rdi)`. The harness sets only those four input flags, so PF and
AF are 0 on input: that a masked count 0 keeps PF and AF set rests on the proof (`xagree_*` at
count 0), not on a vector with those bits set. The shapes `3(%r12,%rbx,4)` and a
page-straddling `D(%rsp)` run at counts 1, w−1, w and 255. Mutation self-test: the store mutation is caught on all 288 vectors where it applies
(on the 144 others the step leaves memory unchanged, e.g. masked count 0, so there is no stored byte to flip). The flag
mutation is caught on all 432.

Count command: `grep -c . test/hw/s4b/cases.tsv` (433 = 432 vectors + header); cells from the
`S_rmwShxd` definition above, 2 (`l`) × 2 (`W`) × 2 (`imm8`/`cl`).

## Stage S5 as landed (memory-source forms)

**Scope.** Memory-source forms: the source is a read-only memory operand, the destination is a
register. The operand is `[b + e]` or `[b + x*s + e]` (any scale) at address size 64. Kraken
computes its address with `krAddrIx`.

**Cells (18), counted as in EXTEND-ABC §1.7 (operation × width × operand kind).** Pass 1
landed 14; pass 2 added the last 4 (`imul r,[m],imm` and `vpaddd [m]`).

| §1.7 row | cells landed | predicate | batch / set |
|---|---|---|---|
| `movsx`/`movsxd` | `r32 ← [m8]`, `r32 ← [m16]` (2) | `Movsx8M32`, `Movsx16M32` | `S_memSrc` ⊆ `S_A` |
| `movzx` | `r64 ← [m8]`, `r64 ← [m16]` (2) | `Movzx8M64`, `Movzx16M64` | `S_memSrc` |
| `cmovcc` (A-16 row: `r,[m]`) | `r64,[m]`, `r32,[m]` (2), all 16 condition codes | `CmovM64`, `CmovM32` | `S_memSrc` |
| `mul imul1` | `[m]` at W64 and W32 for each (4) | `MulM64`, `MulM32`, `Imul1M64`, `Imul1M32` | `S_memSrc` |
| `imul` 2/3-operand | `r,[m]` at W64 and W32 (2) | `ImulRM64`, `ImulRM32` | `S_memSrc` |
| `imul` 2/3-operand | `r,[m],imm` (6B and 69) at W64 and W32 (2) | `ImulRMI64`, `ImulRMI32` | `S_memSrc` |
| C-4 `mulx` | `r64,[m]`, `r32,[m]` (2) | `MulxM64`, `MulxM32` | `S_mulxMem` ⊆ `S_C` |
| C-3 `vpaddd` | `xmm,xmm,[m]`, `ymm,ymm,[m]` (2) | `VpadddMX`, `VpadddMY` | `S_vpadddMem` ⊆ `S_C` |

How the count was made. `S_memSrc` (`KR/Sim/Forms/MemSrc.lean`) is a disjunction of 14
predicates, and `S_mulxMem` (`KR/Sim/Forms/MemSrc/Mulx.lean`) and `S_vpadddMem`
(`KR/Sim/Forms/MemSrc/Vpaddd.lean`) are disjunctions of 2 each. Each predicate is one cell: one
operation at one width with one operand kind, for every register, base, index, scale,
displacement, immediate and hint. The commands below print 14, 2 and 2:

```
sed -n '/^def S_memSrc/,/^$/p' KrakenRefinement/Sim/Forms/MemSrc.lean | grep -o '[A-Za-z0-9]* i' | wc -l
sed -n '/^def S_mulxMem/p' KrakenRefinement/Sim/Forms/MemSrc/Mulx.lean | grep -o '[A-Za-z0-9]* i' | grep -v '^S_' | wc -l
sed -n '/^def S_vpadddMem/p' KrakenRefinement/Sim/Forms/MemSrc/Vpaddd.lean | grep -o '[A-Za-z0-9]* i' | grep -v '^S_' | wc -l
```

`cmovcc` counts as one cell per width, as in EXTEND-ABC §1.7. The movzx `r64` destinations are
the four residue cells of the §1.7 `movzx` row. This stage lands the two memory ones; the two
register ones are not S5 forms.

**Where the sets grew.**
- `S_A` gained the disjunct `∨ Sim.MemSrc.S_memSrc i` (`KR/Ext/Set.lean`), and `instrSim_A` gained
  the arm `| exact Sim.MemSrc.instrSim_memSrc` (`KR/HeadlineExt.lean`).
- `S_C` gained the disjunct `∨ Sim.MemSrc.S_mulxMem i` (`KR/Ext/SetX.lean`), and `instrSim_C`
  gained the arm `| exact Sim.MemSrc.instrSim_mulxMem` (`KR/HeadlineExtX.lean`).
- Pass 2 appended `∨ ImulRMI64 i ∨ ImulRMI32 i` to `S_memSrc`, `∨ Sim.MemSrc.S_vpadddMem i` to
  `S_C`, and the arm `| exact Sim.MemSrc.instrSim_vpadddMem` to `instrSim_C`.
- All are appends, and no statement changed. Each appended `S_C` disjunct meant adding `true_or`
  to one proof whose `simp only` names `S_C`'s disjuncts: `extXMB_sound` in
  `KR/Ext/VexMemWitness.lean` (pass 1) and `extXS5B_sound` in `KR/Ext/MulxMemWitness.lean`
  (pass 2). Their statements did not change.
- The encoder did not change: `git diff a425b9d -- KrakenRefinement/Encoder` is empty. Every S5
  form already had an encoding:
  - `Enc.enc`: `movsxOp`/`movzxOp`, `withModRM … [0x0f, 0x40 + cc]`, `unaryOp` (`F7 /4`, `/5`),
    `imulOp` (`0F AF`);
  - `Enc.encX`: `mulxForms` through `rmMod`'s memory branch; `avxForms`' `vpaddd` `.mem` arm.
  - `Enc.enc`: `imulOp`'s `immChoice` between `6B ib` and `69 id` for `imul r,[m],imm`.
  So G-enc gets no new rows.

**Proof structure.** There is one model lemma per handler, and it is generic in the operand.
`Model/Forms/MemSrc/Exec.lean` states each handler after decode for an operand read
`OperandRead σ pc L rms rex modrm sib v n a`. That is the result of
`x86_operand_from_modr_m_and_sib_bytes` for every segment the operand can select. It holds for a
register operand (`operand_reg_run`) and for a memory operand (`operand_mem_run` with
`rme_size{1,2,4,8}_run`) alike. The handler lemmas are:
- `movzx64_exec_run`;
- `cmov64_exec_run'` and `cmov32_exec_run'`. The operand is read whatever the condition. At size 4
  a false condition still writes the destination's own low half, zero-extended;
- `mul64/32_exec_run'` and `imul1_64/32_exec_run'`;
- `imul64/32_exec_run'` (`0F AF`);
- `mulx64/32_exec_run` (`Model/Forms/MemSrc/Mulx.lean`);
- `imul_rmi64/32_exec_run'` (`Model/Forms/MemSrc/ImulRmi.lean`, pass 2). The model's
  `x86_imul_op_en_rmi` passes `bits_of_int imm_size 3`, not `0#3`, as the operand read's
  immediate-length argument. That argument only adjusts a rip-relative displacement, so
  `effective_addr_nib` and `operand_mem_run_nib` restate the E4 effective-address run and
  `operand_mem_run` for any value of it when mod = 0 → r/m ≠ 5;
- `vpaddd_rm_run` (`Model/Forms/MemSrc/Vpaddd.lean`, pass 2), the memory twin of E14's
  `vpaddd_rr_run`: the operand read is E15's `operand_zmm_mem_run`, the add is
  `simd_add_spec_packed`, and the write is `write_zmmi_size_run`.

The simulations (`Sim/Forms/MemSrc/{Movx,Cmov,Mul,Imul,Mulx}.lean`) all follow the E4 `movsx`
memory recipe: `enc_ashape_ix`, `loadN_all`, `MemAgree.loadN`, `operand_ix`, the one- or two-byte
decode, the handler lemma, and the existing `sim_gpr_rip`, `sim_gpr_flags_rip`,
`sim_gpr2_flags_rip` or `sim_gpr2_rip`. The value bridges come from the register forms:
`krMulHi64`, `krMulCf64`, `krImul*` (E2) and `krMulLo64`, `mulHi64_comm` (E13a), and
`BitVec.mul_comm` handles `imul`'s operand order. `mulx` with a memory source needed two new
pieces:
- `enc_vexMemG`, E15's `enc_vexMem` generalised to any VEX map, W and vvvv;
- `mulxMem_front`, which combines `decode_vex_m` (map 0F38), `operand_ix` with the VEX-derived REX
  bits, `dispatch_mulx` and the TYPE-13 check.

Pass 2 added:
- `enc_ashape_imm` (`Sim/Forms/MemSrc/ImulRmi.lean`): from `imulOp`'s `immChoice … >>= firstFit`,
  the bytes are an `AShape` with either the one-byte (`6B`, `immS8`) or the four-byte (`69`,
  `immFull`) tail. The simulation splits on it and uses `tail_num` with `rme_size1_run` or
  `rme_size4_run` for the immediate after the displacement;
- `encX_vpadddMem` and `vpadddMem_front` (`Sim/Forms/MemSrc/Vpaddd.lean`), the `mulxMem_front`
  recipe at map 0F, pp = 1, with vvvv = the first source (`vvvv_index`), then `dispatch_vpaddd`
  and the legacy exception check. The simulations use E15's `loadAvx_all`/`loadAvx_all256`,
  `rme_size16_run`/`rme_size32_run` and `sim_zmm_rip`.

**Kraken versus the model on `cmovcc`.** Kraken (`Sem:640-644`) reads the source and then writes
`if cc then src else dst` at the width; at W32 that zero-extends. The model's `x86_cmovcc` reads
the operand before testing the condition. Both therefore read memory when the condition is false,
and both fault when that read faults. The hardware does the same.

**Hardware vectors (before the proofs).**
- `test/hw/s5/`: `cases.tsv`, `run.sh`, `run.out`, `cmp.jsonl.gz`. There are 58 vectors through
  `RunCases.lean`, `runner.c` and `hw.py compare`, and all 58 agree. Pass 2 appended four rows
  that replay `ImulRmiWitness`'s four directives (`6B` and `69` at W64 and W32, with an index);
  the 52 earlier rows did not change. The review close-out added two `69` rows at W32 with a
  negative imm32 (`imull $-0x12345, 4(%r12), %ecx`, without and with signed overflow).
  - The ordinary cases cover `imul r,[m]` and `imul r,[m],imm` (6B and 69) at 64 and 32 bits,
    with and without signed overflow, and `mul`/`imul1 [m]` at 64 and 32 bits. They also cover
    `cmovcc r,[m]` taken and skipped for six condition codes at 64 and 32 bits (a skipped 32-bit
    `cmov` clears the upper half), `movsx r32 ← [m8]/[m16]` at the sign boundary, and
    `movzx r64 ← [m8]/[m16]`. They use base+disp, base+index and rsp-based operands.
  - Six fault cases have an unmapped source or one that crosses the end of the heap page:
    `cmove` taken and skipped at 64 bits, `cmove` skipped at 32 bits, `imul`, `mul` and `movsx`.
    In each the CPU raises SIGSEGV, the model faults and Kraken's step is not total (class agree).
    This settles the fault question for skipped `cmov`: the CPU, the model and Kraken all read
    the source when the condition is false, and a faulting source makes all three fail.
- `test/hw/s5/mulx/`: `EmitMulxM.lean`, `mulx_mem_hw.c`, `check_mulx_mem.py`, `ModelMulxM.lean`,
  `run.sh`, `run.out`. These are 216 `mulx hi, lo, [m]` cases:
  - 2 widths × 9 register pairs (including `hi = lo`) × 2 addressing forms (`[rsi + 8]`, and
    `[r12 + r9*8 - 8]` with SIB) × 6 value pairs. The data page is mapped at 0x7ffe00002000.
  - CPU = Kraken executed = the product restated in Python on all 216.
  - The model executed (data bytes included) = Kraken on all 216.
  - Both checks have a self-test. Reading the operand from the wrong offset makes every case whose
    expectation changes differ (150 of 150). Incrementing one data byte makes 142 of the model
    cases differ. The other 74 have rdx ≡ 0 mod 2^w (54) or `hi = lo` with an unchanged high half
    (20).
  - `RunCases` uses `Enc.enc`, which does not encode `mulx`, hence the separate runner. It is
    `test/hw/vex/vex_gpr_hw.c` plus a data page.
- `test/hw/s5/vpaddd/` (pass 2, before the proofs): `EmitVpadddM.lean`, `check_vpaddd_mem.py`,
  `run.sh`, `run.out`, with E15's runner `test/hw/sse/mem/sse_mem_hw.c` unchanged. These are 324
  `vpaddd x, v, [m]` cases:
  - 2 widths × destinations 3 and 9 (VEX.R) × first sources 5, 12 and the destination itself
    (`v = x`, added at the review close-out) × E15's 9 addressing forms × offsets 0, 4 and 8
    from a 64-byte aligned buffer.
  - CPU = Kraken executed = the model executed = the lane-wise 32-bit sum restated in Python on
    all 324, with the bits above the width cleared.
  - Self-test: restating the effect with a load 4 bytes further on fails all 324.

**Witnesses (§2.3 (4) and (5)).**
- `Ext/MemSrc.lean` contains:
  - `memSrc_le_ext`, by `ext_embed`;
  - `progIn_ext_of_memSrc`;
  - `memSrcProg`, one directive per pass-1 form of `S_memSrc` (12 of its 14 forms; `ImulRMI64/32`
    run in `Ext/ImulRmiWitness.lean`), with scales 2, 4 and 8, `r8`-`r15`
    destinations, and the condition true and false;
  - `memSrcProg_classified`;
  - `memSrcB_rejects`, which rejects 14 neighbours: `imul r,[m],imm` rip-relative, at W16 and at
    address size 32, base-less, rip-relative, address size 32, W16, `movzx r32`, and the register
    forms. Pass 2 replaced its two `imul r,[m],imm` entries (now in the batch) with the three
    `imul r,[m],imm` neighbours.
- `Ext/MemSrcWitness.lean`: `memSrc_run` is a Kraken `step1C` run through all 12 directives of
  `memSrcProg`. Each directive loads its operand from a 16-byte data memory at 0x600000.
  - The run is valid for every choice of the undefined flags of `mul`/`imul`. `cmovne` is taken
    and `cmove` is skipped; the skipped one still clears rcx's upper half.
  - `headline_ext_memSrc_witness` applies `headline_ext` to the run. The expected registers were
    computed independently in Python and are checked by the kernel.
  - The 54 code bytes equal GNU `as` output (`memSrcImage_check`).
- `Ext/MulxMemWitness.lean`:
  - `extXS5B` (E15's `extXMB` or `mulxMemB`) is sound for `S_extX`.
  - `mulxMemB_cases` accepts both widths and rejects address size 32, rip-relative, base-less and
    `vpaddd [m]` (the last is in `S_extX` since pass 2, accepted by `extXS5VB`, not `extXS5B`).
  - `mulxMem_run` runs both `mulx` memory forms, and `headline_extX_mulxMem_witness` applies
    `headline_extX` to it.
- `Ext/ImulRmiWitness.lean` (pass 2): `imulRmiProg`, four directives (`6B` and `69` at W64 and
  W32, with an index and `r9`/`r10` destinations), classified by `memSrcB`; `imulRmi_run` loads
  each operand from `msMem`, and `headline_ext_imulRmi_witness` applies `headline_ext`. The
  expected registers were computed in Python; r10 also matches the CPU.
- `Ext/VpadddMemWitness.lean` (pass 2):
  - `extXS5VB` (`extXS5B` or `vpadddMemB`) is sound for `S_extX`.
  - `vpadddMemB_cases` accepts both widths and rejects address size 32, rip-relative and
    base-less.
  - `vpm_run` runs `vpaddd ymm1, ymm2, [rsi]` and `vpaddd xmm9, xmm2, [rsi + r8*8 + 8]` on E15's
    32-byte `mem32`, and `headline_extX_vpm_witness` applies `headline_extX` to it.

Every new public theorem is in `test/headline/Axioms.lean`, and each reports
`[propext, Classical.choice, Quot.sound]` or less. The two witnesses are also instantiated at
Sail's `trivialChoiceSource`, as are pass 2's two. The private helper lemmas (`ms_*`, `im_*`,
`mx_*`, `vpm_*`: step, next, canonical and post lemmas of the witness runs) cannot be named there;
the audit covers them through the witness theorems that use them.

**Not done.** None of the 18 cells named for S5. Pass 1 left `imul r,[m],imm` and
`vpaddd [m]` (4 cells) undone; pass 2 landed both.

**New issues.** None. No disagreement was found between the CPU, Kraken and the model on any S5
vector (58 + 216 + 324).

## Stage S6 as landed (`S_narrowShift`, `S_narrowCarry`, `S_narrowMul`, `S_narrowImul`)

**Scope.** S6 was planned as the narrow register cells of the §1.7 residue: narrow shifts,
`adc`/`sbb`, `mul`/`imul`, `shld`/`shrd` W16, `movsx`/`movzx`, `mov`, `cmovcc`, `bt` and `lea`
at W8/W16, and `push`/`pop` W16 (recorded only). Every cell was swept on hardware first. S6
landed 24 of the 40 provable cells, as four batches appended to `S_A` in this order:

| set | cells | subsection |
|---|---|---|
| `S_narrowShift` | 10: `sar` W8/W16 imm and cl, `shl`/`shr` W16 imm, `shl`/`shr` W8/W16 cl | `S_narrowShift` below |
| `S_narrowCarry` | 8: `adc`/`sbb` W8/W16 r,r and r,imm | `S_narrowCarry` below |
| `S_narrowMul` | 4: one-operand `mul`/`imul` W8/W16 | `S_narrowMul` below |
| `S_narrowImul` | 2: `imul` W16 r,r and r,r,imm | `S_narrowImul` below |

The other 16 provable cells (and the 2 recorded-only `push`/`pop` cells) agree on hardware as
well; they are listed under "Not done" below. Each batch's witness file follows E8's and E11's
pattern: one program with every form of the batch (classified, laid out, its bytes checked), and
`headline_ext` applied to concrete one-step Kraken runs of two of its forms, not to one run
through the whole program.

### `S_narrowShift` (narrow shifts, 10 cells)

**The set.** `KR/Sim/Forms/NarrowShift.lean` defines `S_narrowShift` (a `def`). It is the
disjunction of ten form predicates (`KR/Sim/Forms/NarrowShift/Forms.lean`). Each predicate takes
every address-size tag, every count expression of its kind, and every register below:

| predicate | instruction | §1.7 cell |
|---|---|---|
| `SarI8`, `SarCL8` | `sar r8, imm8` / `sar r8, cl` | `sar` W8 imm, cl |
| `SarI16`, `SarCL16` | `sar r16, imm8` / `sar r16, cl` | `sar` W16 imm, cl |
| `ShlI16`, `ShrI16` | `shl`/`shr r16, imm8` | `shl`/`shr` W16 imm |
| `ShlCL8`, `ShrCL8` | `shl`/`shr r8, cl` | `shl`/`shr` W8 cl |
| `ShlCL16`, `ShrCL16` | `shl`/`shr r16, cl` | `shl`/`shr` W16 cl |

- *Registers.* `r8` is `.low d .W8`, that is `al`..`dil` and `r8b`..`r15b`. The high-byte
  registers `ah`..`bh` are not admitted, because the decode lemmas reused from E7
  (`rot8_imm_start`) cover low-byte registers only. `r16` is `.low d .W16`, every 16-bit
  register.
- *Counts.* Every count is admitted, with no side condition. The masked count is
  `count & 31`, as Kraken's `interpMasked` and the model's `countmask` compute it for 8- and
  16-bit operands. The simulations split it into four classes:
  - 0;
  - 1;
  - 2 up to the width;
  - at or above the width, up to 31.
- *Classes at or above the width, and undefined flags.* The model's `sar_spec_8/16` sets CF to
  the sign bit there, and Kraken's `(a.sshiftRight (n-1)).getLsbD 0` is the same bit
  (`sshiftRight_pred_lsb_big`). For `shl`/`shr` at W16 from count 16 on:
  - both sides leave CF, AF and OF undefined;
  - both sides write PF, ZF and SF from the zero result.

  Kraken's undefined flags are quantified universally (AF always; OF for every count except 1;
  CF as above). The simulation instantiates them with the model's draws (`sim_wur_gpr`), so no
  undefined value is fixed by a side condition.
- *Monotonicity.* `S_narrowShift` is appended to `S_A`, and `instrSim_narrowShift` to
  `instrSim_A`.
- *The 8-bit `shl`/`shr` immediate forms.* These are stage C2's `ShlI8`/`ShrI8` (in `S_xmss`)
  and were already proved. The `cl` forms at W8 reuse C2's `shl8_sim`/`shr8_sim` through
  `shiftSpecX_eq`.

**Files.**
- `KR/Model/Forms/NarrowShift/Grp2.lean`: the model run of the `cl` forms:
  - `D2 /k` at W8, built on `dispatch_D2_raw`;
  - `66 D3 /k` at W16;
  - in both, the count `cl & 31` and the low byte or word merged into the register.
- `KR/Model/Forms/NarrowShift/Spec.lean`: `sar_spec_8/16`, `sal_shl_spec_16` and
  `shr_spec_16`, evaluated per count class (`sar8_spec_zero` … `shr16_spec_big`). The flag word
  is `shiftFlagsW`, or `pzsFlags16` from the width on.
- `KR/Sim/Forms/NarrowShift/Start.lean`: the encoder bytes of the `cl` forms (`enc_shift8_cl`,
  `enc_shift16_cl`) and the decode-to-run steps (`shift8_cl_start`, `shift16_cl_start`). The
  immediate forms use E7's `rot8_imm_start`/`rot16_imm_start` unchanged.
- `KR/Sim/Forms/NarrowShift/Kraken.lean`: Kraken's successor per count class
  (`sar8_eff_{zero,one,ge2}`, `sar16_eff_*`, `shl16_eff_{zero,one,mid,big}`, `shr16_eff_*`).
- `KR/Sim/Forms/NarrowShift/Sim.lean`: `sar8_sim`, `sar16_sim`, `shl16_sim`, `shr16_sim`, with
  the count abstract, so one simulation serves the immediate and the `cl` forms.
- `Forms.lean` (the ten `instrSim_*`), `Classify.lean` (the Boolean classifier `narrowShiftB`)
  and `Sound.lean` (`narrowShiftB_sound`).
- `KR/Ext/NarrowShift.lean`:
  - `narrowShift_le_ext` (by `ext_embed`);
  - `narrowShiftProg`, one instruction per form, checked by the classifier;
  - `narrowShiftB_rejects`: `ah`, `bh`, a memory destination, W32, `shl`/`shr r8, imm8` and two
    rotates.
- `KR/Ext/NarrowShiftWitness.lean` (§2.3 (4)):
  - the program at 0x401000; `narrowShiftImage_check` holds by `decide +kernel`, and the 33
    bytes are GNU `as` output for the same ten lines;
  - `headline_ext` applied to one Kraken step of `sar sil, cl` with `cl` = 3
    (`headline_ext_sarCl8_witness`);
  - `headline_ext` applied to one Kraken step of `shr si, 17`, a count above the width
    (`headline_ext_shr16_witness`).

The encoder is unchanged, so no G-enc rows were added.

**Hardware.** `test/hw/s6/`:
- `gen.py` writes `cases.tsv`, 6,779 one-instruction cases over every cell in the S6 brief.
- `run.sh` runs `RunCases.lean` in shards, the ptrace runner and `hw.py compare`, then
  `summarize.py`.
- `run.out` holds the result and `cmp.jsonl.gz` the rows.

The ten proved cells have 4,221 vectors:

| cell | vectors |
|---|---|
| `sar` W8 imm | 420 |
| `sar` W8 cl | 431 |
| `shl`/`shr` W8 cl | 431 each |
| `sar`/`shl`/`shr` W16 imm | 414 each |
| `sar`/`shl`/`shr` W16 cl | 422 each |

The vectors cover:
- every count byte 0..63 (masked to 0..31), plus 0x80, 0xA1 and 0xFF as an imm8 and in `cl`;
- six operand values;
- CF, ZF, SF and OF all clear or all set before the operation (PF and AF as drawn by the
  harness);
- `sil`, `r9b`, `si` and `r9w`;
- `cl` and `cx` as the destination of their own count;
- `ah` and `ch` (not admitted; they agree as well).

All 4,221 agree among the model, Kraken and the CPU (an AMD EPYC 9254), with undefined flags
masked.

§1.7's shift row says "Narrow `sar`/`shl`/`shr` (14)", but the cells it lists add up to 10
(4 + 2 + 4). The 10 are what S6 proved.

### `S_narrowCarry` (narrow `adc`/`sbb`, 8 cells)

**The set.** `KR/Sim/Forms/NarrowCarry.lean` defines `S_narrowCarry i := ∃ p : COp × Width,
Narrow p.2 ∧ (NarrowCRR p.1 p.2 i ∨ NarrowCRI p.1 p.2 i)`, appended to `S_A` after
`S_narrowShift`. `COp` is `adc | sbb` and `Narrow w` is `w = W8 ∨ w = W16`, so the set has
exactly these 8 cells:

| predicate | instruction | §1.7 cell |
|---|---|---|
| `NarrowCRR .adc w` | `adc r8, r8` / `adc r16, r16` | `adc` W8, W16 r,r |
| `NarrowCRR .sbb w` | `sbb r8, r8` / `sbb r16, r16` | `sbb` W8, W16 r,r |
| `NarrowCRI .adc w` | `adc r8, imm` / `adc r16, imm` | `adc` W8, W16 r,imm |
| `NarrowCRI .sbb w` | `sbb r8, imm` / `sbb r16, imm` | `sbb` W8, W16 r,imm |

- *Registers.* Every `Reg W8` (`al`..`r15b` and `ah ch dh bh`) and every `Reg W16`, as E8's
  `S_narrow`; the decode is E8's `rr_decode`/`ncorr_enc` and E11's `ri_decode`.
- *Immediates.* Every immediate the encoder accepts, in each of its three encodings
  (`enc_cop_ri`): the accumulator form (`14 ib`, `66 15 iw`, `1C ib`, `66 1D iw`), the general
  form (`80 /2|/3 ib`, `66 81 /2|/3 iw`) and at W16 the sign-extended byte (`66 83 /2|/3 ib`).
- *Flags.* Both operations define all six flags; nothing is undefined on either side, so no
  flag is quantified. The carry-in is rflags bit 0 on the model side (`cfIn`) and Kraken's
  `status.cf`, tied by `R` (`cfIn_eq`).
- No side condition: the predicates are the bare syntax.

**Files.**
- `KR/Model/Forms/NarrowCarry/Spec.lean`: the 8- and 16-bit twins of the size-4 lemmas of
  `Model/Forms/AluCarry/Spec.lean`, ending in `adc1_run`, `sbb1_run`, `adc2_run`, `sbb2_run`
  (`gpr_arith_logic_spec 1|2 2|6` on zero-extended operands is `adcRes`/`sbbRes` with
  `adcFlags`/`sbbFlags`, no undefined flag).
- `KR/Model/Forms/NarrowCarry/Dispatch.lean`: the opcode dispatch of `10 11 18 19` (E-G),
  `12 13 1A 1B` (G-E) and `14 15 1C 1D` (accumulator), which E8's and E11's lists leave out.
- `KR/Sim/Forms/NarrowCarry/RR.lean`: `COp`; Kraken's step `crr_instrEffect` (`cNext`, by
  `Iff.rfl`); `kres_eq` and `kst_flags` (Kraken's result and status are the model's); the
  encoder shape `enc_cop_rr`; `cop_spec`; the common end `c_finish`; `instrSim_crr`.
- `KR/Sim/Forms/NarrowCarry/RI.lean`: `cri_instrEffect`, `enc_cop_ri`, the group-1 and
  accumulator dispatch facts, `instrSim_cri`, following E11's `instrSim_ri`.
- `NarrowCarry.lean` (the set, `instrSim_narrowCarry`), `Classify.lean` (`narrowCarryB`),
  `Sound.lean` (`narrowCarryB_sound`).
- `KR/Ext/NarrowCarry.lean`: `narrowCarry_le_ext`, `narrowCarryProg` (one instruction per cell
  and per immediate encoding, 9 in all), `narrowCarryB_rejects` (memory operands, W32, `adcx`,
  `add`).
- `KR/Ext/NarrowCarryWitness.lean`: the program at 0x401000 (`narrowCarryImage_check` by
  `decide +kernel`); `headline_ext` applied to one Kraken step of `adc ah, bh` with CF = 1
  (`headline_ext_adcHigh_witness`) and of `sbb r10w, -2` with CF = 1
  (`headline_ext_sbbShort_witness`).

The encoder is unchanged, so no G-enc rows were added.

**Hardware.** The first pass's sweep already covers the 8 cells: 792 vectors (`adc8rr` 62,
`adc8ri` 80, `adc16rr` 54, `adc16ri` 200, and the same for `sbb`), all `agree` in
`test/hw/s6/run.out`. They cover CF = 0 and 1 before the operation, the carry and borrow edges
(0, 0x7f/0x7fff, 0x80/0x8000, 0xff/0xffff, nibble carries), `ah`/`bh`, `sil`/`dil`, `r9b`/`r10b`,
`r9w`/`r10w`, source = destination, and immediates 0, 1, 0x7f, 0x80, 0xff (and at W16 0xff80,
0xffff, 0x7fff, 0x8000, 0x1234) on `al`/`ax` (accumulator), `bx`, `si`, `r9w`, `ah`, `bl`.

That sweep runs the encoder's default hint only, so it executes the E-G opcodes `10 11 18 19`
and, on `al`/`ax`, only the accumulator forms. The proofs cover every hint. `test/hw/s6/hint/`
runs the `swap`, `noAcc` and `imm := .long` encodings of the proved cells, through
`RunCases.lean` with `HW_HINT`: 224 vectors under `swap` (the G-E opcodes `12 13 1A 1B`, with
`ah`/`bh`, `sil`/`dil`, REX registers and both CF values), 260 under `noAcc` (`80`, `66 81` and
`66 83` on `al`/`ax`) and 530 under `immLong` (`imm := .long`: 78 shifts by 1 as `C0`/`C1 /k 01`
for `sar` W8/W16 and `shl`/`shr` W16 imm, plus counts 0 and 3; 320 `adc`/`sbb` W16 with a
byte-fitting immediate as `66 [REX] 81 /2|/3 iw`, or `66 15`/`66 1D iw` on `ax`; 84 `imul` W16
r,r,imm with a byte-fitting immediate as `66 [REX] 69 /r iw`). `run.out` tallies the opcode
bytes actually run, recomputable from the committed `codes.tsv.gz` with `tally.py`; all 1,014
agree. The remaining `Enc.Hint` fields (`disp`, `rel`, `repFirst`, `nops`) select no encoding of
a register-only cell of S6.

### `S_narrowMul` (one-operand `mul`/`imul`, 4 cells)

**The set.** `KR/Sim/Forms/NarrowMul.lean` defines `S_narrowMul i := ∃ o : MOp, NarrowMul o .W8 i
∨ NarrowMul o .W16 i`, appended to `S_A` after `S_narrowCarry`. `MOp` is `mul | imul` (Kraken's
`.mul` and `.imul1`) and `NarrowMul o w i := ∃ aw (d : Reg w), i = .regular aw w (o.mk (.reg d))`,
so the set has exactly these 4 cells:

| predicate | instruction | §1.7 cell |
|---|---|---|
| `NarrowMul .mul .W8` | `mul r8` (`ax := al * r8`) | `mul` W8 |
| `NarrowMul .imul .W8` | `imul r8` (signed) | `imul` W8 one-operand |
| `NarrowMul .mul .W16` | `mul r16` (`dx:ax := ax * r16`) | `mul` W16 |
| `NarrowMul .imul .W16` | `imul r16` (signed) | `imul` W16 one-operand |

- *Registers.* Every `Reg W8` as the source, `ah`..`bh` included (`mul ah` reads the high half of
  the implicit operand), and every `Reg W16`, `dx` included (`imul dx` reads `dx` before writing
  it). Kraken reads the source before any write, and so does the model.
- *Writes.* At width 8 both sides write the 16-bit product to `ax` (the model's
  `write_rgfi_size 2 0`, Kraken's `setReg (.low .rax .W16)`); at width 16 the low half to `ax`,
  then the high half to `dx`. Bits 16..63 of `rax`/`rdx` are kept on both sides (`NCorr.write`,
  `set2_narrow`).
- *Flags.* CF = OF = "the product does not fit" (`mul`: the high half is nonzero; `imul`: the
  sign-extended low half differs from the product). SF, ZF, AF and PF are undefined on both sides:
  Kraken quantifies them universally, the model draws them (`undef_flg`), and the simulation
  instantiates Kraken's four with the model's draws, as E2's `instrSim_mul64` does. No side
  condition.

**Files.**
- `KR/Model/Forms/NarrowMul/Exec.lean`: `mul_spec 1|2` and `imul_spec 1|2` in closed form
  (`mul_spec_1_eq` …, `imulHi16`); the flag tail over any register file (`nflags_tail`,
  `nmul_if_tail`); the handlers after decode, `nmul8_exec_run`, `nimul8_exec_run`,
  `nmul16_exec_run`, `nimul16_exec_run`, with the register reads and writes as hypotheses.
- `KR/Sim/Forms/NarrowMul/Kraken.lean`: `MOp`, `NarrowMul`, Kraken's step per width and operation
  (`mul8_instrEffect` …, by `Iff.rfl`), and the bridges from Kraken's integer forms to the model's
  (`krNMulRes8`, `krNMulCf8`, `krNMulHi16`, `krNImulLo16` …).
- `KR/Sim/Forms/NarrowMul/Sim.lean`: the encoder shape `enc_mop` (E8's `unaryOp`, opcode
  `F6`/`F7`, `/4` or `/5`); `mul_size`, `disp_mul`, `disp_imul`; `instrSim_nmul8`,
  `instrSim_nmul16`, decoded with E8's `ur_decode` and closed with `sim_gpr_flags_rip` and E2's
  `sim_gpr2_flags_rip`.
- `NarrowMul.lean` (the set, `instrSim_narrowMul`), `Classify.lean` (`narrowMulB`), `Sound.lean`
  (`narrowMulB_sound`).
- `KR/Ext/NarrowMul.lean`: `narrowMul_le_ext`, `narrowMulProg` (5 instructions: one per cell and
  `imul dx`), `narrowMulB_rejects` (memory source, W32/W64, `mulx`, two-operand `imul`, `neg`).
- `KR/Ext/NarrowMulWitness.lean`: the program at 0x401000 (`narrowMulImage_check` by
  `decide +kernel`; GNU `as` emits the same 15 bytes); `headline_ext` applied to one Kraken step of
  `mul ah` with al = 0xff, ah = 0x10 (CF = 1; `headline_ext_mulHigh_witness`) and of `imul dx`
  with ax = -1, dx = 2 (ax = 0xfffe, dx = 0xffff, CF = 0; `headline_ext_imulDx_witness`).

The encoder is unchanged, so no G-enc rows were added.

**Hardware.** The first pass's sweep covers the 4 cells with 216 vectors (`mul18`, `imul18`,
`mul116`, `imul116`, 54 each), all `agree` in `test/hw/s6/run.out`, with SF, ZF, AF and PF masked
as undefined. They cover products at the edges (0, 1, max·max, sign·sign, overflow by one) and the
sources `bl`, `ch`, `sil`, `r9b`, `al` itself and `ah`, and at width 16 `bx`, `cx`, `si`, `r9w`,
`ax` itself and `dx`.

### `S_narrowImul` (two- and three-operand `imul` W16, 2 cells)

**The set.** `KR/Sim/Forms/NarrowImul.lean` defines `S_narrowImul i := ImulRR16 i ∨ ImulRI16 i`,
appended to `S_A` after `S_narrowMul`:

| predicate | instruction | §1.7 cell |
|---|---|---|
| `ImulRR16` | `imul r16, r16` (`66 [REX] 0F AF /r`) | `imul` W16 r,r |
| `ImulRI16` | `imul r16, r16, imm` and `imul r16, imm` (`66 [REX] 6B /r ib`, `66 [REX] 69 /r iw`) | `imul` W16 r,r,imm |

- *Operands.* `ImulRR16 i := ∃ aw (d r : Reg .W16), i = .regular aw .W16 (.imul none (.reg d)
  (.regOrMem (.reg r)))`. `ImulRI16` takes `od = some (.reg d)` (three operands) or `od = none`
  with `d = r` (Kraken's two-operand spelling, destination = source), as round 1's `ImulRI32`.
  Every 16-bit register, every immediate the encoder accepts (the byte form for values that are
  the sign extension of their low byte modulo `2^16`, otherwise the word). Register sources only.
- *Result.* Both sides write the low 16 bits of the product to the destination and keep bits
  16..63 (`NCorr.write`, `set_narrow`). The model computes `rm * reg` (`imul_spec 2`), Kraken
  `reg * rm`; `BitVec.mul_comm` and `Int.mul_comm` close the gap.
- *Flags.* CF = OF = "the signed product does not fit in 16 bits" on both sides
  (`imul_spec_2_eq`); SF, ZF, AF and PF are undefined on both, and the model's four draws
  instantiate Kraken's universally quantified flags. No side condition.

**Files.**
- `KR/Model/Forms/NarrowImul/Exec.lean`: `nimul_rm16_exec_run` (`x86_imul_op_en_rm` after the
  two-byte decode) and `nimul_rmi16_exec_run` (`x86_imul_op_en_rmi`), with the register reads,
  the immediate read and the destination write as hypotheses, as `NarrowMul`'s handlers.
- `KR/Sim/Forms/NarrowImul/Decode.lean`: the predicates; Kraken's steps
  (`imulRR16_instrEffect`, `imulRI16_instrEffect`); the encoder shapes `enc_imul16_rr`,
  `enc_imul16_ri` (every hint); `decode_66_0f` (`66 [REX] 0F op ModRM` up to
  `two_byte_opcode_execute`, with the operand-size prefix in the prefix vector; E10's
  `decode_sse` does not expose it); `rri_decode` (E8's `rr_decode` with an immediate tail).
- `KR/Sim/Forms/NarrowImul/Sim.lean`: `instrSim_imulRR16`, `instrSim_imulRI16`. The model's
  immediate is Kraken's `immK` modulo `2^16` by E11's `imm_short` (`6B`) and `imm_full` (`69`).
- `NarrowImul.lean` (the set, `instrSim_narrowImul`), `Classify.lean` (`narrowImulB`),
  `Sound.lean` (`narrowImulB_sound`).
- `KR/Ext/NarrowImul.lean`: `narrowImul_le_ext`, `narrowImulProg` (6 instructions: both cells,
  with and without REX, `6B` and `69`, the two-operand spelling with -2 and with 0xff80),
  `narrowImulB_rejects` (memory operands, W8/W32/W64, one-operand `imul`).
- `KR/Ext/NarrowImulWitness.lean`: the program at 0x401000 (`narrowImulImage_check` by
  `decide +kernel`; GNU `as --64` emits the same 27 bytes for the six lines); `headline_ext`
  applied to one Kraken step of `imul ax, bx` with ax = bx = 0x100 (ax = 0, CF = 1;
  `headline_ext_imulRR_witness`) and of `imul si, r8w, 0x1234` with r8w = 2 (si = 0x2468, CF = 0;
  `headline_ext_imulRI_witness`).

The encoder is unchanged, so no G-enc rows were added.

**Hardware.** The first pass's sweep covers the 2 cells with 176 vectors (`imul16rr` 36,
`imul16rri` 140), all `agree` in `test/hw/s6/run.out`, SF ZF AF PF masked. `imul16rr`: the
16-bit product edge pairs of `MP[16]` on `ax, bx`, `r9w, r10w` and `si, si`, with CF, ZF, SF
and OF all clear or all set before. `imul16rri`: sources 0, 1, 0x7fff, 0x8000, 0xffff, 0x100,
0xff times immediates 3, -1, 127, -128 (byte form) and 300, -300, 32767, -32768 (word form) and
0, on `ax, bx` and `bx, bx` (destination = source, the bytes of the two-operand spelling), and
`r9w, r10w` for 3 and -300.

### The whole sweep, the count, and what is not done

The whole sweep is 6,779 vectors: 6,387 agree, and 392 are `shld`/`shrd` W16 at a masked count
above 16. Kraken's result there is a word-valued `undefined`, which `hw.py` compares against a
sample of its leaves only: for 260 of the 392 no sampled leaf matched the CPU (`KRAKEN WRONG` in
`hw.py`'s terms), for the other 132 one did. `summarize.py` lists all 392 as `kraken-undefined`:
they are not disagreements, but they are not defined agreement either, and the cells are not
proved. The 472 `shld`/`shrd` rows at masked counts 0..16 agree. No model or Kraken defect was
found, so no I-6x issue was opened.

**Not done** (no blocker found on hardware; each cell needs its own model run and Kraken
effect; the `adc`/`sbb`, one-operand `mul`/`imul` and 16-bit `imul` rows of the first pass's
list landed as `S_narrowCarry`, `S_narrowMul` and `S_narrowImul`, above):

| cells | count | estimate |
|---|---|---|
| `shld`/`shrd` W16 imm and cl | 4 | about 1 day. For counts above 16, the model's `undef_read` result must be matched with Kraken's undefined word |
| `movsx` r16←r8; `movzx` r16←r8, r64←r8, r64←r16 | 4 | about half a day |
| `mov` W8/W16 r,r and r,imm | 4 | about half a day |
| `mov` W8/W16 r,[m] loads (optional in the brief) | not swept | not started: no vectors were generated for them |
| `cmovcc` W16 | 1 | about half a day |
| `bt` W16 reg and imm | 2 | about half a day, reusing E11's `bt` |
| `lea r16` | 1 | about half a day |
| `push`/`pop` W16 | 2 | recorded only, as the brief asks |

Round 3 did every row of this table: `shld`/`shrd` W16 in stage T4, the others in stage T3
([EXTEND-3.md](EXTEND-3.md)).

Counted as §1.7 counts, S6 landed 24 of the 40 cells in its brief that were to be proved (42
with the two recorded-only `push`/`pop` cells): the 10 shift cells, the 8 `adc`/`sbb` cells, the
4 one-operand `mul`/`imul` cells and the 2 two- and three-operand `imul` W16 cells. The list is
the `cell` column of `test/hw/s6/run.out`, minus `push16` and `pop16`.

## Stage S7 as landed (`S_addrAny`: rip-relative, base-less, address size 32)

EXTEND-ABC §1.7 "Addressing modes" lists as mode residue (b) the rip-relative and (c) the
base-less variants of the proved memory cells, and as a separate axis the address-size-32
variants of the memory cells outside B-3. Stage S7 builds one address bridge for every
address-size-64 operand and one for every encodable address-size-32 operand, and restates the
proved memory forms over them as new predicates in two new batches, `S_addrAny` (appended to
`S_A`) and `S_addrAnyX` (appended to `S_C`). Existing predicates are unchanged; the one existing
statement that changed is the guard `Ext.not_extX_upstream_ops` (narrowed in review round 1, see
there). The section was written pass by pass; the state at the end of the stage is:

- *`S_addrAny`* (90 disjuncts, `Sim/Forms/AddrAny.lean`): the 39 scalar address-size-64 cells and
  the 12 bit counts (`tzcnt`/`lzcnt`/`popcnt`/`bsr` at 64, 32, 16 bits) at every address-size-64
  operand (`mA : AddrExpr`: base register, rip-relative, absolute, index-only), and the 39 scalar
  cells at address size 32 with a base register or none (`…AAny`, base `Option Reg64`, never
  rip). The 21 base-register address-size-32 predicates of passes 1 and 3 (`Movsx8M64A` …
  `ImulRMI32A`) are proved but not disjuncts: each is contained in the `…AAny` predicate of its
  cell (review round 1).
- *`S_addrAnyX`* (10 disjuncts, 20 cells, `Sim/Forms/AddrAnyX.lean`): the SSE, VEX and `mulx`
  memory cells under `Enc.encX` at every address-size-64 operand.
- *New (cell, mode) variants*: at address size 64, (39 + 12 + 20) cells × {rip-relative,
  base-less} = 142, of which 139 are new (`MovLoadRip`, `LeaRip`, `CallGot` existed); at address
  size 32, 21 new cells with a base register (with or without an index) and 39 cells × base-less
  = 39 more variants. `test/hw/s7/modes.out` (`python3 -I test/hw/s7/modes.py`): 57 of 57
  address-size-64 cells with an any-mode predicate in a batch, 39 of 39 address-size-32 cells with
  a base-register-or-none predicate, "S_addrAny disjuncts: 90; S_addrAnyX disjuncts: 10".
- *Hardware*: `test/hw/s7/run.out` 468 vectors, 461 agree, 7 the `ret` after a `jmp [m]` that
  pushed nothing (I-1 class); `test/hw/s7/vec/run.out` 200 cases, 170 agree, 30 `gp-I9`.
- *Witnesses through the headlines*: `headline_ext_addrAny_witness` (rip-relative load,
  index-only, absolute, address size 32 with a base, rip-relative `cmp m8, imm8` with the
  immediate after the displacement, base-less index-only load at address size 32, rip-relative
  `tzcnt`) and `headline_extX_addrAnyX_witness` (three `mulx`, a rip-relative `movdqu`, whose
  loaded xmm2 value is in the conclusion).
- *Not done*: the 20 `Enc.encX` cells at address size 32; the 12 bit counts at address size 32
  (kept out by the narrowed guard); eip-relative operands (no Kraken encoding).

The pass-1 bullets below describe pass 1 as it was (figures marked "pass 1" were superseded by
the later passes and by review round 1).

- *The bridge* (`KR/Sim/Lib/AddrAny.lean`, `KR/Model/Lib/AddrAny.lean`). Kraken's operand is
  `AddrExpr = ⟨base : Option RegOrRip, idx, disp⟩`; `krAddrAny regs A p` is its
  `AddrExpr.interp` at address size 64, zero-extended (`krAddrAny_reg` is `krAddrIx`; the rip
  base reads `p.upper`, the end of the instruction; no base reads 0). The encoder's `memMod .W64`
  emits three shapes, which `GShape` names: a base register (the old `AShape`), rip-relative
  (ModRM mod 00, r/m 101, disp32; refused with an index), and no base (ModRM r/m 100, SIB
  base 101, disp32, the SIB index `sibN ix`: 100 for none, else the index register with REX.X for
  r8-r15; an `rsp` index is refused). The encoder never emits ModRM 00/101 for an absolute
  address, which is rip-relative in 64-bit mode. `enc_gshape` (and `enc_gshape_imm`,
  `Sim/Lib/AddrAnyImm.lean`, for the forms that choose between a short and a long immediate)
  is `enc_ashape_ix` for every operand: `AOk A` (the encodable operands), the REX bits
  `ixX A.idx`/`baseB A`, the tail, and `GShape`. `operand_any` is `operand_ix` for every operand:
  `OpAtG` is `OpAt` without its no-rip clause and with the effective address for any count `k`
  of bytes after the displacement, provided `k` is the tail's length. On the model side,
  `effaddr_rip_k_run` computes the rip-relative address as `pc + (L + 4 + k) + disp`, the end of
  the instruction when `k` is the immediate length, and `effaddr_nobase_run` the SIB-without-base
  address `idx << scale + disp32` (index 0 for SIB index 100 without REX.X). The instruction length
  used by Kraken (`Host.layout.instrSize`, the encoder's length) is the decoded length
  (`bs.length = P.length + 1 + s + n + T.length` in `OpAtG`), so the two ends agree.
- *Forms* (`KR/Sim/Forms/AddrAny/`). Each `…Any` predicate is its form's predicate with
  `⟨some (.reg b), ix, e⟩` replaced by `mA`, and each proof is the form's proof with
  `enc_ashape_ix`/`operand_ix`/`cshape_split` replaced by `enc_gshape`/`operand_any`/
  `gshape_split` (the `hea M` argument gains `0#3 … rfl`). The forms with an immediate after the
  displacement (`mov [m], imm` ×4, `xor`/`cmp [m8], imm8`, `imul r, [m], imm` ×2) need the model
  run at the immediate length: `Model/Lib/AddrAnyImm.lean` restates `movmi8/16/32/64_exec_run`
  and `alu_ei_mem8_exec_run` without `hnr` and with the effective address at `bits_of_int K 3`
  (`_k` versions, same proof scripts minus the `effaddr_imm_irrel` rewrite), and
  `operand_mem_run_k`. The 64-bit `mov` load/store, `lea r64`, `xor`/`adc`/`sbb r64, [m]`
  had older proofs through `memOperand` (base only); `Model/Lib/AddrAnyPf.lean` restates E5's
  `mov67_load64_exec_run`, `mov67_store64_exec_run`, `lea67_64_exec_run` and
  `alu67_ge_mem_run` at `adr = 0`, `p4 = false` (as S2's `MemIx/Run.lean` did for the 32-bit
  ones), and `AddrAny/Mem64.lean` proves the six forms in the `MemIx` pattern. Files: `Mem64`
  (`MovLoad64Any`, `MovStore64Any`, `Lea64Any`, `XorRM64Any`, `AdcRM64Any`, `SbbRM64Any`),
  `Mov32Xor` (`MovLoad32Any`, `MovStore32Any`, `XorMR64Any`), `MovStore` (`MovStore8Any`,
  `MovStore16Any`), `MovMI` (`MovMI64Any` … `MovMI8Any`), `Lea32` (`Lea32Any`), `Movzx`
  (`Movzx8MAny`, `Movzx16MAny`), `Movx` (`Movsx8M32Any`, `Movsx16M32Any`, `Movzx8M64Any`,
  `Movzx16M64Any`), `Movsx` (`Movsx8M64Any`, `Movsx16M64Any`, `Movsxd64MAny`), `AluMI8`
  (`XorMI8Any`, `CmpMI8Any`), `Cmov` (`CmovM64Any`, `CmovM32Any`), `Imul` (`ImulRM64Any`,
  `ImulRM32Any`), `ImulRmi` (`ImulRMI64Any`, `ImulRMI32Any`), `Mul` (`MulM64Any`, `MulM32Any`,
  `Imul1M64Any`, `Imul1M32Any`), `Jmp` (`JmpMemAny`, `CallMemAny`): 39 cells. `BitCount`
  (`TzcntRM64Any` … `BsrRM16Any`, 12 cells) is proved but not in the batch (I-70) (pass 1; in
  the batch since review round 1).
- *Operands the encoder refuses.* The predicates admit every `AddrExpr`, also a rip base with an
  index and an `rsp` index, which `memMod` refuses. `enc_gshape` derives `AOk A` from the
  encoding, so those instructions are covered only through `Encodable`, as the `rsp` index is in
  S2's `MemIx` forms.
- *Address size 32.* `AddrAny/Movsx32A.lean`: `Movsx8M64A`, `Movsx16M64A`, `Movsx8M32A`,
  `Movsx16M32A` (`67 [REX] 0F BE/BF /r`, base register with an optional index), the E5 bridge
  (`enc_ashape_ix32`, `opAt_p4`, `krAddrIx32_eq`, `decode_two32`; the effective address at
  `p4 = true`, truncated to 32 bits and zero-extended, as Kraken's `AddrExpr.interp` at
  `aw = .W32`), and `movsx67_exec_run` (`Model/Lib/AddrAny32.lean`, E4's `movsx_exec_run` at
  `adr = 67`, `p4 = true`). Kraken's encoder refuses a rip base at address size 32 (`memMod .W32`),
  so eip-relative operands have no encoding; base-less operands at address size 32 were not done
  in pass 1 (done in pass 4).
- *Batch.* `KR/Sim/Forms/AddrAny.lean`: `S_addrAny` (a `def`; pass 1: 43 disjuncts, the 39
  `…Any` forms and the 4 `…A` forms; at the end of the stage 90, see above) and `instrSim_addrAny` by `instrSim_or`. Appended to `S_A`
  (`KR/Ext/Set.lean`) and `instrSim_A` (`KR/HeadlineExt.lean`), one line each, plus imports.
  Classifier `addrAnyB` (`AddrAny/Classify.lean`, imports only Kraken) and `addrAnyB_sound`
  (`AddrAny/Sound.lean`); `KR/Ext/AddrAny.lean` proves `addrAny_le_ext` (by `ext_embed`) and
  `progIn_ext_of_addrAny`, checks one instruction of each form (pass 1: 43; now 111, the 90
  forms and the 21 subsumed `…A` ones, operands cycling through rip-relative, absolute,
  index-only, base+index and base+disp; `addrAnyProg_encodes`: every one has an encoding) and
  rejects neighbours (now 13: rip-relative operands at address size 32, address size 16,
  `cmov r16`, `xor m64, imm`, the bit counts at address size 32 and at 8 bits, `btc`).
- *I-70 (pass 1; closed in review round 1, see there): the bit counts stay out.*
  `Ext.not_extX_upstream_ops` (`KR/Ext/UpstreamOps.lean`, stage
  S1) states that no `tzcnt`/`lzcnt`/`popcnt`/`bsr` with a memory operand without a base
  register, or at address size 32, is in `S_extX`. Adding the 12 bit-count `…Any` forms to
  `S_A` makes that statement false (the first full build failed in `extX_not_upstreamOp`), and
  the statement must stay byte-identical, so they are not in the batch. Their `instrSim_…Any`
  theorems are proved and checked in `test/headline/Axioms.lean`. Admitting them is a statement
  change to `UpstreamOps.lean` (narrowing its guard as each stage of round 2 did), for the
  merge. `issues/70-bitcount-anymode-upstream-ops/README.md`.
- *Witness.* `KR/Ext/AddrAnyWitness.lean` (pass 1; two more directives in review round 1):
  `aaProg`, four loads: `mov rax, [rip + 0x1feff9]`
  (rip-relative, reads 0x600000 = 0x401007 + 0x1feff9), `mov rbx, [rcx*8 + 0x10]`
  (index-only), `mov edx, [0x600004]` (absolute), `movsx rsi, byte [edi + 3]` (address size 32,
  rdi = 0xffffffff00600000, reads 0x600003). `aaImage.check` by `decide +kernel` (28 bytes, equal
  to GNU `as` 2.42 output); `aa_run` is a Kraken run through the four from `startAA`, no step
  `False`; `headline_ext_addrAny_witness` applies `headline_ext`, and `test/headline/Axioms.lean`
  instantiates it with the trivial choice source.
- *Hardware* (pass 1; the final totals are above). `test/hw/s7/` (`gen.py` writes `cases.tsv`;
  `run.sh WORKDIR > run.out`, `cmp.jsonl.gz`): 283 one-instruction vectors, every scalar memory form of the stage (55 forms
  of `gen.py`, which counts `cmov` taken and not taken separately and the `imul r, [m], imm`
  immediates at 8 and 32 bits) at five operands: `F@GOTPCREL(%rip)` (rip-relative, the GOT slot
  at 0x600000; with an immediate after the displacement for the `mov`/`xor`/`cmp`/`imul`
  immediate forms), `0x600000` (absolute), `0x10(,%rcx,1)`, `-0x8(,%r13,8)` and
  `0x7f0(,%r12,2)` (index-only, the last two with REX.X, `r12` being index field 100 with REX.X),
  and the four `movsx` forms at address size 32 with `0x3(%edi)` and `-0x4(%esi,%r8d,4)` (upper
  halves of the base and index set, to show the truncation). `run.out`: 287 vectors (the 283
  cases and a second step, the `ret` at the target `F`, for the rip-relative and absolute `jmp`
  and `call` cases), 285 agree; the 2 others are that `ret` after `jmp [rip + F@GOTPCREL]` and
  after `jmp [0x600000]`, where nothing was pushed: the CPU and the model fault (SIGSEGV), Kraken
  returns (the I-1 class of earlier stages; `ret` is not an S7 form). The 8 address-size-32 vectors and every rip-relative and base-less vector agree.
- *Count* (pass 1; the final count is above) (as §1.7 counts: cell × mode; `python3 -I test/hw/s7/modes.py > test/hw/s7/modes.out`
  from the repository root lists every single-body memory predicate with its mode and address
  size, and the address-size-64 cells with and without an any-mode predicate in `S_addrAny`).
  At address size 64: 39 cells × {rip-relative, base-less} = 78 (cell, mode) variants proved in
  `S_ext`, of which 75 are new (the rip-relative `mov r64, [m]`, `lea r64` and `call [m]` were
  proved before as `MovLoadRip`, `LeaRip`, `CallGot`). At address size 32: 4 new cells (`movsx`
  r64/r32 ← m8/m16, base register with an optional index).
- *Not done* (estimates by analogy with this stage's files):

| what | count | estimate |
|---|---|---|
| ~~bit counts rip-relative/base-less (proved, not admitted, I-70)~~ | 12 cells × 2 modes | admitted in review round 1 (guard narrowed) |
| ~~SSE/VEX memory forms and `mulx`, rip-relative and base-less~~ | 20 cells × 2 modes | done in pass 2 (below) |
| ~~address size 32, the other memory cells outside B-3~~ (the count 47 here was wrong: 18 of the 39 cells are B-3 cells; outside B-3 there were 39 − 18 − 4 = 17 scalar cells, plus the 12 bit counts and the 20 `Enc.encX` cells) | 17 cells | done in pass 3 (below); the bit counts stay out (I-70); the 20 `encX` cells are open |
| ~~address size 32, base-less operands~~; eip-relative operands (B-3 and the four `movsx` forms) | base-less: 39 cells (all address-size-32 scalar cells after pass 3); eip-relative: no encoding | base-less done in pass 4 (below); eip-relative stays out (`memMod .W32` refuses a `rip` base) |

### How to extend a memory form to all modes

For a form whose proof uses `enc_ashape_ix` and `operand_ix` (S2, S5, S1 memory sources, and the
read-modify-write forms of stage S4 when they land), the recipe that produced every file of
`KR/Sim/Forms/AddrAny/` is:

1. Copy the predicate and its `instrEffect` lemma with `⟨some (.reg b), ix, e⟩` (or `memR b ix
   e`) replaced by a variable `mA : AddrExpr`, and `krAddrIx X b ix e` by `krAddrAny X mA`
   (the `instrEffect` lemma stays `Iff.rfl`).
2. In the proof: `enc_ashape_ix` → `enc_gshape` (`enc_ashape_imm` → `enc_gshape_imm`),
   `change AShape … b ix e T bs` → `change GShape … mA T bs`, `operand_ix hm hrip hsh` →
   `operand_any hm hrip (by rw [hpc]; rfl) hsh` (drop `hnr` from the destructuring),
   `cshape_split` → `gshape_split`, and `hea M (by …)` → `hea M 0#3 (by …) rfl`.
3. If the model run takes `hnr` (the forms with an immediate after the displacement), use or
   write a `_k` twin of the run lemma without `hnr` and with the effective address at
   `bits_of_int K 3` (`Model/Lib/AddrAnyImm.lean`; delete the `effaddr_imm_irrel` rewrite), and
   pass `hea M (bits_of_int K 3) (by …) (by rw [hTl]; rfl)` with `hTl : T.length = K`. If the
   run lemma fixes the prefix vector (`pfOf op _`) or reads the operand through `memOperand`,
   use the `pf` version (`Model/Lib/AddrAnyPf.lean`, `MemIx/Run.lean`) or write one from the
   E5 `…67…` lemma by `adr = 0x67` → `0`, `p4 = true` → `false`.
4. Append the predicate to `S_addrAny` (or the stage's own batch) and its `instrSim` theorem to
   the `instrSim_or` chain; regenerate the classifier and soundness (`addrAnyB`, `addrAnyB_sound`).
5. Check `KR/Ext/UpstreamOps.lean` and any `¬ S_ext…` statement for the new forms (I-70).

`test/hw/s7/tools/whole.py` did steps 1-2 mechanically, and `test/hw/s7/tools/gen_batch.py`
regenerates `Sim/Forms/AddrAny.lean`, `Classify.lean` and `Sound.lean` (step 4) from the form
files (run from the repository root; it reproduces the committed files); S4's
read-modify-write forms use `operand_ix` with one address for the load and the store, so the
same substitution applies to both uses.

### Pass 2: the SSE, VEX and `mulx` memory forms at every address-size-64 operand

The 20 `Enc.encX` memory cells the table above left open are proved over any address-size-64
operand `mA : AddrExpr` and admitted to `S_extX`, so each gains its rip-relative and base-less
variants (20 cells × 2 modes = 40 new (cell, mode) variants):

| file (`Sim/Forms/AddrAny/`) | predicates | cells |
|---|---|---|
| `SseMove.lean` | `SseMovLoadAny`, `SseMovStoreAny` | `movups`/`movaps`/`movdqu`/`movdqa` load and store (8) |
| `VexMove.lean` | `VexMovLoadAny`, `VexMovStoreAny` | `vmovups`/`vmovdqu` xmm and ymm loads, xmm stores (6) |
| `SseArith.lean` | `SsePadddMAny`, `SsePshufdMAny` | `paddd`, `pshufd` (2) |
| `Vpaddd.lean` | `VpadddMXAny`, `VpadddMYAny` | `vpaddd` xmm, ymm (2) |
| `Mulx.lean` | `MulxM64Any`, `MulxM32Any` | `mulx` W64, W32 (2) |

- *Encoder bridge* (`AddrAny/EncX.lean`): `enc_sseMemAny` and `enc_vexMemAny` give the `GShape`
  of every `Enc.sseForms` / `Enc.vexForms` encoding at any operand; for VEX the prefix carries
  `ixX A.idx` and `baseB A` (inverted in the prefix), so an index-only operand with an r8-r15
  index takes the three-byte `c4` prefix (`addrAnyXProg` has one). The model side is pass 1's
  `operand_any` unchanged; `pshufd_mem_run_k` (`Model/Lib/AddrAnySse.lean`) is `pshufd_mem_run`
  with the immediate counted in the effective address (`1#3`), so that a rip-relative `pshufd`
  addresses from the end of the instruction.
- *Set*: the batch `S_addrAnyX` (`Sim/Forms/AddrAnyX.lean`) is appended to `S_C` (the `S_extX`
  disjunction whose forms are proved under `Enc.encX`; `S_sse` itself is unchanged), with
  `instrSim_addrAnyX` appended to `instrSim_C`. Classifier `addrAnyXB`, sound by
  `addrAnyXB_sound`; `Ext/AddrAnyX.lean` checks a 20-instruction program cycling through
  rip-relative, absolute, index-only (r12) and base+index operands, and that the ymm stores
  (I-7), address size 32, `vmovaps`/`vmovdqa` (upstream operations) and `mulx` W16 are rejected.
  `extX_not_upstreamOp` and `not_extX_ymm_store` still hold unchanged.
- *Witness*: `headline_extX_addrAnyX_witness` (`Ext/AddrAnyXWitness.lean`): `mulx` with a
  rip-relative, an index-only and an absolute operand through `headline_extX`; the 29 bytes are
  checked by kernel evaluation and equal GNU `as` output.
- *Hardware* (`test/hw/s7/vec/`, before the proofs): `EmitVec.lean` emits the 20 forms × 5
  operands (rip-relative, absolute, and three index-only: `rcx*8`, `r9*1` and `r12*2`, the last
  two with REX.X / VEX.X, `r12*2` with the SIB index field 100) × 2 buffer offsets (0, 4) = 200 cases with Kraken's and the model's result;
  `sse_any_hw.c` runs them at the same addresses (code at 0x401000, data at 0x10000).
  `run.out`: 170 agree (CPU = Kraken = model; the 120 moves also against a restated effect),
  30 `gp-I9` (the legacy aligned `movaps`/`movdqa` load and store, `paddd`, `pshufd` at offset 4:
  the CPU raises #GP, Kraken refuses the step, the model does not check alignment, I-9), 0 fail;
  the self-test (moves checked 4 bytes further on) fails all 120 moves.
- *Count*: `modes.out` now lists 45 of the 57 address-size-64 single-body memory cells with an
  any-mode predicate in `S_addrAny` or `S_addrAnyX`; the 12 without are the bit counts (I-70;
  admitted in review round 1, 57 of 57 since).

### Pass 3: the scalar memory cells at address size 32

The 17 scalar memory cells of `S_addrAny` that had no address-size-32 form (outside B-3 and the
four `movsx` of pass 1) are proved at address size 32 (`.regular .W32 …`, encoded `67 [REX] op
/r`, a base register with an optional index, every register, displacement, immediate and hint)
and appended to `S_addrAny` (60 disjuncts at the end of pass 3). Kraken reads at `krAddrIx32` (the address-size-64
address truncated to 32 bits and zero-extended, its `AddrExpr.interp` at `.W32`); the model at the
effective address at `p4 = true` (E5's `opAt_p4`, `krAddrIx32_eq`). With these, each of the 39
scalar address-size-64 cells of `S_addrAny` also has its address-size-32 variant (18 from B-3, 4
from pass 1, 17 here); `test/hw/s7/modes.out` lists 39 address-size-32 cells.

| file (`Sim/Forms/AddrAny/`) | predicates | model runs |
|---|---|---|
| `MemSrc32A.lean` | `Movzx8M64A`, `Movzx16M64A`, `CmovM64A`, `CmovM32A`, `ImulRM64A`, `ImulRM32A`, `MulM64A`, `MulM32A`, `Imul1M64A`, `Imul1M32A` | `Model/Lib/AddrAny32Src.lean`: the nine `MemSrc/Exec.lean` handlers with `adr = 67`, `select_segment_register_pf67`, the operand read at `p4 = true` (`OperandRead67`) |
| `AluCarry32A.lean` | `AdcRM64A`, `SbbRM64A` | E5's `alu67_ge_mem_run` (as `XorRM64A`) |
| `Misc32A.lean` | `Movsxd64MA`, `JmpMemA`, `CallMemA` | `Model/Lib/AddrAny32Misc.lean`: `movsxd67_exec_run`, `jmp_ff67_exec_run`, `call_ff67_exec_run_pf` |
| `ImulRmi32A.lean` | `ImulRMI64A`, `ImulRMI32A` | `Model/Lib/AddrAny32Imm.lean`: `imul_rmi64/32_67_exec_run`, `operand_mem67_run_nib`; encoder `enc_ashape_imm32` (`enc_ashape_imm` at `memMod .W32`, through `ff_ashape32`) |

- *Proofs*: each is the address-size-64 proof of the form (`…Any`, or S5's `ImulRMI64`) with the
  E5 bridge in place of the any-operand one: `enc_ashape_ix32` for `enc_gshape`, `opAt_p4
  (operand_ix …)` and `rw [← krAddrIx32_eq] at hea` for `operand_any`, `cshape_split` for
  `gshape_split`, `decode_one32`/`decode_two32` for `decode_one`/`decode_two` (one more prefix
  byte: `M = rx.length + 3 + sN` for one-byte opcodes, `+ 4` for `0F xx`), `pfA_…` for `pfOf_…`,
  `operand_mem67_run` for `operand_mem_run`. `MemSrc32A.lean` and `Misc32A.lean` were generated
  by `test/hw/s7/tools/p3_mk32.py` from the `…Any` files; the model twins are the original scripts with
  the three substitutions. The base is never `rip` at address size 32 (`memMod .W32` refuses it),
  so the immediate's length does not enter the effective address of `imul r, [m], imm`.
- *Set*: `S_addrAny` gains 17 disjuncts at its end (the old disjunction is a prefix of the new
  one; the generator (now `test/hw/s7/tools/gen_batch.py`) reproduced the pass-1 files byte for byte before
  the additions). The classifier `addrAnyB` and `addrAnyB_sound` are regenerated (the soundness
  macro gains the five-witness case for `CmovM64A`/`ImulRMI64A`). `addrAnyProg` has one
  instruction of each of the 60 forms; `addrAnyB_rejects` no longer lists the address-size-32
  `movzx r64, [rbx]` (now admitted) but a base-less one, a rip-relative `mul` and a `cmov r16` at
  address size 32.
- *`extX_not_upstreamOp`* (`KR/Ext/UpstreamOps.lean`): its proof unfolds every predicate of
  `S_extX`; with 17 more it exceeded the default heartbeat budget, so the theorem now has
  `set_option maxHeartbeats 400000 in` (one inserted line; statement and proof unchanged; 25 s).
- *Hardware* (`test/hw/s7/`, before the proofs): `gen.py` runs the 17 cells (21 form rows, `cmov`
  taken and not taken, both `imul` immediates) at `a32b` and `a32i` (`(%edi)` for the 8-byte operands,
  `0x3(%edi)` otherwise, with `rdi = 0xffffffff00600000`; `-0x4(%esi,%r8d,4)` with `r8 =
  0xffffffff00000005`, `r9d` for the `imul` whose destination is `r8d`). `run.out`: 333 vectors
  (325 cases, 8 second-step `ret`s), 329 agree, 4 `KRAKEN WRONG`: the `ret` at `F` after `jmp [m]`
  (rip-relative, absolute and now the two address-size-32 `jmp`s), which pushed nothing (I-1 class,
  `ret` is not an S7 form). All 50 address-size-32 cases agree. `as_check.sh`: the encoder bytes of
  the 325 cases equal GNU `as` 2.42's (the 55 rip-relative ones with the relocated disp32 masked).
- *Count*: 17 new (cell, address size 32) variants, base register with or without an index.
- *Not done*: the 20 `Enc.encX` cells (SSE/VEX moves and arithmetic, `mulx`) at address size 32
  (about 1 day: an `encX` twin of `enc_ashape_ix32`, like pass 2's `enc_sseMemAny`/`enc_vexMemAny`,
  and `p4 = true` twins of the vector runs); base-less operands at address size 32 for all 39
  cells (about 1 day, as above); the 12 bit counts at address size 32 (I-70: `not_extX_upstream_ops`
  excludes them).

### Pass 4: base-less operands at address size 32

Every one of the 39 scalar address-size-32 cells of `S_addrAny` (the 18 B-3 cells and the 21 of
passes 1 and 3) is restated over a base register or no base (absolute `[disp32]`, index-only
`[x*s + disp32]`) at address size 32, and appended to `S_addrAny` (99 disjuncts at the end of
pass 4; 90 after review round 1, which dropped the 21 subsumed `…A` disjuncts). The operand of
the new predicates is `⟨Option.map RegOrRip.reg bo, ix, e⟩`: every base but `rip`, which has no
encoding at address size 32 (eip-relative; `memMod .W32` refuses it), so no instruction of the new
forms is covered only vacuously except through an `rsp` index (as in every `MemIx` form).

- *Bridge* (`Sim/Lib/AddrAny32.lean`): `dispA32 A v` is `A` with its displacement replaced by the
  literal of its address-size-32 value (`dispE v`, E5); `enc_gshape32`: under `memMod .W32` the
  bytes of every encodable operand are `67 ++ pre ++ REX ++ opc` followed by the address-64
  `GShape` of `dispA32 A` (base register: E5's `enc_ashape_ix32`; no base: ModRM 04, SIB with base
  field 101 (`sibN`), disp32 by `dispFits .W32 32`, `enc_one67`); `krAddrAny32_eq`: Kraken's
  `AddrExpr.interp` at `.W32` (`krAddrAny32`) is the address-64 address of `dispA32 A`, truncated to
  32 bits and zero-extended (for no base: the index read as its low 32 bits, signed, times the scale,
  plus the displacement, modulo 2^32); `operand_any32`: the operand facts in the shape of E5's
  `opAt_p4`, with the effective address at `p4 = true` equal to `krAddrAny32` (base register: E5's
  `opAt_p4 (operand_ix …)`; no base: `operand_none`, pass 1's base-less branch of `operand_any`
  at `k = 0` with the not-rip clause, then `effaddr_p4_run`). The immediate count does not enter the
  address at address size 32 (never rip-relative).
- *Forms* (`Sim/Forms/AddrAny/`): `B3Any32.lean` (`MovLoad64AAny`, `MovLoad32AAny`,
  `MovStore{64,32,16,8}AAny`, `Lea{64,32}AAny`, `XorRM64AAny`, `XorMR64AAny`, `Movzx{8,16}MAAny`),
  `ImmAny32.lean` (`MovMI{64,32,16,8}AAny`, `XorMI8AAny`, `CmpMI8AAny`), `S7Any32.lean` (the 19 forms
  of `Movsx32A`, `MemSrc32A`, `AluCarry32A`, `Misc32A` as `…AAny`), `ImulRmiAny32.lean`
  (`ImulRMI{64,32}AAny`, with `enc_gshape_imm32`, the short/long immediate choice for every
  encodable operand). Each `instrEffect` lemma is the source's with `krAddrIx32 … b ix e` →
  `krAddrAny32 … mA` (still `Iff.rfl`); each proof is the source's with `enc_ashape_ix32` →
  `enc_gshape32`, `opAt_p4 (operand_ix …)` + `rw [← krAddrIx32_eq] at hea` → `operand_any32 … hnrip
  …`, `cshape_split` → `gshape_split` (generated by `test/hw/s7/tools/p4_any32.py`, then
  `p4_norip.py`, which states the predicate over `bo : Option Reg64` and generalises the operand
  back to `mA` at the start of the proof).
- *Set*: 39 disjuncts appended at the end of `S_addrAny` (old ⊆ new: a scratch proof outside
  the repository, kept with the stage's working files); the classifier has two arms per new form (`⟨none, _, _⟩`, `⟨some (.reg _), _, _⟩`), so
  it accepts exactly the predicate; `addrAnyProg` has one instruction of each of the 99 forms (the
  new ones cycling through `[0x600000]`, `[rbp*1 + 0x600010]`, `[r13*4 - 16]`);
  `addrAnyB_rejects` now lists the rip-relative `movsx`, `movzx r64`, `mul`, `mov r64` and `lea` at
  address size 32 and a base-less `mov` at address size 16 (the two base-less address-size-32
  entries of pass 3 are now admitted). `extX_not_upstreamOp` builds unchanged.
- *Hardware* (`test/hw/s7/`, committed before the proofs): `gen.py` runs every address-size-32 cell
  (43 form rows) at `a32n` (`{a32} 0x600000`: `RunCases.lean` gives an instruction text marked
  `{a32} ` address size 32, which the AT&T text cannot say for an operand without registers),
  `a32x` (`0x600010(,%ebp,1)` with `rbp = -0x10`: the 32-bit sum wraps past 2^32) and `a32xx`
  (`-0x10(,%r13d,4)` with `r13 = 0xffffffff00180004`: REX.X, upper half dropped). `run.out`: 468
  vectors, 461 agree, 7 `KRAKEN WRONG`: the second-step `ret` after `jmp [m]` (I-1 class, now also
  at `a32n`, `a32x`, `a32xx`); all 129 new cases agree. `as_check.out`: 453/454 equal GNU `as`; the
  one difference is `load32_a32n`, where `as` picks the `moffs` form `67 a1 disp32` for `addr32 mov
  0x600000, %eax` and Kraken's encoder `67 8b 04 25 disp32` (both decode to the same load; the
  encoder's bytes are the ones run on the CPU).
- *Count*: 39 new (cell, base-less, address size 32) variants (`modes.out`: "address-size-32 memory
  cells with a base-register-or-none (absolute, index-only) predicate in S_addrAny: 39 of 39").
- *Not done*: the 20 `Enc.encX` cells at address size 32 (unchanged estimate, about 1 day); the bit
  counts (I-70, admitted at address size 64 in review round 1; address size 32 open); eip-relative
  operands (no Kraken encoding). Done in round 3: the 20 `Enc.encX` cells by stage T2, the bit
  counts at address size 32 by stage T5 ([EXTEND-3.md](EXTEND-3.md)).

### How to extend a memory form to address size 32 with any operand

For a form proved at address size 32 with a base register (`enc_ashape_ix32`, `opAt_p4`,
`krAddrIx32_eq`, e.g. S4's read-modify-write forms once they have an address-size-32 version):
replace the operand by `⟨Option.map RegOrRip.reg bo, ix, e⟩` in the predicate and by `mA` in the
`instrEffect` lemma (`krAddrIx32 X b ix e` → `krAddrAny32 X mA`); in the proof, after `obtain ⟨…, bo,
ix, e, rfl⟩ := hS`, `generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *`, then
the three swaps above (`p4_any32.py` + `p4_norip.py` do it mechanically); a form whose encoder
lemma is specific (`enc_ashape_imm32`) needs its `GShape` twin (`enc_gshape_imm32`). For a
read-modify-write form, `operand_any32` gives the one address used for the load and the store.

### Review round 1

- *Bit counts admitted (I-70 closed).* The 12 `TzcntRM64Any` … `BsrRM16Any` (proved in pass 1,
  60 agreeing vectors at rip-relative, absolute and index-only operands) are appended to
  `S_addrAny`. The guard of stage S1 is narrowed as each stage of round 2 narrowed it for the
  forms it proved: `upstreamOpB` no longer flags a bit count at address size 64 with any memory
  operand (was: base register only), and the four bit-count conjuncts of
  `Ext.not_extX_upstream_ops` read `∀ d m, aw ≠ .W64 → ¬ S_extX (.regular aw w (.tzcnt d (.mem
  m)))` (was: `(aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → …`, which became false: a scratch proof
  `old_tzcnt_guard_false` (outside the repository, like the other scratch proofs named here)
  derives `False` from the old conjunct with the rip-relative `tzcnt`). The
  8-bit conjuncts and everything else are unchanged. `extX_not_upstreamOp` still needs
  `set_option maxHeartbeats 400000` (fails at 200000 with the 90-disjunct batch; 21 s at 400000).
- *Subsumed disjuncts dropped.* The 21 base-register address-size-32 predicates (`…A`, passes 1
  and 3) are no longer disjuncts of `S_addrAny` (90 instead of 99 + 12): each is contained in the
  `…AAny` predicate of its cell (take the base `some b`). Their files stay, as proof libraries of
  the `…AAny` forms, with their `instrSim` theorems audited. Old ⊆ new: a scratch proof
  `old_le_new` outside the repository (the pass-4 disjunction against the new one; no axioms).
- *Witnesses.* `aaProg` gains `cmp byte [rip + 0x1fefe0], 7` (a rip-relative operand followed by
  an immediate, cell `CmpMI8Any`, new at this stage) and `mov ebp, [edi*1 + 8]` (base-less,
  index-only, address size 32; rdi has its upper half set), 43 bytes equal to GNU `as`;
  `aaxProg` gains `movdqu xmm2, [rip + 0x1fefdb]` (a legacy SSE load through `enc_sseMemAny`).
  `addrAnyProg_encodes` checks by kernel evaluation that every instruction of the classifier
  test program encodes.
- *Generators* are committed in `test/hw/s7/tools/` (`gen_batch.py` writes the batch, the
  classifier and the soundness file; the others are the one-off transformations of passes 1-4,
  kept as the record of how the form files were made; files were touched by hand afterwards;
  they are not meant to be rerun in place, because they overwrite form files edited since).
  Run from `KrakenRefinement/` in a copy, `p3_mkcarry.py` reproduces `AluCarry32A.lean` up to
  the later line wrapping and docstring (review round 2).
- *`as_check`*: for the 55 rip-relative cases the masked disp32 is now checked separately: the
  runner's code address 0x401000 plus the instruction length plus the disp32 is the GOT slot
  0x600000 in all 55 (`as_check.out`).

### Review round 2

- *Witnesses.* `aaProg` gains a seventh directive, `tzcnt rax, [rip + 0x1fefcd]` (cell
  `TzcntRM64Any`; reads 0x0988078685f40302 at 0x600001 = 0x401034 + 0x1fefcd, rax becomes 1, for
  every choice of the undefined flags), so a bit count admitted in review round 1 has a Kraken
  step through `headline_ext` (52 bytes, equal to GNU `as`); the run ends at directive 7.
  `aaAt 5` now fixes the flags of the `cmp` (`aaFlags5`: 0xf4 - 7 = 0xed, PF, AF and SF set).
  `headline_extX_addrAnyX_witness` states the low 128 bits of xmm2 after the `movdqu`
  (`aaxXmm2`, `msBytes` little-endian). The base-less address-size-32 directive is written
  `mov ebp, [edi*1 + 8]` (GNU `as` assembles `[edi + 8]` to the base-register form `67 8b 6f
  08`).
- *Still without a Kraken step through a headline*: the store and read-modify-write forms and
  the aligned SSE moves (see review round 1); the other 11 bit counts rest on
  `addrAnyProg_classified`, `addrAnyProg_encodes` and the vectors.
- `test/hw/s7/tools/p3_mkcarry.py` reads `p3_carry_hdr.txt` from its own directory.

**Integration note (S4 and S7 merges).** The `maxHeartbeats 400000` that S7 passes 3 and 4 put on `extX_not_upstreamOp` was removed when S7 was merged on top of S4: the guard is now one lemma per batch (`KR/Ext/UpstreamOps/{Guard,A,BC}.lean`), and no heartbeat option is raised in those files.

## Round 2 summary

Written after every stage had merged (integration `cc65055`). The figures are taken from the
stage sections above; the stage sections are the record and are not changed here.

### Per stage

"Cells" are new cells in the EXTEND-ABC §1.7 sense (operation × width × operand kind, at address
size 64); cells that an earlier predicate already proved are not counted again. "Variants" are
new (cell, mode) variants of cells that were already proved: a further addressing mode at address
size 64, or address size 32.

| stage | batches (set) | cells | variants | witnesses through a headline | hardware vectors | new issues |
|---|---|---|---|---|---|---|
| S1 | `S_bitCount` (`S_A`), `S_bmi2` (`S_C`) | 32: `tzcnt lzcnt popcnt bsr` × W64/W32/W16 × `r,r`/`r,[m]` (24), `shlx sarx shrx rorx` × W64/W32 × `r,r` (8) | — | `headline_ext_tzcnt_witness`, `headline_ext_bitCountRun_witness`, `headline_extX_bmi2_witness` | 1,399 (`test/hw/s1/`: 359 + 1,040 BMI2) | none |
| S2 | `S_memIx` (`S_A`) | 0 | 7 (base+index at address size 64, residue (a)) | `headline_ext_memIx_witness` | 35 (`s2/`) | none |
| S3 | `S_bts`, `S_bts16` (`S_A`) | 12: `bts btc` × W64/W32/W16 × register/immediate offset | — | `headline_ext_btsRax_witness`, `headline_ext_btcR11_witness`, `headline_ext_bts16Ax_witness` | 58 (`s3/`) | none; I-8 resolved by the lean-sail bump |
| S4 | `S_rmwAlu`, `S_rmwCarry`, `S_rmwUnary`, `S_rmwShift`, `S_rmwShiftN` (`S_A`) | 162: binary ALU memory 76, `adc`/`sbb` memory 22, unary memory 16, shifts and rotates on memory at W32/W64 28 and at W8/W16 20 | — | `headline_ext_addMem_witness`, `headline_ext_adcMem_witness`, `headline_ext_negMem_witness`, `headline_ext_shlMem_witness`, `headline_ext_rolMem_witness`, and six one-step runs in `KR/Ext/RmwKindsWitness.lean` | 1,532 (`s4/`) | none |
| S4b | `S_rmwShxd` (`S_A`) | 8: `shld shrd [m], r` × W32/W64 × `imm8`/`cl` | — | `headline_ext_shxdMem_witness` | 432 (`s4b/`) | none |
| S5 | `S_memSrc` (`S_A`), `S_mulxMem`, `S_vpadddMem` (`S_C`) | 18 memory-source cells | — | `headline_ext_memSrc_witness`, `headline_ext_imulRmi_witness`, `headline_extX_mulxMem_witness`, `headline_extX_vpm_witness` | 598 (`s5/` 58, `s5/mulx/` 216, `s5/vpaddd/` 324) | none |
| S6 | `S_narrowShift`, `S_narrowCarry`, `S_narrowMul`, `S_narrowImul` (`S_A`) | 24: narrow shifts 10, `adc`/`sbb` 8, one-operand `mul`/`imul` 4, `imul` W16 2 | — | two per batch: `…_sarCl8_…`, `…_shr16_…`, `…_adcHigh_…`, `…_sbbShort_…`, `…_mulHigh_…`, `…_imulDx_…`, `…_imulRR_…`, `…_imulRI_…` (`headline_ext_…_witness`) | 7,793 (`s6/` 6,779, `s6/hint/` 1,014) | none |
| S7 | `S_addrAny` (`S_A`, 90 disjuncts), `S_addrAnyX` (`S_C`, 10 disjuncts) | 0 | 199: at address size 64, 139 rip-relative and base-less variants of 71 cells (39 scalar, 12 bit counts, 20 `Enc.encX`; 142 less the 3 that existed); at address size 32, 21 cells with a base register (with or without an index) and 39 base-less variants | `headline_ext_addrAny_witness`, `headline_extX_addrAnyX_witness` | 668 (`s7/` 468, `s7/vec/` 200) | I-70 (a set-design conflict, closed) |

How the cell counts can be checked: S1 `grep -c '^def .*R[RM]\(64\|32\|16\) '
KR/Sim/Forms/BitCount/*.lean` (8 + 4 + 12) and the `Shlx|Sarx|Shrx|Rorx` grep of its BMI2 part
(6 + 2); S3 the 12 predicates of `KR/Sim/Forms/Bts*`; S5 the three `sed` commands of its section
(14, 2, 2); S6 the 10 predicates of `S_narrowShift` and, for the other batches, their parameter
types (`COp` 2 × 2 widths × 2 kinds, `MOp` 2 × 2, 2); S4 and S4b the parameter types of their
batches (`BOp` 7, `COp` 2, `UOp` 4, `SOp` 7, widths, kinds) less the 6 cells proved before, as
their sections list them; S7 `test/hw/s7/modes.out`.

### Totals

- **Cells: 256 new** (S1 32, S3 12, S4 162, S4b 8, S5 18, S6 24). By origin:
  - 8 are the planned forms round 1 left unproved: the 4 `bts` forms of A-8 (S3) and
    `vpaddd`/`mulx` with a memory source (S5). All 216 planned forms of EXTEND-ABC are now
    proved.
  - 210 are residue cells of EXTEND-ABC §1.7: `bts` W16 2 (S3), the memory-operand family 170
    (S4, S4b), memory-source cells 14 (S5), narrow register cells 24 (S6). Of the 269 residue
    cells, 59 remain (below).
  - 38 belong to operations that only upstream Kraken has, outside the §1.7 form space: the
    32 of S1 and the 6 `btc` cells of S3.
- **(cell, mode) variants: 206 new.** At address size 64: 7 base+index (S2) and 139
  rip-relative or base-less (S7). This closes the whole mode residue of EXTEND-ABC §1.7 (94
  variants: (a) 7 by S2, (b) and (c) 87 by S7) and adds the rip-relative and base-less variants of
  the 14 scalar memory cells of S5 and the 12 bit-count memory cells of S1 (52). At address size
  32: 60 (S7): 21 cells that had no address-size-32 form, with a base register, and the
  base-less form of all 39 scalar address-size-32 cells.
- **Hardware vectors: 12,515** in round 2 (1,399 + 35 + 58 + 1,532 + 432 + 598 + 7,793 + 668),
  each run on the CPU, through Kraken and through the model. Together with round 1's 3,786 the
  extension directories of `test/hw/` hold 16,301. The vectors that do not agree are all of
  known kinds and none is on a proved cell:
  - S4: 96 `-out` vectors of narrow rotates above the count bound, cells excluded for I-6 (90
    MODEL WRONG, 6 agree by coincidence);
  - S6: 392 `shld`/`shrd` W16 vectors at a masked count above 16, where Kraken's result is
    `undefined` (`kraken-undefined`; the cells are not proved);
  - S7: 7 KRAKEN WRONG, each the second-step `ret` after a `jmp [m]` that pushed nothing (`ret`
    is not an S7 form). The CPU stops with SIGSEGV, `si_code` 128 and address 0 (a #GP, as for a
    non-canonical return address), the model faults, and Kraken returns: the I-1a class
    (`test/hw/s7/run.out`, cases `jmp_m_*`; 4 of them at pass 3, 7 after pass 4);
  - S7 pass 2: 30 `gp-I9` (aligned legacy SSE forms at a misaligned operand: CPU #GP, Kraken has
    no step, the model completes; I-9, no exclusion needed).
- **Statements.** No hypothesis was added to `RefinementFor`. The one existing statement that
  changed is the upstream-operation guard `Ext.not_extX_upstream_ops` (with the Boolean
  `upstreamOpB`), narrowed by S1, S3 and S7 to the forms that stay out. S3 moved the vendored
  lean-sail from v6 `c816ea7a` to `main` `e4745c82` (tag v10); no proof changed.
- **Assumption.** S1 introduced a CPU-feature assumption for `S_ext`/`S_extX`: BMI1, LZCNT,
  POPCNT and BMI2 for 26 of its forms, and for its 6 `bsr` forms that a zero source leaves the
  destination unchanged (Stage S1, "CPU-feature assumption"; DESIGN §3.8, §4.4). Whether to keep
  it is an open decision.

### New issues

No new model or Kraken defect was found in round 2.
- I-8 (`bts` in the model, lean-sail v6 `set_slice_int`) is resolved: S3 vendored lean-sail
  `main`, which contains the upstream fix `aa16711`; the three MODEL WRONG vectors of
  `test/hw/extmisc/` now agree, and `bts`/`btc` are proved (`issues/8-model-bts/`).
- I-70 (S7) was a conflict between S7's new bit-count forms and S1's guard, not a defect; closed
  in S7 review round 1 by narrowing the guard (`issues/70-bitcount-anymode-upstream-ops/`).
- The S7 KRAKEN WRONG vectors are the known I-1a class (above). The S4 MODEL WRONG vectors are
  the known I-6, now also shown for 8- and 16-bit rotates on memory and by `imm8` as well as
  `cl`. The S7 `gp-I9` vectors are the known I-9.

### Not done

From the stages' not-done lists, with their estimates where the stage gave one.

| item | cells or variants | stage | estimate, blocker |
|---|---|---|---|
| `xchg` r,r at W8-W64 | 4 cells | S1 | about one day; hardware vectors agree. **Done in round 3, stage T1** (`S_xchg`) |
| `xchg [m], r` | 4 cells | S1 | needs the read-modify-write library (now there, S4); whether the model's `x86_xchg` matches Kraken without a LOCK assumption was not examined; no estimate. **Done in round 3, stage T1** (`S_xchg`, every operand; no LOCK assumption needed) |
| `rorx shlx shrx sarx` with a memory source | 8 cells | S1 | about one day; `rorx` (map `0F3A`) needs a VEX memory decode; no memory hardware vectors yet. **Done in round 3, stage T2** (`S_vexA`; address size 32 in `S_addrAny32X`) |
| `vmovaps`, `vmovdqa` (xmm and ymm register-register, loads, xmm stores) | 10 cells | S1 | not started, no hardware vectors; no estimate. Their ymm stores (2) stay out for I-7. **Done in round 3, stage T2** (`S_vexA`, `S_addrAny32X`); the ymm stores stay out |
| `bts`/`btc` with a memory base (bit-string addressing), `btc` with a memory source | not counted | S3 | no estimate. **Round 3, stage T4:** `btc [m], imm8` done (`S_t4BtcM`); `btc [m], r` not done (I-110, I-111); `bts [m]` and `btc r, [m]` are not forms (no Kraken AST, no x86 encoding) |
| `shld`/`shrd` W16, register | 4 cells | S4b, S6 | about one day: for counts above 16 the model's `undef_read` result must be matched with Kraken's undefined word. **Done in round 3, stage T4** (`S_t4Shxd16`) |
| `shld`/`shrd` W16, memory | 4 cells | S4b | as above; no estimate. **Done in round 3, stage T4** (`S_t4Shxd16M`) |
| `movsx r16←r8`; `movzx r16←r8`, `r64←r8`, `r64←r16` | 4 cells | S6 | about half a day. **Done in round 3, stage T3** (`S_t3`) |
| `mov` W8/W16 r,r and r,imm | 4 cells | S6 | about half a day. **Done in round 3, stage T3** (`S_t3`) |
| `mov` W8/W16 r,[m] loads | 2 cells | S6 | not swept on hardware, not started. **Done in round 3, stage T3** (`S_t3`) |
| `cmovcc` W16 r,r | 1 cell | S6 | about half a day. **Done in round 3, stage T3** (`S_t3`) |
| `bt` W16, register and immediate offset | 2 cells | S6 | about half a day, reusing E11's `bt`. **Done in round 3, stage T3** (`S_t3`) |
| `lea r16` | 1 cell | S6 | about half a day. **Done in round 3, stage T3** (`S_t3`) |
| `push`/`pop` W16 | 2 cells | S6 | recorded only. **Done in round 3, stage T3** (`Push16`, `Pop16` in `S_t3`) |
| the 20 `Enc.encX` memory cells at address size 32 | 20 variants | S7 | about one day: an `encX` twin of `enc_ashape_ix32` and `p4 = true` twins of the vector runs. **Done in round 3, stage T2** (`S_addrAny32X`, base register or none) |
| the 12 bit-count memory cells at address size 32 | 12 variants (base register), 12 more base-less | S7 | the guard `not_extX_upstream_ops` states them out; no estimate. **Done in round 3, stage T5** (`S_bitCountAny32`; guard narrowed) |
| the read-modify-write cells of S4 and S4b at the other modes | 170 cells: rip-relative and base-less (340 variants) and address size 32 | S4, S4b, S7 | not restated over any addressing mode; S7's "How to extend a memory form to all modes" and "… to address size 32 with any operand" apply (one address for the load and the store); no estimate. **Done in round 3, stage T5** (`S_rmwAny`, `S_rmwAny32`: 340 + 340 variants) |
| eip-relative operands | — | S7 | not possible: Kraken's encoder has no rip base at address size 32 |
| a Kraken step through a headline for the store and read-modify-write forms and the aligned SSE moves at the new modes, and for 11 of the 12 bit counts there | — | S7 | they rest on the classifier tests, `addrAnyProg_encodes` and the vectors |

The §1.7 residue cells that remain, 59, by row (EXTEND-ABC §1.7): one-operand `mul`/`imul` on
memory at W8/W16 (4); 2/3-operand `imul` W16 with a memory source (2); 8- and 16-bit rotates by
`cl`, register and memory (16; I-6); `shld`/`shrd` W16 (8); `movsx` r16 (2); `movzx` r16 and
r64←r8/r16 (4); `mov` W8/W16 (6); `cmovcc` W16 (2); `setcc [m8]` (1); `push`/`pop` (8); `lea r16`
(1); `bt` W16 (2); `bswap r16` (1; Kraken `undefined`); the ymm stores (2; I-7). The rows of the
table above that are §1.7 cells are a subset of these. **Round 3** proved 34 of them (stage T3
20, stage T4 14: the `mul`/`imul` memory, `shld`/`shrd` W16, `movsx`/`movzx`, `mov` W8/W16,
`cmovcc` W16, `setcc [m8]`, `lea r16`, `bt` W16 rows and 2 of the 8 `push`/`pop` cells); 25
remain ([EXTEND-3.md](EXTEND-3.md), "Round 3 as integrated"). **Round 4** proved 24 more (stage
P1 the other 6 `push`/`pop` cells; stage P4 the 16 rotates by `cl` and the 2 ymm stores, after
fixing I-6 and I-7 in the pinned translator); `bswap r16` remains
([EXTEND-4.md](EXTEND-4.md), "Round 4 as integrated").
