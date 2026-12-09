# Extension round 2: the operations upstream Kraken added

Upstream Kraken (`scaraven/kraken@f714b538`) has operations the fork `kevaundray/kraken@6930e39c`
did not: `tzcnt`, `lzcnt`, `popcnt`, `bsr`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`,
`vmovaps` and `vmovdqa`. Until round 2 none of them was in an instruction set
(`KR/Ext/UpstreamOps.lean`). Round 2 adds forms of them in stages; each stage appends batches to
`S_A`/`S_B` (`KR/Ext/Set.lean`) or `S_C` (`KR/Ext/SetX.lean`) under the protocol of
`KR/Ext/Set.lean`, and narrows the guard in `UpstreamOps.lean` to the forms that stay out.

Cells are counted as in EXTEND-ABC §1.7: operation × width × operand kind, at address size 64.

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
  started: no hardware vectors yet. The ymm stores (2 cells) stay out for I-7.
- `btc` belongs to stage S3.

**Note for later stages: cost of the guard file.** `KR/Ext/UpstreamOps.lean` costs about 56 to
86 CPU-s and 2.3 GB after S1 (`/usr/bin/time lake env lean`, the higher figure on a loaded host),
most of it `extX_not_upstreamOp`, whose proof case-splits over every disjunct of `S_extX` and so
grows with each appended batch. A stage that appends batches and narrows the guard should
measure it; if it passes ~60 CPU-s by much, split the proof per group (`S_ext`, `S_sse`, `S_C`)
so that a new batch re-checks only its own group.
