# Extension round 2: stages as landed

One section per stage of round 2 (stages S1-S7), in the format of `EXTEND-ABC.md` §5.3. Each
stage writes only its own section.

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
