# Extension round 2: stages as landed

Round 1 (groups A, B, C) is recorded in [EXTEND-ABC.md](EXTEND-ABC.md), whose §1.7 defines the
form space and how cells are counted, and whose §5.3 records each round-1 stage as landed. This
file holds the same record for the stages of round 2. Each stage has its own section.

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
source.
