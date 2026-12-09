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
