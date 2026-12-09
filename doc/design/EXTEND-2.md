# Extension round 2: stages as landed

Round 1 (groups A, B, C) is recorded in [EXTEND-ABC.md](EXTEND-ABC.md), whose §1.7 defines the
form space and how cells are counted, and whose §5.3 records each round-1 stage as landed. This
file holds the same record for the stages of round 2. Each stage has its own section.

## Stage S5 as landed (memory-source forms)

**Scope.** Memory-source forms: the source is a read-only memory operand, the destination is a
register. The operand is `[b + e]` or `[b + x*s + e]` (any scale) at address size 64. Kraken
computes its address with `krAddrIx`.

**Cells (14), counted as in EXTEND-ABC §1.7 (operation × width × operand kind).**

| §1.7 row | cells landed | predicate | batch / set |
|---|---|---|---|
| `movsx`/`movsxd` | `r32 ← [m8]`, `r32 ← [m16]` (2) | `Movsx8M32`, `Movsx16M32` | `S_memSrc` ⊆ `S_A` |
| `movzx` | `r64 ← [m8]`, `r64 ← [m16]` (2) | `Movzx8M64`, `Movzx16M64` | `S_memSrc` |
| `cmovcc` (A-16 row: `r,[m]`) | `r64,[m]`, `r32,[m]` (2), all 16 condition codes | `CmovM64`, `CmovM32` | `S_memSrc` |
| `mul imul1` | `[m]` at W64 and W32 for each (4) | `MulM64`, `MulM32`, `Imul1M64`, `Imul1M32` | `S_memSrc` |
| `imul` 2/3-operand | `r,[m]` at W64 and W32 (2) | `ImulRM64`, `ImulRM32` | `S_memSrc` |
| C-4 `mulx` | `r64,[m]`, `r32,[m]` (2) | `MulxM64`, `MulxM32` | `S_mulxMem` ⊆ `S_C` |

How the count was made. `S_memSrc` (`KR/Sim/Forms/MemSrc.lean`) is a disjunction of 12
predicates and `S_mulxMem` (`KR/Sim/Forms/MemSrc/Mulx.lean`) is a disjunction of 2. Each predicate
is one cell: one operation at one width with one operand kind, for every register, base, index,
scale, displacement and hint. The first command below prints 12, the second prints 2:

```
sed -n '/^def S_memSrc/,/^$/p' KrakenRefinement/Sim/Forms/MemSrc.lean | grep -o '[A-Za-z0-9]* i' | wc -l
sed -n '/^def S_mulxMem/p' KrakenRefinement/Sim/Forms/MemSrc/Mulx.lean | grep -o '[A-Za-z0-9]* i' | grep -v '^S_' | wc -l
```

`cmovcc` counts as one cell per width, as in EXTEND-ABC §1.7. The movzx `r64` destinations are
the four residue cells of the §1.7 `movzx` row. This stage lands the two memory ones; the two
register ones are not S5 forms.

**Where the sets grew.**
- `S_A` gained the disjunct `∨ Sim.MemSrc.S_memSrc i` (`KR/Ext/Set.lean`), and `instrSim_A` gained
  the arm `| exact Sim.MemSrc.instrSim_memSrc` (`KR/HeadlineExt.lean`).
- `S_C` gained the disjunct `∨ Sim.MemSrc.S_mulxMem i` (`KR/Ext/SetX.lean`), and `instrSim_C`
  gained the arm `| exact Sim.MemSrc.instrSim_mulxMem` (`KR/HeadlineExtX.lean`).
- Both are appends, and no statement changed. The appended `S_C` disjunct meant adding `true_or`
  to one proof, `extXMB_sound` in `KR/Ext/VexMemWitness.lean`, whose `simp only` names `S_C`'s
  disjuncts. Its statement did not change.
- The encoder did not change: `git diff a425b9d -- KrakenRefinement/Encoder` is empty. Every S5
  form already had an encoding:
  - `Enc.enc`: `movsxOp`/`movzxOp`, `withModRM … [0x0f, 0x40 + cc]`, `unaryOp` (`F7 /4`, `/5`),
    `imulOp` (`0F AF`);
  - `Enc.encX`: `mulxForms` through `rmMod`'s memory branch.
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
- `mulx64/32_exec_run` (`Model/Forms/MemSrc/Mulx.lean`).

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

**Kraken versus the model on `cmovcc`.** Kraken (`Sem:663-666`) reads the source and then writes
`if cc then src else dst` at the width; at W32 that zero-extends. The model's `x86_cmovcc` reads
the operand before testing the condition. Both therefore read memory when the condition is false,
and both fault when that read faults. The hardware does the same.

**Hardware vectors (before the proofs).**
- `test/hw/s5/`: `cases.tsv`, `run.sh`, `run.out`, `cmp.jsonl.gz`. There are 52 vectors through
  `RunCases.lean`, `runner.c` and `hw.py compare`, and all 52 agree.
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

**Witnesses (§2.3 (4) and (5)).**
- `Ext/MemSrc.lean` contains:
  - `memSrc_le_ext`, by `ext_embed`;
  - `progIn_ext_of_memSrc`;
  - `memSrcProg`, one directive per form of `S_memSrc`, with scales 2, 4 and 8, `r8`-`r15`
    destinations, and the condition true and false;
  - `memSrcProg_classified`;
  - `memSrcB_rejects`, which rejects 13 neighbours: `imul r,[m],imm`, base-less, rip-relative,
    address size 32, W16, `movzx r32`, and the register forms.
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
    `vpaddd [m]`.
  - `mulxMem_run` runs both `mulx` memory forms, and `headline_extX_mulxMem_witness` applies
    `headline_extX` to it.

Every new theorem is in `test/headline/Axioms.lean`, and each reports
`[propext, Classical.choice, Quot.sound]` or less. The two witnesses are also instantiated at
Sail's `trivialChoiceSource`.

**Not done (4 of the 18 cells named for S5), with what each needs.**
- **`imul r,[m],imm` at W64 and W32 (2 cells).**
  - The hardware vectors exist and agree (the `imul64rmi*`/`imul32rmi*` rows of `s5/cases.tsv`).
  - Blocker: the model's `x86_imul_op_en_rmi` passes `bits_of_int imm_size 3` (not `0#3`) as the
    operand read's immediate-length argument, so `OperandRead` does not fit. The rip-relative
    displacement adjustment depends on that argument; for a base-register operand it is inert.
  - Needed: a variant of `operand_mem_run` with that argument (the effective-address lemma
    `operand_ix` fixes it to `0#3`). After that come the E1 `immChoice` split of `ImulRI64` plus
    `tail_num`/`bytes_tail` for the immediate after the displacement (as `NarrowMem/AluMI8.lean`).
  - Estimate: one file of about 250 lines, half a day.
- **`vpaddd xmm/ymm, xmm/ymm, [m]` (2 cells).**
  - The encoder emits these forms (`avxForms`' `.mem` arm).
  - Needed:
    - the model's `x86_vpaddd` memory branch (`x86_operand_from_modr_m_and_sib_bytes` at 16 and 32
      bytes, `rme_size16`/`rme_size32` as in E15);
    - a front lemma like `mulxMem_front` for map 0F with vvvv = the first source;
    - E14's `simd_add_spec_fuel` induction, reused at the loaded value.
  - No hardware vectors yet. `test/hw/vex/run_padd.sh` covers the register forms only.
  - Estimate: about one day.

**New issues.** None. No disagreement was found between the CPU, Kraken and the model on any S5
vector (52 + 216).
