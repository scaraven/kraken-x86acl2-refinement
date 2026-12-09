# Extension round 2: stages as landed

One section per stage of extension round 2 (S1-S7). Cells are counted the way
`doc/design/EXTEND-ABC.md` §1.7 counts them: operation × width × operand kind, at address size 64;
for `test`, `r,[m]` and `[m],r` encode the same (`85 /r`, `84 /r`) and count once.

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
