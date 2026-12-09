# Extension round 2: stages as landed

One section per stage of extension round 2 (S1-S7). Cells are counted the way
`doc/design/EXTEND-ABC.md` §1.7 counts them: operation × width × operand kind, at address size 64;
for `test`, `r,[m]` and `[m],r` encode the same (`85 /r`, `84 /r`) and count once.

## Stage S4 as landed (read-modify-write: the ALU memory forms)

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
shapes (`8(%rdi)`, `3(%r12,%rbx,4)`, a displacement straddling a page boundary), 0 cases without
a vector. All 1436 vectors of admitted cells agree (CPU, Kraken, model); the 96 vectors of the
I-6 narrow rotates by `cl` with masked count above the width are tagged `-out` (90 MODEL WRONG,
6 agree by coincidence). Store and flag mutations are caught on every baseline-agree vector
(`mutate.out`).

**Witness** (`KR/Ext/RmwWitness.lean`): `rmwAluProg`, 22 instructions covering every
(operation, kind) and every immediate encoding, laid out at 0x401000 (`rmwAluImage_check`; the
bytes equal GNU `as` output); `headline_ext_addMem_witness` applies `headline_ext` to the run of
`add [rsi], eax` that loads 1 from 0x600000 and stores 6 there.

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

**Not done in S4** (EXTEND-ABC §1.7 residue still open):
- the 56 shift/rotate memory cells (48 after the I-6 exclusion of the 8 narrow rotates by `cl`);
- the 8 `shld`/`shrd` memory cells at W32/W64.
Hardware vectors for all of them are in `test/hw/s4/` and agree.
