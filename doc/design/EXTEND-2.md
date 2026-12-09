# Extension round 2: stage notes

Round 2 extends `S_ext`/`S_extX` further, in stages S1-S7 that run in parallel worktrees and are
merged in order. The round-1 plan and its stage notes are in `EXTEND-ABC.md`; its §1.7 residue
tables are the cell list this round draws on, and cells are counted the way §1.7 counts them
(operation × width × operand kind). Each stage has its own section below.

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

Counted as §1.7 counts, S6 landed 24 of the 40 cells in its brief that were to be proved (42
with the two recorded-only `push`/`pop` cells): the 10 shift cells, the 8 `adc`/`sbb` cells, the
4 one-operand `mul`/`imul` cells and the 2 two- and three-operand `imul` W16 cells. The list is
the `cell` column of `test/hw/s6/run.out`, minus `push16` and `pop16`.
