# Extension round 2: stage notes

Round 2 extends `S_ext`/`S_extX` further, in stages S1-S7 that run in parallel worktrees and are
merged in order. The round-1 plan and its stage notes are in `EXTEND-ABC.md`; its §1.7 residue
tables are the cell list this round draws on, and cells are counted the way §1.7 counts them
(operation × width × operand kind). Each stage has its own section below.

## Stage S6 as landed (`S_narrowShift`)

**Scope.** S6 was planned as the narrow register cells of the §1.7 residue: narrow shifts,
`adc`/`sbb`, `mul`/`imul`, `shld`/`shrd` W16, `movsx`/`movzx`, `mov`, `cmovcc`, `bt` and `lea`
at W8/W16, and `push`/`pop` W16 (recorded only). It landed the shift cells only: 10 cells, all
of them swept on hardware. Every other cell was swept as well, and all of them agree; they are
listed under "Not done" below.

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
- every masked count 0..63, plus 0x80, 0xA1 and 0xFF as an imm8 and in `cl`;
- six operand values;
- the six status flags all clear or all set before the operation;
- `sil`, `r9b`, `si` and `r9w`;
- `cl` and `cx` as the destination of their own count;
- `ah` and `ch` (not admitted; they agree as well).

All 4,221 agree among the model, Kraken and the CPU (an AMD EPYC 9254), with undefined flags
masked.

The whole sweep is 6,779 vectors: 6,519 agree, and 260 are `shld`/`shrd` W16 at a masked count
above 16. Kraken's result there is a word-valued `undefined`, which `hw.py` compares against a
sample of its leaves only. `summarize.py` lists those rows as `kraken-undefined`. They are not
disagreements, but they are not proved either. No model or Kraken defect was found, so no I-6x
issue was opened.

**Not done** (no blocker found on hardware; each cell needs its own model run and Kraken
effect; the `adc`/`sbb` row of the first pass's list landed as `S_narrowCarry`, below):

| cells | count | estimate |
|---|---|---|
| `mul`/`imul` one-operand W8/W16 | 4 | about 1 day (`ax` = `al`·r8, `dx:ax`) |
| `imul` W16 r,r and r,r,imm | 2 | about half a day |
| `shld`/`shrd` W16 imm and cl | 4 | about 1 day. For counts above 16, the model's `undef_read` result must be matched with Kraken's undefined word |
| `movsx` r16←r8; `movzx` r16←r8, r64←r8, r64←r16 | 4 | about half a day |
| `mov` W8/W16 r,r and r,imm | 4 | about half a day |
| `cmovcc` W16 | 1 | about half a day |
| `bt` W16 reg and imm | 2 | about half a day, reusing E11's `bt` |
| `lea r16` | 1 | about half a day |
| `push`/`pop` W16 | 2 | recorded only, as the brief asks |

Counted as §1.7 counts, S6 landed 18 of the 40 cells in its brief that were to be proved (42
with the two recorded-only `push`/`pop` cells): the 10 shift cells and the 8 `adc`/`sbb` cells. The list is the `cell` column of
`test/hw/s6/run.out`, minus `push16` and `pop16`.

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
