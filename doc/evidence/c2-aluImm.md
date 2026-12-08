# Stage C2, batch B2 `AluImm`: register-immediate ALU, unary, shifts

Batch B2 of `doc/evidence/stageC-plan.md` section 2. Twenty form predicates are proved as
`InstrSimFor Enc.enc F` (eleven in pass 1, five in pass 2, four in pass 3). Each holds for every
hint, every address width `aw`, every register and every immediate or count value. Together they
cover all 190 census instructions assigned to B2. Shift combinations the plan names but the census
does not use are not proved (see "Forms not proved"). There are no findings.

## Result

`KrakenRefinement/Sim/Forms/AluImm.lean`:

```lean
def S_aluImm (i : Instr) : Prop :=
  AddRI64 i ∨ SubRI64 i ∨ AndRI64 i ∨ CmpRaxImm i ∨ Not64 i ∨ Inc64 i ∨ RolI64 i ∨ ShlI64 i ∨
    ShrI64 i ∨ ShlCL64 i ∨ ShrCL64 i ∨ CmpRI32 i ∨ OrRI32 i ∨ TestRI8 i ∨ AndRI8 i ∨ Inc8 i ∨
      ShlI32 i ∨ ShrI32 i ∨ ShlI8 i ∨ Shrd64 i

theorem instrSim_aluImm : InstrSimFor Enc.enc S_aluImm
```

`#print axioms instrSim_aluImm` prints `[propext, Classical.choice, Quot.sound]`.
`aluImmB` is in `Sim/Forms/AluImm/Classify.lean`, which imports only `Kraken.X64.Semantics`.
`aluImmB_sound : aluImmB i = true → S_aluImm i` is in `Sim/Forms/AluImm/Sound.lean`; it depends
on `[propext]` only.

## Forms proved

| predicate | exact shape | file | census instr. |
|---|---|---|---|
| `AddRI64` | `∃ aw d e, i = .regular aw .W64 (.add (.reg (.low d .W64)) (.imm e))` | `AluRI64.lean` | 26 |
| `SubRI64` | `∃ aw d e, i = .regular aw .W64 (.sub (.reg (.low d .W64)) (.imm e))` | `AluRI64.lean` | 6 |
| `AndRI64` | `∃ aw d e, i = .regular aw .W64 (.and (.reg (.low d .W64)) (.imm e))` | `AluRI64.lean` | 2 |
| `CmpRaxImm` | `∃ aw e, i = .regular aw .W64 (.cmp (.reg (.low .rax .W64)) (.imm e))` | `AluRI64.lean` | 1 |
| `Not64` | `∃ aw d, i = .regular aw .W64 (.not (.reg (.low d .W64)))` | `Unary64.lean` | 50 |
| `Inc64` | `∃ aw d, i = .regular aw .W64 (.inc (.reg (.low d .W64)))` | `Unary64.lean` | 6 |
| `RolI64` | `∃ aw d e, i = .regular aw .W64 (.rol (.reg (.low d .W64)) (.imm8 e))` | `Shift64.lean` | 58 |
| `ShlI64` | `∃ aw d e, i = .regular aw .W64 (.shl (.reg (.low d .W64)) (.imm8 e))` | `Shift64.lean` | 1 |
| `ShrI64` | `∃ aw d e, i = .regular aw .W64 (.shr (.reg (.low d .W64)) (.imm8 e))` | `Shift64.lean` | 16 |
| `ShlCL64` | `∃ aw d, i = .regular aw .W64 (.shl (.reg (.low d .W64)) .cl)` | `Shift64.lean` | 2 |
| `ShrCL64` | `∃ aw d, i = .regular aw .W64 (.shr (.reg (.low d .W64)) .cl)` | `Shift64.lean` | 4 |
| `CmpRI32` | `∃ aw d e, i = .regular aw .W32 (.cmp (.reg (.low d .W32)) (.imm e))` | `AluRI32.lean` | 1 |
| `OrRI32` | `∃ aw d e, i = .regular aw .W32 (.or (.reg (.low d .W32)) (.imm e))` | `AluRI32.lean` | 1 |
| `TestRI8` | `∃ aw d e, i = .regular aw .W8 (.test (.reg (.low d .W8)) (.imm e))` | `AluRI8.lean` | 4 |
| `AndRI8` | `∃ aw d e, i = .regular aw .W8 (.and (.reg (.low d .W8)) (.imm e))` | `AluRI8.lean` | 2 |
| `Inc8` | `∃ aw d, i = .regular aw .W8 (.inc (.reg (.low d .W8)))` | `Inc8.lean` | 1 |
| `ShlI32` | `∃ aw d e, i = .regular aw .W32 (.shl (.reg (.low d .W32)) (.imm8 e))` | `Shift32.lean` | 2 |
| `ShrI32` | `∃ aw d e, i = .regular aw .W32 (.shr (.reg (.low d .W32)) (.imm8 e))` | `Shift32.lean` | 4 |
| `ShlI8` | `∃ aw d e, i = .regular aw .W8 (.shl (.reg (.low d .W8)) (.imm8 e))` | `Shift8.lean` | 1 |
| `Shrd64` | `∃ aw d r, i = .regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)` | `Shrd64.lean` | 2 |
| total | | | 190 |

These are the plan's `AluRI64 op` for op ∈ {add, sub, and}, `CmpRaxImm`, `Not64`, `Inc64`,
`ShiftI 64 op` for op ∈ {rol, shl, shr}, `ShiftCL64 op` for op ∈ {shl, shr}, `AluRI32 op` for
op ∈ {cmp, or}, `AluRI8 op` for op ∈ {test, and}, `Inc8`, `ShiftI 32 op` for op ∈ {shl, shr}
and `ShiftI 8 shl`. In `TestRI8`, `.reg` is the
`RegOrMem` constructor (the plan's note); `.low d .W8` ranges over al..dil and r8b..r15b, so ah..bh
are excluded by the shape, as the plan's `R8` notation says. Each operation
has its own predicate (`AddRI64` rather than `AluRI64 .add`), as in B1's `OrRR32`/`AddRR32`.

The encodings covered are all those `Enc.enc` can emit for these shapes under any hint:
* `AluRI64`: `REX.W 83 /k ib`, `REX.W 81 /k id`, and `REX.W 05+8k id` for rax under `imm := long`
  and `acc`.
* `CmpRaxImm`: `REX.W 83 /7 ib`, `REX.W 81 /7 id`, `REX.W 3D id`.
* `Not64` and `Inc64`: `REX.W F7 /2` and `REX.W FF /0`.
* Shifts: `REX.W D1 /k` (when the count's value is 1, under `imm := auto` or `short`),
  `REX.W C1 /k ib`, and `REX.W D3 /k` for `cl`.
* `AluRI32`: `[41] 83 /k ib`, `[41] 81 /k id` (REX.B only for r8d..r15d), and `05+8k id` for eax
  (`0D`, `3D`) under `imm := auto`/`long` without `noAcc`. The imm8 of `83` may hold a value in
  `[2^32 - 128, 2^32)` (the encoder's `immS8` at 32 bits), the imm32 any value in `[-2^31, 2^32)`.
* `AluRI8`: `[40|41] F6 /0 ib`, `A8 ib` (al), `[40|41] 80 /4 ib`, `24 ib` (al); REX `40` for
  spl..dil, `41` for r8b..r15b (`setccRex`). The imm8 holds a value in `[-128, 256)`.
* `Inc8`: `[40|41] FE /0`.
* `ShiftI 32`: `[41] D1 /k` (count value 1, under `imm := auto` or `short`) and `[41] C1 /k ib`
  (`enc_shift32_imm`).
* `ShiftI 8 shl`: `[40|41] D0 /4` and `[40|41] C0 /4 ib` (`enc_shl8_imm`).

### Shifts at 32 and 8 bits (pass 3)
* Count: without REX.W both sides mask the count byte to 5 bits (Kraken `interpMasked` at
  `.W32`/`.W8`, the model `countmask = 31`, `count_mask31`, `count_and31`).
* 32 bits: count classes 0, 1, 2..31. Both sides write the zero-extended 32-bit result, also for
  count 0 (Kraken's comment in `Operation.interp`; the model's `wr32`). Flags as at 64 bits:
  count 0 keeps all six; count 1: AF undefined on both sides, OF defined; 2..31: AF and OF
  undefined on both sides (`ShiftSpec32.lean`, `Sim/Forms/AluImm/Shift32.lean` `shl32_eff_*`,
  `shr32_eff_*`).
* 8 bits (`shl`): count classes 0, 1, 2..7 and 8..31. For 8..31 Kraken leaves CF undefined
  (`count < w.bits` fails), and AF, OF; the model (`sal_shl_spec_8`, branch `8 ≤ src`) leaves CF,
  AF and OF undefined too (`cfAfOfMask`), and both write PF/ZF/SF of the result, which is 0. Both
  replace only the low byte (`mergeLow8`, Kraken's `replaceLow`).
* The model's size-4 write is restated as the size-8 write of the zero-extended low half
  (`write_rgfi_size4_eq8`), the size-1 write after `write_user_rflags` as the size-8 write of the
  merged register (`wur_write1_run`), so the 64-bit post lemma `sim_wur_gpr` serves all widths.

### `shrd r64, r64, cl` (pass 3)
* Encoding `REX.W 0F AD /r`, source in ModRM `reg`, destination in `rm` (`enc_shrd64`; decode
  facts are B1's `add_decode`). Model: `fde_rex_plain_run`, `dispatch_0F`, then `dispatch_AD` and
  `shrd64_exec_run` (`Model/Forms/AluImm/Shrd.lean`).
* Count: `cl` masked to 6 bits on both sides (Kraken `interpMasked` at `.W64`; the model
  `count_mask63`), so `count ≤ 64` always and Kraken's `count > w.bits` branches are dead.
* Result: both sides compute the low 64 bits of `(src ++ dst) >>> count` (`shrdRes`; the model's
  `src_dst` is `b ++ a` by `shrd_srcdst`, its shift by `shrd_res`; Kraken's
  `(((b.append a) >>> n).take 64).setWidth 64` is definitionally `shrdRes`).
* Flags, count classes 0, 1, 2..63: count 0 keeps all six flags and writes `dst` back; count 1:
  CF = `dst` bit 0, OF = `msb dst != msb result`, AF undefined on both sides; 2..63: CF = `dst`
  bit `count - 1`, AF and OF undefined on both sides. PF/ZF/SF of the result whenever the count is
  nonzero (`shrd64_spec_zero/one/ge2`, `shrd_eff_zero/one/ge2`).

The encoder lemmas are `enc_alu_ri64`, `enc_not64`, `enc_inc64`, `enc_shift64_imm`,
`enc_shift64_cl`, `enc_alu_ri32`, `enc_and_ri8`, `enc_test_ri8`, `enc_inc8`, `enc_shift32_imm`
`enc_shl8_imm` and `enc_shrd64`.

### Immediates (pass 2)

Kraken truncates the immediate to the operation width (`immK32`, `immK8`). The model sign-extends
the encoded field to the operand size and then truncates it (`loghead_int`, `bits_loghead32`,
`bits_loghead8`); the accumulator forms zero-extend it. Both give the value modulo `2^32` (or
`2^8`): `imm8_32` covers the `83` byte for the two value ranges `immS8` admits, `BitVec.ofInt_toInt`
the full-width fields, `ofInt32_toInt`/`ofInt8_toInt` Kraken's side.

### Flags per operation

* add, sub, cmp: all six flags are defined on both sides (the C1 `addFlags`/`subFlags` shape).
* and: CF = OF = 0. The model leaves AF undefined (`afMask`), and so does Kraken (`undefined`).
* not: no flags on either side. inc (64 and 8 bits): CF kept, the other five set on both sides
  (`addFlags8 a 1` with CF overwritten by the old CF, against Kraken's `inc` at `.W8`).
* cmp r32: all six flags of the 32-bit subtraction on both sides (`subFlags32`, `cmp_status32`).
* or r32, and/test r8: CF = OF = 0, PF ZF SF of the 32-bit or 8-bit result, AF undefined on both
  sides (`logicFlags32`, `logicFlags8`, `status_from_result32`, `status_from_result8`).
* Writes: `or r32` zero-extends into the 64-bit register on both sides (`aluWrite32`, Kraken's
  `setReg (.low d .W32)`). `and r8` and `inc r8` replace bits 0..7 and keep the rest
  (`mergeLow8_eq`, Kraken's `replaceLow`). `cmp` and `test` write no register.
* Shifts, `ShiftSpec.lean` against `ShiftKraken.lean`, by masked count n (count & 63 on both
  sides; the model truncates the count byte to 6 bits):
  * n = 0: the result is the operand and the flags are unchanged (model `undef = 0`).
  * n = 1:
    * `rol`: CF = bit 0 of the result. OF = CF xor MSB of the result in the model, and MSB(result)
      ≠ MSB(operand) in Kraken. These agree because bit 0 of a 1-bit rotate is the operand's MSB
      (`rotateLeft_one_lsb`).
    * `shl`: CF = the operand's MSB, and OF as for `rol`. AF is undefined on both sides.
    * `shr`: CF = bit 0 of the operand and OF = the operand's MSB. AF is undefined on both sides.
  * n ≥ 2:
    * `rol`: CF as for n = 1. OF is undefined on both sides (model `ofMask`).
    * `shl`: CF is bit 64 − n of the operand in the model and the MSB of `a <<< (n − 1)` in Kraken
      (`shiftLeft_pred_msb`).
    * `shr`: CF is bit n − 1 of the operand on both sides.
    * `shl`, `shr`: AF and OF are undefined on both sides (model `afOfMask`).
  * PF, ZF and SF are those of the result. `rol` keeps the other four flags.

  A flag that is undefined in the model is a draw from the choice source
  (`write_user_rflags_ex`). Kraken quantifies over its undefined flags, so `sim_wur_gpr` picks
  Kraken's choice equal to the model's draw.

### Owned pieces

* `rr08` and the 8-bit register read: `Model/Forms/AluImm/Rr08.lean` (`rr08_low_run`,
  `rgfi_size1_low_run`, `rr08_high_run`, `rgfi_size1_high_run`). These are for B4.
* The 8-bit logic spec runs: `Model/Forms/AluImm/AluSpec8.lean` (`logicFlags8`,
  `gpr_and_spec_1_run`, `gpr_xor_spec_1_run`, namespace `KrakenRefinement.Model.AluImm`). These
  are for B4. No B2 form uses them yet, so the check command does not build them;
  `lake build KrakenRefinement.Model.Forms.AluImm` does.
* Group 2 dispatch (`C0 C1 D0 D1 D3`, `/digit` symbolic, `grp2_exec`), and the runs for `C1`,
  `D1`, `D3` on a 64-bit register: `Model/Forms/AluImm/Shift.lean`.
* Group 3 (`F6 F7`), group 4 (`FE`) and group 5 (`FF`) dispatch, with the `not`/`inc` runs:
  `Unary.lean`.
* `write_user_rflags` for any undefined mask: `Rflags.lean`.
* The accumulator form `REX.W 05+8k id`/`3D id`: `Acc.lean`.
* Pass 2: group 1 at size 4 after decode (`alu_ei_r32_exec_run`) and the eax accumulator form
  (`alu_eax_i32_run`): `Model/Forms/AluImm/AluRI32.lean`. The size-4 `cmp`/`sub` and `or` spec
  runs (`subFlags32`, `gpr_sub_spec_size4_run`, `gpr_or_spec_size4_run`):
  `Model/Forms/AluImm/AluSpec32.lean`. B1 owns `gpr_or_spec_4_run` too (plan, B1 "New pieces");
  the two are independent, in different namespaces, and C3 may keep either.
* Pass 2: group 1 (`80`, `dispatch_80_raw`) and group 3 `F6 /0` at size 1 after decode
  (`alu_ei_r8_exec_run`, `operand_rm_reg1_run`, `aluWrite8`), the al accumulator form
  (`alu_al_i8_run`), `gpr_and_spec_size1_run`, `rflagsMergeAF_logicFlags8`:
  `Model/Forms/AluImm/AluRI8.lean`. `inc r8` (`inc8_exec_run`, `addFlags8`,
  `gpr_add_spec_1_run`): `Model/Forms/AluImm/Inc8.lean`.
* Not done (pass 1): group 2 at sizes 4 and 1, the `shrd` flags, and the `0F AD` handler. Pass 3
  added all of them (`Shift32.lean`, `Shift8.lean`, `Shrd.lean`).

## Forms not proved

Every census row of B2 is covered. The plan's `ShiftI w op` also names `rol` at 32 and 8 bits and
`shr` at 8 bits; these have no census instructions and are not proved.

## Census test

`test/c2-aluImm/run.sh LEANVM_FORMAL_DIR WORKDIR` builds the `test/census` project with `aluImmB`
added and checks `test/c2-aluImm/AluImmCount.lean` with `decide +kernel`. That file holds:
* per-program counts of `aluImmB`: `[3, 3, 16, 111, 2, 3, 14, 38]`, total 190 (pass 3 with
  `Shrd64`; 188 before it, 181 in pass 2), which is the plan's 190 exactly;
* per-form totals equal to the census rows of `test/census/results/raw-llvm.tsv`;
* `aluImm_disjoint`: no accepted instruction is in `S_pilot ∨ S_lib7`;
* until `Shrd64` was proved, a test-local classifier `unprovedB` and `plan_total` (`aluImmB ∨
  unprovedB` accepts 190); both were removed once `aluImmB` alone accepts 190.

Run (from the worktree, `test/c2-aluImm/run.sh ../../i2-branches/src990/formal
../c2-aluImm/census-proj`): the four `#print axioms` lines print `[propext]`, and the check of
`AluImmCount.lean` took 18.60 s user, 0.86 s sys and 2 363 752 KB peak RSS (pass 1). Pass 2
reran the check in the same project (its `Classify.lean` and `AluImmCount.lean` are links to the
worktree; `lake build KrakenRefinement.Sim.Forms.AluImm.Classify` there, then
`lake env lean AluImmCount.lean`): `[propext]` four times, 13.29 s user, 0.56 s sys, 2 465 796 KB.
Pass 3 reran `run.sh` with the same arguments (log `c2-aluImm/census-run-pass3.log`): `[propext]`
four times, 13.72 s user, 0.65 s sys, 2 534 220 KB. After `Shrd64` (log
`c2-aluImm/census-run-pass3b.log`): `[propext]` three times (`plan_total` removed), 19.69 s user,
0.77 s sys, 2 573 528 KB.

## Cost per file

`/usr/bin/time -f "%U %S %M" lake env lean F`, each file on its own with its imports built, on a
host with load average about 37 (five batches building):

| file | user s | sys s | peak RSS KB | lines |
|---|---|---|---|---|
| Model/Forms/AluImm.lean | 0.67 | 0.37 | 1678556 | 17 |
| Model/Forms/AluImm/Acc.lean | 1.60 | 0.50 | 1721576 | 113 |
| Model/Forms/AluImm/AluSpec8.lean | 0.91 | 0.53 | 1698572 | 80 |
| Model/Forms/AluImm/Rflags.lean | 0.89 | 0.51 | 1691700 | 121 |
| Model/Forms/AluImm/Rr08.lean | 0.90 | 0.50 | 1704360 | 67 |
| Model/Forms/AluImm/Shift.lean | 6.10 | 0.57 | 1759524 | 261 |
| Model/Forms/AluImm/ShiftSpec.lean | 2.10 | 0.58 | 1752452 | 266 |
| Model/Forms/AluImm/Unary.lean | 4.64 | 0.54 | 1740528 | 250 |
| Sim/Forms/AluImm.lean | 0.66 | 0.49 | 1711504 | 27 |
| Sim/Forms/AluImm/AluRI64.lean | 1.62 | 0.52 | 1755060 | 303 |
| Sim/Forms/AluImm/Classify.lean | 0.80 | 0.37 | 1624952 | 73 |
| Sim/Forms/AluImm/Ri64.lean | 8.96 | 0.54 | 1823740 | 148 |
| Sim/Forms/AluImm/Shift64.lean | 2.29 | 0.52 | 1778896 | 346 |
| Sim/Forms/AluImm/ShiftEnc.lean | 2.63 | 0.51 | 1745936 | 57 |
| Sim/Forms/AluImm/ShiftKraken.lean | 2.39 | 0.75 | 1840324 | 179 |
| Sim/Forms/AluImm/Sound.lean | 1.74 | 0.54 | 1756536 | 35 |
| Sim/Forms/AluImm/Unary64.lean | 2.50 | 0.53 | 1772320 | 162 |
| Sim/Forms/AluImm/WurPost.lean | 0.79 | 0.49 | 1706424 | 73 |

Pass 2 files (and the pass-1 files pass 2 changed), same command, load average about 11:

| file | user s | sys s | peak RSS KB | lines |
|---|---|---|---|---|
| Model/Forms/AluImm.lean | 0.41 | 0.26 | 1683592 | 23 |
| Model/Forms/AluImm/Acc.lean | 0.96 | 0.36 | 1728164 | 110 |
| Model/Forms/AluImm/AluSpec32.lean | 1.05 | 0.36 | 1720856 | 118 |
| Model/Forms/AluImm/AluRI32.lean | 0.92 | 0.33 | 1716968 | 136 |
| Model/Forms/AluImm/AluRI8.lean | 1.56 | 0.39 | 1743604 | 189 |
| Model/Forms/AluImm/Inc8.lean | 1.31 | 0.38 | 1733980 | 150 |
| Sim/Forms/AluImm.lean | 0.42 | 0.35 | 1720932 | 33 |
| Sim/Forms/AluImm/AluRI32.lean | 9.38 | 0.45 | 1881984 | 402 |
| Sim/Forms/AluImm/AluRI8.lean | 3.70 | 0.36 | 1821172 | 434 |
| Sim/Forms/AluImm/Inc8.lean | 1.46 | 0.38 | 1762228 | 91 |
| Sim/Forms/AluImm/Classify.lean | 0.55 | 0.34 | 1626512 | 99 |
| Sim/Forms/AluImm/Sound.lean | 1.79 | 0.37 | 1768104 | 67 |

Pass 3 (new files):

| file | user s | sys s | peak RSS KB | lines |
|---|---|---|---|---|
| Model/Forms/AluImm/ShiftSpec32.lean | 1.15 | 0.37 | 1737812 | 198 |
| Model/Forms/AluImm/Shift32.lean | 1.12 | 0.36 | 1723156 | 129 |
| Model/Forms/AluImm/Shift8.lean | 1.70 | 0.37 | 1754340 | 284 |
| Sim/Forms/AluImm/Shift32.lean | 3.95 | 0.38 | 1806840 | 427 |
| Sim/Forms/AluImm/Shift8.lean | 4.30 | 0.38 | 1833140 | 294 |
| Model/Forms/AluImm/Shrd.lean | 2.52 | 0.53 | 1744872 | 208 |
| Sim/Forms/AluImm/Shrd64.lean | 1.72 | 0.49 | 1753436 | 211 |

Every file is under 10 CPU-s. The largest is `Sim/Forms/AluImm/AluRI32.lean` (9.38 s), whose
encoder lemma `enc_alu_ri32` splits on the hint, `noAcc` and the fit of the value at each length.

## Findings

None. Model and Kraken agree on every flag and result in the forms proved, for all counts and
values (see "Flags per operation" and "Immediates").
