# Stage C2, batch B2 `AluImm`: register-immediate ALU, unary, shifts

Batch B2 of `doc/evidence/stageC-plan.md` section 2. Twenty-two form predicates are proved as
`InstrSimFor Enc.enc F` (eleven in pass 1, five in pass 2, four in pass 3, two in fix round 1).
Each holds for every hint, every address width `aw`, every register and every immediate or count
value. Together they cover all 190 census instructions assigned to B2. One instance of the plan's
predicates, `ShiftI 8 rol` (`rol r8, imm8`, no census instructions), is left out on a FINDING: the
model's `rol_spec_8` shifts instead of rotating for counts 9..31 (see "Findings").

## Result

`KrakenRefinement/Sim/Forms/AluImm.lean`:

```lean
def S_aluImm (i : Instr) : Prop :=
  AddRI64 i ∨ SubRI64 i ∨ AndRI64 i ∨ CmpRaxImm i ∨ Not64 i ∨ Inc64 i ∨ RolI64 i ∨ ShlI64 i ∨
    ShrI64 i ∨ ShlCL64 i ∨ ShrCL64 i ∨ CmpRI32 i ∨ OrRI32 i ∨ TestRI8 i ∨ AndRI8 i ∨ Inc8 i ∨
    RolI32 i ∨ ShlI32 i ∨ ShrI32 i ∨ ShlI8 i ∨ ShrI8 i ∨ Shrd64 i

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
| `RolI32` | `∃ aw d e, i = .regular aw .W32 (.rol (.reg (.low d .W32)) (.imm8 e))` | `Shift32.lean` | 0 |
| `ShlI32` | `∃ aw d e, i = .regular aw .W32 (.shl (.reg (.low d .W32)) (.imm8 e))` | `Shift32.lean` | 2 |
| `ShrI32` | `∃ aw d e, i = .regular aw .W32 (.shr (.reg (.low d .W32)) (.imm8 e))` | `Shift32.lean` | 4 |
| `ShlI8` | `∃ aw d e, i = .regular aw .W8 (.shl (.reg (.low d .W8)) (.imm8 e))` | `Shift8.lean` | 1 |
| `ShrI8` | `∃ aw d e, i = .regular aw .W8 (.shr (.reg (.low d .W8)) (.imm8 e))` | `Shift8.lean` | 0 |
| `Shrd64` | `∃ aw d r, i = .regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)` | `Shrd64.lean` | 2 |
| total | | | 190 |

These are the plan's `AluRI64 op` for op ∈ {add, sub, and}, `CmpRaxImm`, `Not64`, `Inc64`,
`ShiftI 64 op` for op ∈ {rol, shl, shr}, `ShiftCL64 op` for op ∈ {shl, shr}, `AluRI32 op` for
op ∈ {cmp, or}, `AluRI8 op` for op ∈ {test, and}, `Inc8`, `ShiftI 32 op` for
op ∈ {rol, shl, shr}, `ShiftI 8 op` for op ∈ {shl, shr}, and `Shrd64`: every instance of the
plan's B2 predicates except `ShiftI 8 rol` (FINDING). In `TestRI8`, `.reg` is the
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
* `ShiftI 32` (k = 0, 4, 5): `[41] D1 /k` (count value 1, under `imm := auto` or `short`) and
  `[41] C1 /k ib` (`enc_shift32_imm`).
* `ShiftI 8` (k = 4, 5): `[40|41] D0 /k` and `[40|41] C0 /k ib` (`enc_shift8_imm`).

### Shifts at 32 and 8 bits (pass 3; `rol r32` and `shr r8` in fix round 1)
* Count: without REX.W both sides mask the count byte to 5 bits (Kraken `interpMasked` at
  `.W32`/`.W8`, the model `countmask = 31`, `count_mask31`, `count_and31`).
* 32 bits: count classes 0, 1, 2..31. Both sides write the zero-extended 32-bit result, also for
  count 0 (Kraken's comment in `Operation.interp`; the model's `wr32`). Flags as at 64 bits:
  count 0 keeps all six; count 1: AF undefined on both sides, OF defined; 2..31: AF and OF
  undefined on both sides (`ShiftSpec32.lean`, `Sim/Forms/AluImm/Shift32.lean` `shl32_eff_*`,
  `shr32_eff_*`). `rol` at 32 bits: the count is below 32, so the model's `rotate_left_bits x 32 c`
  is a true rotation (`rotate_left_bits_eq32`); CF = bit 0 of the result for counts ≥ 1, OF
  defined at count 1 (`MSB(result) ≠ MSB(operand)`, `rotateLeft_one_lsb32`) and undefined on both
  sides for 2..31; `rol` keeps PF, AF, ZF, SF (`rol32_spec_*`, `rol32_eff_*`).
* 8 bits (`shl`): count classes 0, 1, 2..7 and 8..31. For 8..31 Kraken leaves CF undefined
  (`count < w.bits` fails), and AF, OF; the model (`sal_shl_spec_8`, branch `8 ≤ src`) leaves CF,
  AF and OF undefined too (`cfAfOfMask`), and both write PF/ZF/SF of the result, which is 0. Both
  replace only the low byte (`mergeLow8`, Kraken's `replaceLow`).
* 8 bits (`shr`): the same four count classes. Count 1: CF = bit 0 and OF = MSB of the operand on
  both sides, AF undefined; 2..7: CF = bit n − 1, AF and OF undefined; 8..31: the result is 0, CF,
  AF and OF undefined on both sides (`shr_spec_8` branch `8 ≤ src`, `cfAfOfMask`; Kraken's
  `count < w.bits` fails) (`shr8_spec_*`, `shr8_eff_*`).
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
`enc_shift64_cl`, `enc_alu_ri32`, `enc_and_ri8`, `enc_test_ri8`, `enc_inc8`, `enc_shift32_imm`,
`enc_shift8_imm` and `enc_shrd64`.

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
  `rgfi_size1_low_run`, `rr08_high_run`, `rgfi_size1_high_run`, namespace
  `KrakenRefinement.Model.AluImm`). B2 uses the low-byte lemmas; the file is also for B4.
* The 8-bit logic spec runs: `Model/Forms/AluImm/AluSpec8.lean` (`logicFlags8`,
  `gpr_and_spec_1_run`, `gpr_xor_spec_1_run`, namespace `KrakenRefinement.Model.AluImm`), also
  for B4. B2 uses `logicFlags8` and `gpr_and_spec_1_run` (`Model/Forms/AluImm/AluRI8.lean` and
  `Shift8.lean` import the file, so the check command builds it); `gpr_xor_spec_1_run` is unused
  inside B2.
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

Every census row of B2 is covered. Of the nine `ShiftI w op` instances, eight are proved;
`ShiftI 8 rol` (`rol r8, imm8`) is not, for a true reason: FINDING F1 below. It has no census
instructions (`rolI8_total : total rolI8B = 0` in `test/c2-aluImm/AluImmCount.lean`).

## Census test

`test/c2-aluImm/run.sh LEANVM_FORMAL_DIR WORKDIR` builds the `test/census` project with `aluImmB`
added and checks `test/c2-aluImm/AluImmCount.lean` with `decide +kernel`.

Current run (fix round 1, `RolI32`, `ShrI8` and `rolI8_total` added; same project as below,
`lake build KrakenRefinement.Sim.Forms.AluImm.Classify` then `lake env lean AluImmCount.lean`):
no errors, the three `#print axioms` lines print `[propext]`, 18.22 s user, 0.81 s sys,
2 616 924 KB peak RSS.

That file holds:
* per-program counts of `aluImmB`: `[3, 3, 16, 111, 2, 3, 14, 38]`, total 190, which is the
  plan's 190 exactly;
* per-form totals equal to the census rows of `test/census/results/raw-llvm.tsv`, and 0 for the
  two proved forms without census rows (`rolI32_total`, `shrI8_total`) and for `rol r8`
  (`rolI8_total`, a test-local classifier; the form is left out on FINDING F1);
* `aluImm_disjoint`: no accepted instruction is in `S_pilot ∨ S_lib7`.

The project was first set up with `test/c2-aluImm/run.sh ../../i2-branches/src990/formal
../c2-aluImm/census-proj` from the worktree; its `Classify.lean` and `AluImmCount.lean` are links
to the worktree. Earlier passes (181 accepted in pass 2, 188 then 190 in pass 3) ran in 13 to
20 s user and 2.4 to 2.6 GB; logs `c2-aluImm/census-run-pass3.log` and
`c2-aluImm/census-run-pass3b.log`.

## Cost per file

`/usr/bin/time -f "%U %S %M" lake env lean F`, each file on its own with its imports built,
measured once at the final code (fix round 1, commit `ae007e3`) with load average 25 to 28 (five
batches building). Single measurements vary with load: the reviewer measured
`Sim/Forms/AluImm/AluRI32.lean` at 13.75 s and `Sim/Forms/AluImm/Shift8.lean` at 6.60 s at load
average 39.

| file | user s | sys s | peak RSS KB | lines |
|---|---|---|---|---|
| Model/Forms/AluImm.lean | 0.38 | 0.26 | 1687684 | 30 |
| Model/Forms/AluImm/Acc.lean | 0.97 | 0.34 | 1724596 | 111 |
| Model/Forms/AluImm/AluRI32.lean | 0.89 | 0.34 | 1712560 | 137 |
| Model/Forms/AluImm/AluRI8.lean | 1.54 | 0.37 | 1747364 | 190 |
| Model/Forms/AluImm/AluSpec32.lean | 1.17 | 0.35 | 1733076 | 118 |
| Model/Forms/AluImm/AluSpec8.lean | 0.58 | 0.33 | 1702240 | 80 |
| Model/Forms/AluImm/Inc8.lean | 1.40 | 0.35 | 1739164 | 150 |
| Model/Forms/AluImm/Rflags.lean | 0.54 | 0.35 | 1692540 | 122 |
| Model/Forms/AluImm/Rr08.lean | 0.54 | 0.33 | 1703900 | 68 |
| Model/Forms/AluImm/Shift.lean | 3.47 | 0.36 | 1768676 | 264 |
| Model/Forms/AluImm/Shift32.lean | 1.06 | 0.35 | 1718280 | 131 |
| Model/Forms/AluImm/Shift8.lean | 2.21 | 0.36 | 1764000 | 369 |
| Model/Forms/AluImm/ShiftSpec.lean | 1.53 | 0.39 | 1756004 | 270 |
| Model/Forms/AluImm/ShiftSpec32.lean | 1.40 | 0.36 | 1750672 | 244 |
| Model/Forms/AluImm/Shrd.lean | 1.75 | 0.35 | 1766652 | 208 |
| Model/Forms/AluImm/Unary.lean | 2.79 | 0.35 | 1735356 | 250 |
| Sim/Forms/AluImm.lean | 0.41 | 0.33 | 1734028 | 41 |
| Sim/Forms/AluImm/AluRI32.lean | 9.67 | 0.40 | 1902784 | 420 |
| Sim/Forms/AluImm/AluRI64.lean | 1.15 | 0.34 | 1746004 | 304 |
| Sim/Forms/AluImm/AluRI8.lean | 3.81 | 0.36 | 1828416 | 436 |
| Sim/Forms/AluImm/Classify.lean | 0.55 | 0.32 | 1626660 | 130 |
| Sim/Forms/AluImm/Inc8.lean | 1.19 | 0.36 | 1754592 | 91 |
| Sim/Forms/AluImm/Ri64.lean | 5.73 | 0.36 | 1824960 | 148 |
| Sim/Forms/AluImm/Shift32.lean | 4.49 | 0.38 | 1807092 | 453 |
| Sim/Forms/AluImm/Shift64.lean | 1.91 | 0.35 | 1786772 | 346 |
| Sim/Forms/AluImm/Shift8.lean | 6.48 | 0.40 | 1844424 | 410 |
| Sim/Forms/AluImm/ShiftEnc.lean | 1.67 | 0.36 | 1755392 | 58 |
| Sim/Forms/AluImm/ShiftKraken.lean | 1.85 | 0.64 | 1838600 | 180 |
| Sim/Forms/AluImm/Shrd64.lean | 1.19 | 0.36 | 1748116 | 211 |
| Sim/Forms/AluImm/Sound.lean | 2.32 | 0.39 | 1808608 | 86 |
| Sim/Forms/AluImm/Unary64.lean | 1.65 | 0.38 | 1765420 | 163 |
| Sim/Forms/AluImm/WurPost.lean | 0.47 | 0.34 | 1709520 | 73 |
| test/c2-aluImm/RolI8Finding.lean | 0.49 | 0.35 | 1747796 | 71 |

Every file is far under the plan's 60 CPU-s limit; the largest, `Sim/Forms/AluImm/AluRI32.lean`,
takes about 9 to 14 s depending on load (its encoder lemma `enc_alu_ri32` splits on the hint,
`noAcc` and the fit of the value at each length; `rm32_decode` decides 128 ModRM cases).

## Findings

### F1: `rol r8, imm8` — the model's `rol_spec_8` shifts instead of rotating for counts 9..31

Counterexample (the two ends are checked in Lean, `test/c2-aluImm/RolI8Finding.lean`, run with
`lake env lean test/c2-aluImm/RolI8Finding.lean` in the worktree; axioms: the standard three).
Lean checks the model's count mask (`model_count_9`), the model's spec value `shiftSpec 0 1` at
count 9 (`model_rol8_9`), and Kraken's count, effect and value. Two links are by inspection, not
checked in Lean: that the model's step for `C0 C0 09` reaches `rol_spec` at size 1 with the
unreduced count 9 (the group-2 handler, `vendor/x86isa/Out/RotateAndShift.lean:100-120`, masks
with 31 and passes `shift_rotate_by` to `rol_spec` for digit 0; `shift8_ib_exec_run` admits only
digits 4 and 5), and hence that `InstrSimFor Enc.enc RolI8` is false (no theorem states it):
`rol al, 9`, bytes `C0 C0 09` (what `enc_shift8_imm` gives for k = 0, d = rax, value 9), in any
state with `al = 0x80`.
* Count: the model's handler masks the count byte with 31 at operand size 1 (`countmask`, no
  REX.W), giving 9 (`model_count_9`); Kraken's `interpMasked` at `.W8` masks with `0x1f`, giving
  9 (`kraken_count_9`).
* Kraken: `al := (0x80#8).rotateLeft 9 = 0x01`, CF = 1 (bit 0 of the result), OF undefined,
  PF/AF/ZF/SF kept (`kraken_rol8_eff_ge2`, `kraken_value_9`). `BitVec.rotateLeft` reduces the
  count modulo 8, which is the architectural behaviour (Intel SDM, ROL/ROR:
  `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE`).
* Model: `rol_spec_8` computes `rotate_left_bits x 8 9 = (x <<< 9) ||| (x >>> (8 - 9))`; the Sail
  library's `>>>` by the negative amount −1 is a left shift by 1 (`HShiftRight (BitVec w) Int`
  is `b <<< (-i)`), so the result is `0x80 <<< 1 = 0x00`, CF = 0, OF undefined
  (`model_rol8_9`: `(shiftSpec 0 1 (0x80#8).setWidth 64 9#6 f).run σ =
  .ok (0#64, _update_rflagsbits_cf f 0#1, ofMask) σ`).
* The low bytes differ (`results_differ`: `0x00 ≠ 0x01`) and so does CF; the model's only
  undefined flag here is OF, so no choice of the model's draws makes the two successors agree, and
  (with the handler link above, by inspection) `InstrSimFor Enc.enc RolI8` is false for this
  state.

In general the model's result for 9 ≤ c ≤ 15 is `x <<< (c − 8)` and for 16 ≤ c ≤ 31 it is 0;
the rotation is right only for c ≤ 8. The same shape (`rotate_left_bits x 16 c` with c up to 31)
affects `rol_spec_16` for counts 17..31 (by inspection, not checked in Lean; no B2 form uses
16-bit rotates). `rol_spec_32`/`rol_spec_64` are unaffected because the count is below the
width. Kraken agrees with the hardware here, so this is a defect of the vendored model, and it is
a defect of the translation to Sail, not of ACL2 x86isa: x86isa's `rol` spec calls
`(fast-rotate-left dst size src)` (`acl2/books/projects/x86isa/machine/instructions/rotates-spec.lisp:277-279`),
which is logically `rotate-left` (`acl2/books/centaur/bitops/fast-rotate.lisp:51-53,217`), and
`rotate-left` reduces the places modulo the width (`(mod places width)`,
`acl2/books/centaur/bitops/rotate.lisp:73-92`). The generated `rotate_left_bits`
(`vendor/x86isa/Out/Prelude.lean:370-373`) has no reduction, while its sibling `rotate_left_int`
(`Prelude.lean:376-382`) has one. The same shape reaches, by inspection, every caller whose count
can reach the width: besides `rol_spec_16` (17..31), the 8- and 16-bit `rcl` specs
(`rotate_left_bits new_dst 9` and `rotate_left_bits new_dst 17` with counts up to 31,
`vendor/x86isa/Out/RotatesSpec.lean:39,67`). None of these is in B2. The form is left out of
`S_aluImm`; nothing is weakened.

Apart from F1, model and Kraken agree on every flag and result in the forms proved, for all counts
and values (see "Flags per operation" and "Immediates").
