# Stage C2, batch B2 `AluImm`: register-immediate ALU, unary, shifts

Batch B2 of `doc/evidence/stageC-plan.md` section 2. Eleven form predicates are proved as
`InstrSimFor Enc.enc F`. Each holds for every hint, every address width `aw`, every register and
every immediate or count value. Together they cover 172 of the 190 census instructions assigned to
B2. Seven predicates of the plan are not proved; they cover the other 18 instructions (see
"Forms not proved"). There are no findings.

## Result

`KrakenRefinement/Sim/Forms/AluImm.lean`:

```lean
def S_aluImm (i : Instr) : Prop :=
  AddRI64 i ∨ SubRI64 i ∨ AndRI64 i ∨ CmpRaxImm i ∨ Not64 i ∨ Inc64 i ∨ RolI64 i ∨ ShlI64 i ∨
    ShrI64 i ∨ ShlCL64 i ∨ ShrCL64 i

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
| total | | | 172 |

These are the plan's `AluRI64 op` for op ∈ {add, sub, and}, `CmpRaxImm`, `Not64`, `Inc64`,
`ShiftI 64 op` for op ∈ {rol, shl, shr}, and `ShiftCL64 op` for op ∈ {shl, shr}. Each operation
has its own predicate (`AddRI64` rather than `AluRI64 .add`), as in B1's `OrRR32`/`AddRR32`.

The encodings covered are all those `Enc.enc` can emit for these shapes under any hint:
* `AluRI64`: `REX.W 83 /k ib`, `REX.W 81 /k id`, and `REX.W 05+8k id` for rax under `imm := long`
  and `acc`.
* `CmpRaxImm`: `REX.W 83 /7 ib`, `REX.W 81 /7 id`, `REX.W 3D id`.
* `Not64` and `Inc64`: `REX.W F7 /2` and `REX.W FF /0`.
* Shifts: `REX.W D1 /k` (when the count's value is 1, under `imm := auto` or `short`),
  `REX.W C1 /k ib`, and `REX.W D3 /k` for `cl`.

The encoder lemmas are `enc_alu_ri64`, `enc_not64`, `enc_inc64`, `enc_shift64_imm` and
`enc_shift64_cl`.

### Flags per operation

* add, sub, cmp: all six flags are defined on both sides (the C1 `addFlags`/`subFlags` shape).
* and: CF = OF = 0. The model leaves AF undefined (`afMask`), and so does Kraken (`undefined`).
* not: no flags on either side. inc: CF kept, the other five set on both sides.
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
* Not done: group 1 at size 4 and size 1, the size-4 cmp/or spec runs, the `shrd` flags, and the
  `0F AD` handler. These belong to the forms not proved.

## Forms not proved

| plan predicate | census instr. | missing pieces |
|---|---|---|
| `AluRI32 op`, op ∈ {cmp, or} | 1+1 | group 1 at operand size 4 (`83`/`81` without REX.W, optional REX), the accumulator `3D`/`0D id` at size 4, size-4 `cmp` (sub) flags spec run, Kraken's 32-bit `cmp`/`or` effect |
| `AluRI8 op`, op ∈ {test, and} | 4+2 | group 1 at size 1 (`80 /4 ib`), group 3 `F6 /0 ib` handler at size 1, the accumulator `A8 ib`/`24 ib`, 8-bit write (`write_rgfi_size 1`), Kraken's 8-bit effect; the spec runs (`AluSpec8`) and `rr08` exist |
| `Inc8` | 1 | `FE /0` handler at size 1 (the dispatch `grp4_inc` exists), 8-bit `inc` flags, 8-bit write |
| `ShiftI 32 op`, op ∈ {shr, shl} | 4+2 | group 2 at size 4 (`C1`/`D1` without REX.W), the 32-bit `shr`/`shl` specs per count, Kraken's 32-bit shift with zero-extension |
| `ShiftI 8 shl` | 1 | group 2 at size 1 (`C0`/`D0`), 8-bit `shl` spec, 8-bit write |
| `Shrd64` | 2 | the two-byte handler for `REX.W 0F AD /r` (after `setcc_exec_run`), the model's `shrd` flags against Kraken's |
| total | 18 | |

Reason: these forms were not reached in this run. None was attempted, so there is no measurement
showing that any of them is too expensive. Nothing found suggests that any of them is false. The
plan's `ShiftI w op` also names `rol` at 32 and 8 bits and `shr` at 8 bits; these have no census
instructions and are not proved either.

## Census test

`test/c2-aluImm/run.sh LEANVM_FORMAL_DIR WORKDIR` builds the `test/census` project with `aluImmB`
added and checks `test/c2-aluImm/AluImmCount.lean` with `decide +kernel`. That file holds:
* per-program counts of `aluImmB`: `[2, 2, 12, 111, 2, 3, 14, 26]`, total 172;
* per-form totals equal to the census rows of `test/census/results/raw-llvm.tsv`;
* `aluImm_disjoint`: no accepted instruction is in `S_pilot ∨ S_lib7`;
* a test-local classifier `unprovedB` for the seven forms not proved, with counts
  `[1, 1, 4, 0, 0, 0, 0, 12]`;
* `plan_total`: `aluImmB ∨ unprovedB` accepts 190, so the plan's 190 is exact and the difference
  of 18 is exactly the forms not proved.

Run (from the worktree, `test/c2-aluImm/run.sh ../../i2-branches/src990/formal
../c2-aluImm/census-proj`): the four `#print axioms` lines print `[propext]`, and the check of
`AluImmCount.lean` took 18.60 s user, 0.86 s sys and 2 363 752 KB peak RSS.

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

Every file is under 10 CPU-s. The largest is `Ri64.lean`, the encoder lemma for `83`/`81`/`05+8k`.

## Findings

None. Model and Kraken agree on every flag and result in the forms proved, for all counts and
values (see "Flags per operation").
