# Stage C2, batch B1 `AluReg`: register-register `test`, 32-bit ALU, moves, `cmovcc`, `imul`

Batch B1 of `doc/evidence/stageC-plan.md` section 2. Every B1 form predicate is proved as
`InstrSimFor Enc.enc F`, for every hint, every address width `aw` and every register pair, with
no restriction on the values. No form was left out and there are no findings.

## Result

`KrakenRefinement/Sim/Forms/AluReg.lean`:

```lean
def S_aluReg (i : Instr) : Prop :=
  TestRR64 i ∨ AluRR32 i ∨ MovRR64 i ∨ MovRR32 i ∨ Cmov64 i ∨ Imul64 i

theorem instrSim_aluReg : InstrSimFor Enc.enc S_aluReg
```

The form predicates:

```lean
def TestRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.test (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))
def OrRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.or (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))
def AddRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.add (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))
def TestRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.test (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))
def AluRR32 (i : Instr) : Prop := OrRR32 i ∨ AddRR32 i ∨ TestRR32 i
def MovRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))
def MovRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))
def Cmov64 (i : Instr) : Prop :=
  ∃ aw cc d r, i = .regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))
def Imul64 (i : Instr) : Prop :=
  ∃ aw d r,
    i = .regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))
```

With the plan's notation `R64 r = .reg (.low r .W64)` and `R32 r = .reg (.low r .W32)`, these
are the plan's shapes term for term. The plan's parametric `AluRR32 op` for op ∈ {or, add, test}
is the disjunction of three named predicates.

`#print axioms instrSim_aluReg`: `[propext, Classical.choice, Quot.sound]`.

The classifier is `aluRegB` in `Sim/Forms/AluReg/Classify.lean`, which imports only
`Kraken.X64.Semantics`. One `Bool` function per predicate, each with the same pattern as its
predicate. `aluRegB_sound : aluRegB i = true → S_aluReg i` is in `Sim/Forms/AluReg/Sound.lean`.
Its axioms are `[propext]`.

## Forms proved and census counts

The counts are the census rows of `test/census/results/raw-llvm.tsv`, each checked by kernel
evaluation of the classifier on leanVM's eight elaborated programs (`test/c2-aluReg/`).

| predicate | census row | instr. | encodings proved (all hints) | proof |
|---|---|---|---|---|
| `TestRR64` | `test a64 w64 r64,r64` | 8 | `REX.W 85 /r` mod 11 | `Test64.lean` |
| `OrRR32` | `or a64 w32 r32,r32` | 3 | `[REX] 09 /r`, `[REX] 0B /r` (swap) | `Alu32.lean` |
| `TestRR32` | `test a64 w32 r32,r32` | 2 | `[REX] 85 /r` | `Alu32.lean` |
| `AddRR32` | `add a64 w32 r32,r32` | 2 | `[REX] 01 /r`, `[REX] 03 /r` (swap) | `Alu32.lean` |
| `MovRR64` | `mov a64 w64 r64,r64` | 171 | `REX.W 89 /r`, `REX.W 8B /r` (swap) | `Mov.lean` |
| `MovRR32` | `mov a64 w32 r32,r32` | 13 | `[REX] 89 /r`, `[REX] 8B /r` (swap) | `Mov.lean` |
| `Cmov64` | `cmovcc a64 w64 r64,r64` | 9 | `REX.W 0F 40+cc /r` | `Cmov.lean` |
| `Imul64` | `imul a64 w64 r64,r64` | 5 | `REX.W 0F AF /r` | `Imul.lean` |
| total | | 213 | | |

`[REX]` is the encoder's `rex32`: a byte `40 | R | B`, present only when a register is r8d..r15d.

The census count equals the plan's 213 (8+3+2+2+171+13+9+5) with no difference. Per program,
in the order memcpy, memset, xmss_verify, keccak_f, Hasher::update, Hasher::finalize,
LayerSignature::read, wots_leaf, the count is `[7, 6, 44, 65, 9, 7, 6, 69]`. No B1 instruction
is in `S_pilot ∨ S_lib7` (`aluReg_disjoint`). `S_pilot ∨ S_lib7 ∨ S_aluReg` therefore covers
`[19, 18, 147, 478, 76, 54, 153, 385]`, which is 1330 of the 1819 instructions (C1: 1117).

The test is reproduced with:

```
test/c2-aluReg/run.sh <leanVM PR #990 formal/> <workdir>
```

`run.sh` builds the `test/census` project with `setup.sh`, adds `aluRegB` to its light
classifier library, and runs `lake env lean AluRegCount.lean`. The run used
`i2-branches/src990/formal`, the same tree as the C1 census, with the `signatures-x86_64.s`
sha256 `4cd020e3…`. Wall time was 57 s, including the project build. `AluRegCount.lean` itself
took 8.34 CPU-s user, 0.46 s system and 2.42 GB peak RSS. All `decide +kernel` theorems
elaborate, and the `#print axioms` lines show `[propext]`. A copy that claims a total of 214
instead of 213 fails with `(kernel) application type mismatch`.

## How each form is proved

* **Encoder.** One lemma per form gives the exact byte list for every hint, register pair and
  address width:
  * `enc_test_rr`, `enc_test_rr32`
  * the library's `enc_alu_rr32` for `or`/`add`
  * `enc_mov_rr64`, `enc_mov_rr32`
  * `enc_cmov64`
  * `enc_imul64`
* **Kraken.** `*_instrEffect` gives the successor by `Iff.rfl` (after `get_low64`). `test`, the
  32-bit logic ops and `imul` leave flags undefined, and these lemmas keep them as a universal
  quantifier (demonic).
* **Model, one-byte opcodes.**
  * `alu_eg_rr_run` (64-bit `test`, ALU number 7, no write)
  * `alu_eg_rr32_exec_run`/`alu_ge_rr32_exec_run` with the new size-4 spec runs
    `gpr_or_spec_4_run`, `gpr_and_spec_4_run` (logic flags, AF undefined) and
    `gpr_add_spec_4_run` (`addFlags32`, the size-4 twin of the pilot's add flags)
  * the new mov handlers `mov_mr_rr8_exec_run`, `mov_rm_rr8_exec_run`, `mov_mr_rr4_exec_run`,
    `mov_rm_rr4_exec_run` (`x86_mov_op_en_mr`/`_rm` at mod 11; the size-4 write zero-extends)
* **Model, two-byte opcodes.** These follow the `setcc_exec_run` template.
  * `cmov_exec_run`: the condition is `ccHolds` of the opcode's low nibble through
    `cond_spec_lowNibble` and `jcc_cond_run`. At size 8 the destination is written only when
    the condition holds.
  * `imul_exec_run`: the destination receives `x * y`. CF and OF receive the bit
    `(x * y).toInt != x.toInt * y.toInt` (`imul_spec_8_eq`: the 128-bit signed product
    `x.toInt * y.toInt` lies in `[-2^127, 2^127)`, so the model's 128-bit comparison is
    equality of integers). PF, AF, ZF and SF are four `undef_flg` draws, stated existentially
    together with the final choice state.
* **Logic-op core.** `logic_core` (`Sim/Forms/AluReg/LogicCore.lean`) closes every logic-flag
  form, with an optional register write (`optSet`/`krOptSet`):
  * `TestRR64`, with no write
  * `TestRR32`, with no write
  * `OrRR32`, with a write
  It fixes the simulated AF to the model's undefined bit, and the other flags come from
  `rflagsMergeAF_logicFlags(32)`.
* **Closing.**
  * `sim_gpr_rip`: `MovRR64`, `MovRR32`, and `Cmov64` when the condition holds
  * `sim_rip`, a new local helper in `Sim/Forms/AluReg/Cmov.lean`: `Cmov64` when the condition
    fails. Kraken writes `get64 d` back into `d`, which is the identity (`set64_get64_self`), and
    the model writes only rip.
  * `sim_gpr_flags_rip`: `AddRR32`, and `Imul64`, where Kraken's four undefined flags are taken
    as the model's four drawn bits

Kraken and the model agree on every point the plan said to check before starting: the `imul`
flags (CF = OF = signed overflow, the other four undefined on both sides), the `cmovcc` write
when the condition fails, the zero-extension of 32-bit moves and ALU results, and the `test`
flags.

## Forms not proved

None.

## Findings

None.

## Per-file costs

Each file was measured with `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>` on
the shared host, with other batches building at the same time. The table is one measurement;
a re-run under different load gave up to about 3 CPU-s for some files (for example
`Model/Forms/AluReg/Cmov.lean` 3.03 s). Every file elaborates in about 1 to 3 CPU-s depending on
host load, far below the 60 CPU-s limit.

| file | lines | user s | sys s | peak RSS (KB) |
|---|---|---|---|---|
| `Model/Forms/AluReg/Spec32.lean` | 139 | 1.30 | 0.36 | 1734752 |
| `Model/Forms/AluReg/Mov.lean` | 149 | 0.83 | 0.34 | 1717876 |
| `Model/Forms/AluReg/Cmov.lean` | 101 | 1.79 | 0.34 | 1756872 |
| `Model/Forms/AluReg/Imul.lean` | 136 | 1.65 | 0.35 | 1735612 |
| `Model/Forms/AluReg.lean` | 11 | 0.36 | 0.24 | 1679688 |
| `Sim/Forms/AluReg/LogicCore.lean` | 97 | 0.47 | 0.32 | 1709680 |
| `Sim/Forms/AluReg/Test64.lean` | 100 | 0.65 | 0.33 | 1723604 |
| `Sim/Forms/AluReg/Alu32.lean` | 352 | 1.67 | 0.34 | 1791712 |
| `Sim/Forms/AluReg/Mov.lean` | 155 | 0.95 | 0.36 | 1737500 |
| `Sim/Forms/AluReg/Cmov.lean` | 120 | 0.70 | 0.33 | 1727408 |
| `Sim/Forms/AluReg/Imul.lean` | 100 | 0.64 | 0.33 | 1728172 |
| `Sim/Forms/AluReg.lean` | 29 | 0.37 | 0.32 | 1710084 |
| `Sim/Forms/AluReg/Classify.lean` | 58 | 0.44 | 0.33 | 1624812 |
| `Sim/Forms/AluReg/Sound.lean` | 32 | 1.03 | 0.35 | 1752088 |
| `test/c2-aluReg/AluRegCount.lean` (census project) | 57 | 8.34 | 0.46 | 2423564 |
