# Stage C2, batch B4 `NarrowMem`: 8/16-bit memory, `mov m, imm`, `movzx`, 8-bit memory ALU, `lea r32`

Base `2d63cbd`, branch `stage-c2-narrowMem`. Check: `timeout 3600 lake build
KrakenRefinement.Sim.Forms.NarrowMem KrakenRefinement.Sim.Forms.NarrowMem.Sound` ->
`Build completed successfully (386 jobs).`

## What is proved

`KrakenRefinement/Sim/Forms/NarrowMem.lean` (namespace `KrakenRefinement.Sim.NarrowMem`):

```lean
def S_narrowMem (i : Instr) : Prop :=
  MovStore8 i ∨ MovStore16 i ∨ MovMI64 i ∨ MovMI16 i ∨ MovMI8 i ∨ Movzx8R i ∨ Movzx16R i ∨
    Movzx8M i ∨ Movzx16M i ∨ XorMI8 i ∨ CmpMI8 i ∨ Lea32 i ∨ Movzx8H i

theorem instrSim_narrowMem : InstrSimFor Enc.enc S_narrowMem :=
  instrSim_or instrSim_movStore8 (instrSim_or instrSim_movStore16 (instrSim_or instrSim_movMI64
    (instrSim_or instrSim_movMI16 (instrSim_or instrSim_movMI8 (instrSim_or instrSim_movzx8R
      (instrSim_or instrSim_movzx16R (instrSim_or instrSim_movzx8M (instrSim_or instrSim_movzx16M
        (instrSim_or instrSim_xorMI8 (instrSim_or instrSim_cmpMI8 (instrSim_or instrSim_lea32
          instrSim_movzx8H)))))))))))
```

with the form predicates (`ix : Option AddrIndex` is `none` for `BD` and `some ⟨x, s⟩` for `BI`):

```lean
def MovStore8 (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W8))))
def MovStore16 (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W16))))
def MovMI64 (i : Instr) : Prop :=
  ∃ b e c, i = .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))
def MovMI16 (i : Instr) : Prop :=
  ∃ b e c, i = .regular .W64 .W16 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))
def MovMI8 (i : Instr) : Prop :=
  ∃ b e c, i = .regular .W64 .W8 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))
def Movzx8R (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W8) : RegOrMem .W8))
def Movzx16R (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W16) : RegOrMem .W16))
def Movzx8M (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))
def Movzx16M (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))
def XorMI8 (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W8 (.xor (.mem ⟨some (.reg b), ix, e⟩) (.imm c))
def CmpMI8 (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W8 (.cmp (.mem ⟨some (.reg b), ix, e⟩) (.imm c))
def Lea32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.lea (.low d .W32) ⟨some (.reg b), ix, e⟩)
def Movzx8H (i : Instr) : Prop :=
  ∃ (d : Reg64) (r : Reg .W8), (r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh) ∧
    i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg r : RegOrMem .W8))
```

These are the plan's shapes (`doc/evidence/stageC-plan.md`, section 2, B4). Address size is W64
in every predicate, as in the plan. The predicates fix the width and the operand kinds and
quantify over every register, base, index register and scale, displacement expression and
immediate expression. Each theorem holds for every hint, because `InstrSimFor` quantifies over
the hints and `enc_ashape`/`enc_rr` consume every encoding `Enc.enc` can produce.

What the predicates do not exclude:

* The memory predicates with `ix` allow an `rsp` index. `Enc.memMod` rejects that operand, so
  the encoder gives `none` and `Encodable` excludes it (`enc_ashape_ix` derives the contradiction).
* The plan's `Movzx8to32` source `RegOrMem .W8` contains the low-byte registers and also
  `ah`..`bh`. `Movzx8R` and `Movzx8H` together cover all 20 one-byte registers. `Movzx8H` names
  the four high-byte registers. They are an operand kind (a REX prefix is forbidden with them),
  not a chosen register. With a destination r8d..r15d, the encoder cannot encode them; that case
  is excluded by `Encodable`, as for `rsp`.
* `Movzx16R` (register `movzx r32, r16`) covers no census instruction. The plan lists the
  register source for both widths, so it is proved as well.

`#print axioms instrSim_narrowMem`: `[propext, Classical.choice, Quot.sound]`;
`narrowMemB_sound`: `[propext]`. None of `sorry`, `admit`, `axiom`, `native_decide`,
`bv_decide`, `implemented_by` or `extern` occurs in the diff.

Classifier: `narrowMemB` (`Sim/Forms/NarrowMem/Classify.lean`, imports only
`Kraken.X64.Semantics`) is the disjunction of one `Bool` function per predicate.
`narrowMemB_sound : narrowMemB i = true → S_narrowMem i` is in `Sim/Forms/NarrowMem/Sound.lean`.

## Forms, encodings and census instructions

| form | encodings covered (every hint) | census instructions |
|---|---|---|
| `MovStore8` | `[REX] 88 /r`, mod 00/01/10 (no mod 00 for base rbp/r13), SIB for base rsp/r12 or an index; REX forced for spl..dil, REX.R/X/B as needed | 10 |
| `MovStore16` | `66 [REX] 89 /r`, the same operand shapes | 5 |
| `MovMI64` | `REX.W(B) C7 /0`, base+disp shapes, then imm32 (sign-extended) | 11 |
| `MovMI16` | `66 [REX.B] C7 /0`, base+disp shapes, then imm16 | 1 |
| `MovMI8` | `[REX.B] C6 /0`, base+disp shapes, then imm8 | 6 |
| `Movzx8R` | `[REX] 0F B6 /r` mod 11 (REX forced for spl..dil) | 1 |
| `Movzx8H` | `0F B6 /r` mod 11 with rm 100..111, no REX | 0 |
| `Movzx16R` | `[REX] 0F B7 /r` mod 11 | 0 |
| `Movzx8M` | `[REX] 0F B6 /r`, base+disp and base+index shapes | 2 |
| `Movzx16M` | `[REX] 0F B7 /r`, the same shapes | 1 |
| `XorMI8` | `[REX.X/B] 80 /6`, base+disp and base+index shapes, then imm8 | 4 |
| `CmpMI8` | `[REX.X/B] 80 /7`, the same shapes, then imm8 | 2 |
| `Lea32` | `[REX] 8D /r`, base+disp and base+index shapes | 3 |
| total | | 46 |

The plan's rows are covered as follows. `MovStoreW` 10 + 5 is `MovStore8` + `MovStore16`.
`MovMI` 11 + 1 + 6 is `MovMI64` + `MovMI16` + `MovMI8`. `Movzx8to32`, `Movzx16to32` 3 + 1 is
`Movzx8R` 1 + `Movzx8M` 2, and `Movzx16M` 1. `AluMI8` 2 + 4 is `CmpMI8` + `XorMI8`. `Lea32` is
2 + 1.

Non-vacuity: three `example`s in `Sim/Forms/NarrowMem.lean` take census instances. Each is in
`S_narrowMem` and its encoding is checked by `decide +kernel`:

* `cmpb $1, 112(%rsp)` = `80 7c 24 70 01`;
* `movzbl (%rsi,%rcx,1), %edi` = `0f b6 3c 0e`;
* `movw %ax, 8(%rdi)` = `66 89 47 08`.

## Forms not proved

None. Every B4 form of the plan is proved for every register, hint and value. This is not a
narrowing of the plan.

## Findings

No FINDING. On every form proved, Kraken and the model agree; no counterexample turned up. Two
points were checked explicitly, because they could have differed:

* `xor m8, imm8`: Kraken leaves AF undefined (`undefined fun af`), and the model draws AF from
  its choice source (`write_user_rflags … afMask`). The simulated Kraken outcome is the one whose
  `af` is the model's bit, as in B2/B3's logic forms. CF = OF = 0 on both sides; PF, ZF and SF
  come from the 8-bit result.
* The imm8 range: the encoder accepts `-128 ≤ v < 256` for an 8-bit immediate (`immFull .W8`,
  `inSU 8`) and writes `leBytes v 1`. Kraken truncates the 64-bit value to 8 bits, and the model
  reads that byte and sign-extends it to 64 bits before its 8-bit operation. All three agree on
  the low 8 bits (`rbAcc_leBytes`, `BitVec.ofInt_toInt`).

## Census count (`test/c2-narrowMem/`)

`NarrowMemCount.lean` is checked with `decide +kernel` in a copy of the C1 census project. The
copy is the `test/census/setup.sh` layout plus a `NarrowMemClassify` library for the light
classifier; `run.sh` does the same from a leanVM checkout. Program order: memcpy, memset,
xmss_verify, keccak_f, Hasher::update, Hasher::finalize, LayerSignature::read, wots_leaf.

| theorem | per program | total | plan |
|---|---|---|---|
| `narrowMem_count` (`countInstrs narrowMemB`) | 2, 2, 12, 0, 1, 2, 0, 27 | 46 | 46 |
| `movStore8_count` | 1, 1, 2, 0, 0, 0, 0, 6 | 10 | 10 |
| `movStore16_count` | 0, 0, 2, 0, 0, 0, 0, 3 | 5 | 5 |
| `movMI64_count` | 0, 0, 3, 0, 1, 0, 0, 7 | 11 | 11 |
| `movMI16_count` | 0, 0, 0, 0, 0, 0, 0, 1 | 1 | 1 |
| `movMI8_count` | 0, 0, 2, 0, 0, 0, 0, 4 | 6 | 6 |
| `movzx_count`: `movzx8RB` | 0, 1, 0, 0, 0, 0, 0, 0 | 1 | 3 + 1 in all |
| `movzx_count`: `movzx16RB` | all 0 | 0 | |
| `movzx_count`: `movzx8MB` | 1, 0, 0, 0, 0, 0, 0, 1 | 2 | |
| `movzx_count`: `movzx16MB` | 0, 0, 0, 0, 0, 0, 0, 1 | 1 | |
| `movzx_count`: `movzx8HB` | all 0 | 0 | |
| `aluMI8_count`: `xorMI8B` | 0, 0, 0, 0, 0, 2, 0, 2 | 4 | 4 |
| `aluMI8_count`: `cmpMI8B` | 0, 0, 2, 0, 0, 0, 0, 0 | 2 | 2 |
| `lea32_count` | 0, 0, 1, 0, 0, 0, 0, 2 | 3 | 2 + 1 |
| `narrowMem_disjoint` (`narrowMemB && (pilotB || lib7B)`) | all 0 | 0 | none in `S_pilot ∨ S_lib7` |
| `lib7_narrowMem_count` (`pilotB || lib7B || narrowMemB`) | 14, 14, 115, 413, 68, 49, 147, 343 | 1,163 | 1,117 + 46 |

There is no difference from the plan. The per-program total also agrees with a count of the
census rows of `test/census/results/raw-llvm.tsv` outside `S_pilot ∨ S_lib7`, using the B4 form
keys grouped by function: 2, 2, 12, 0, 1, 2, 0, 27. These are the 19 keys `mov a64 w8/w16
m[...],r8/r16`, `mov a64 w8/w16/w64 m[reg+...],imm`, `movzx8/16 ...`, `xor/cmp a64 w8
m[...],imm` and `lea a64 w32 ...`. Grouped by form, they give 10, 5, 11, 1, 6, 4 (movzx), 4
(xor), 2 (cmp) and 3 (lea). The theorems
compare counts, not the identity of the accepted instructions.

All eleven `#print axioms` lines report `[propext]`. Cost: 7.4 s user, 2.40 GB peak
(`/usr/bin/time lake env lean NarrowMemCount.lean`). The gate can fail: changing the last entry
of `narrowMem_count` to 26 makes the kernel reject the proof (`(kernel) application type
mismatch`).

`run.sh` was also run end to end, from leanVM PR #990's `formal/` tree into an empty work
directory: `timeout 3000 test/c2-narrowMem/run.sh <src990>/formal <workdir>` exits 0 in 80.9 s
wall. Setup prints `4cd020e3…` for `signatures-x86_64.s`, the census input. The build reports
`Build completed successfully (101 jobs).`, and the eleven theorems again report `[propext]`.
The check itself took 9.56 s user and 2.39 GB peak.

## New pieces (owned by B4)

| piece | file |
|---|---|
| `wrN n` (n-byte write over `wbMem`), `wml08/16_run`, `wme_size1/2_run`, `rml16_run`, `rme_size2_run`, `rgfi_size2_run` | `Model/Forms/NarrowMem/Mem.lean` |
| decode after any prefix scan (`fde_pre_modrm(_sib)_run`, `fde_pre_plain_run`), the scans `pre_none/rex/66_rex_run`, the two-byte stage `twobyte_modrm(_sib)_run` | `Model/Forms/NarrowMem/Decode.lean` |
| `mov_store8/16_exec_run` (`88`, `66 89`), `lea32_exec_run` (`8D` at size 4), `effaddr_imm_irrel` | `Model/Forms/NarrowMem/Store.lean` |
| `movmi8/16/64_exec_run` (`C6 /0`, `66 C7 /0`, `REX.W C7 /0` with memory) | `Model/Forms/NarrowMem/MovMI.lean` |
| `movzx_exec_run`, `operand_reg_run`, `operand_mem_run`, `dispatch_B6/B7` | `Model/Forms/NarrowMem/Movzx.lean` |
| `subFlags8`, `gpr_sub_spec_size1_run`, `gpr_xor_spec_size1_run`, `aluMem8`, `alu_ei_mem8_exec_run` | `Model/Forms/NarrowMem/Alu8.lean` |
| `n`-byte memory bridge: `store8/16_all`, `load8/16_all`, `MemAgree.loadN/storeN`, `R.of_storeN`, `frame_of_storeN`, `sim_storeN_rip`, `sim_storeN_flags_rip` | `Sim/Forms/NarrowMem/MemN.lean` |
| suffix-generic encoder shape for any ModRM memory form (`CShape`/`AShape`, `enc_ashape`; the plan's `memOperandSufAt` and `memOperandIdxSufAt` in one statement) | `Sim/Forms/NarrowMem/Enc.lean` |
| operand bundles: `operand_nosib`, `operand_sib`, `operand_bd`, `operand_bi`, and `operand_ix` (either operand at Kraken's `krAddrIx`, `OpAt`), `enc_ashape_ix` | `Sim/Forms/NarrowMem/Operand.lean`, `Fields.lean`, `OperandIx.lean` |
| REX bits (`rxv`, `rex_rxv`), `decode_one` (any `pre ∈ {[], [66]}`, optional REX, one-byte opcode with ModRM) | `Sim/Forms/NarrowMem/Fields.lean` |
| `enc_rr` (register `rm` operand), `decode_two` (`[REX] 0F op ModRM [SIB]`), `low8_okB` | `Sim/Forms/NarrowMem/TwoByte.lean` |

Library pieces used from other batches, by import and unchanged: B2 `get_low8`,
`status_from_result8`, `immK8_eq`, `rflagsMergeAF_logicFlags8`, `rgfi_size1_low/high_run`,
`dispatch_80_raw`, `grp1Chain_eq`; B6 `pre1_run`; the library's `write_user_rflags(_af)_run`,
`sim_flags_rip`, `sim_gpr_rip`, `instrSim_or`.

Depends on: B2 (as the plan says) and also B6, through
`import KrakenRefinement.Model.Forms.NopAlign.Prefix` in `Model/Forms/NarrowMem/Decode.lean`.
B6's `pre1_run` and `pf66` are the model's scan of one `66` prefix, which the `MovStore16` and
`MovMI16` decodes need; B6 is in the base commit, so this adds a merge-order dependency only.

## Costs

Measured with `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>`, with the
dependencies built:

| file | user s | sys s | peak RSS KB | lines |
|---|---|---|---|---|
| `Model/Forms/NarrowMem.lean` | 0.58 | 0.33 | 1,691,632 | 18 |
| `Model/Forms/NarrowMem/Alu8.lean` | 2.07 | 0.49 | 1,751,132 | 179 |
| `Model/Forms/NarrowMem/Decode.lean` | 4.32 | 0.39 | 1,779,620 | 229 |
| `Model/Forms/NarrowMem/Mem.lean` | 1.06 | 0.40 | 1,725,556 | 138 |
| `Model/Forms/NarrowMem/MovMI.lean` | 1.30 | 0.44 | 1,724,844 | 154 |
| `Model/Forms/NarrowMem/Movzx.lean` | 1.94 | 0.44 | 1,716,476 | 90 |
| `Model/Forms/NarrowMem/Store.lean` | 2.35 | 0.48 | 1,725,784 | 196 |
| `Sim/Forms/NarrowMem.lean` | 0.70 | 0.48 | 1,733,144 | 64 |
| `Sim/Forms/NarrowMem/AluMI8.lean` | 1.91 | 0.44 | 1,771,276 | 243 |
| `Sim/Forms/NarrowMem/Classify.lean` | 0.77 | 0.35 | 1,624,108 | 90 |
| `Sim/Forms/NarrowMem/Enc.lean` | 1.84 | 0.40 | 1,743,528 | 248 |
| `Sim/Forms/NarrowMem/Fields.lean` | 3.98 | 0.51 | 1,919,388 | 214 |
| `Sim/Forms/NarrowMem/Lea32.lean` | 1.03 | 0.48 | 1,745,880 | 64 |
| `Sim/Forms/NarrowMem/MemN.lean` | 1.27 | 0.52 | 1,732,576 | 252 |
| `Sim/Forms/NarrowMem/MovMI.lean` | 2.60 | 0.53 | 1,798,152 | 223 |
| `Sim/Forms/NarrowMem/MovStore.lean` | 1.53 | 0.50 | 1,767,648 | 138 |
| `Sim/Forms/NarrowMem/Movzx.lean` | 2.60 | 0.45 | 1,797,160 | 314 |
| `Sim/Forms/NarrowMem/Operand.lean` | 1.60 | 0.40 | 1,749,584 | 171 |
| `Sim/Forms/NarrowMem/OperandIx.lean` | 0.80 | 0.37 | 1,732,892 | 127 |
| `Sim/Forms/NarrowMem/Sound.lean` | 1.71 | 0.41 | 1,801,600 | 44 |
| `Sim/Forms/NarrowMem/TwoByte.lean` | 1.08 | 0.36 | 1,754,536 | 142 |
| `test/c2-narrowMem/NarrowMemCount.lean` (census project) | 7.42 | 0.46 | 2,400,236 | 97 |

Every file is under 60 CPU-s; the largest is 4.3 s user.
