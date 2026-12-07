# Stage C plan: from `S_pilot` to `S_xmss`

Inputs: the census (`doc/evidence/census.md`, `test/census/results/forms-llvm.tsv`), the pilot
recipe (`doc/evidence/pilot-bridge.md`) and the Stage C1 library (`KrakenRefinement/Model/Lib/`,
`KrakenRefinement/Sim/Lib/`).

## 1. What C1 delivers

| piece | files | used in (fully proved `InstrSimFor Enc.enc F`) |
|---|---|---|
| generic ALU step, register-register, both directions (`01`-style E-G under `alu_eg_rr_run`, `03`-style G-E under `alu_ge_rr_run`), for any ALU number `n` and a `gpr_arith_logic_spec` fact | `Model/Lib/AluRR.lean` | `XorRR`, `CmpRR` |
| ALU dispatch `09 21 29 31 39 85` (E-G) and `0B 23 2B 33 3B` (G-E) | `Model/Lib/AluDispatch.lean` | `XorRR` (31/33), `CmpRR` (39/3B); since round 1 also `AndRR` (21/23), `OrRR` (09/0B), `SubRR` (29/2B), section 1e; `85` has no user yet (B1's first step) |
| flag framework: `subFlags`, `logicFlags`, `updFlags`, `afMask`, `rflagsMergeAF`; `sub`/`xor`/`and`/`or` spec runs; `write_user_rflags` with an undefined AF bit taken from the choice source (`write_user_rflags_af_run`) | `Model/Lib/AluSpec.lean` | `XorRR` (undefined AF), `CmpRR` (all six flags); `and`/`or` spec runs since round 1 in `AndRR`/`OrRR` |
| Kraken flags: `FlagsAgree.upd`, `status_from_result`; post-state helpers `sim_gpr_flags_rip`, `sim_flags_rip` | `Sim/Lib/Flags.lean`, `Sim/Lib/Post.lean` | `XorRR`, `CmpRR` |
| encoder bytes for every `aluOp k` on two 64-bit registers (`enc_alu_rr`, both `swap` values) | `Sim/Lib/AluRR.lean` | `XorRR`, `CmpRR` |
| decode REX + one opcode byte without ModRM (`fde_rex_plain_run`) | `Model/Lib/Push.lean` | `PushR`, `MovRImm32` |
| push/stack: `dispatch_push` (symbolic `50..57`), `push_exec_run`, `push_step_plain`, `push_step_rex`; `insert_insert_ne` | `Model/Lib/Push.lean`, `Sim/Lib/Push.lean` | `PushR` |
| imm32 read (`rme_size4_run`), 32-bit zero-extending GPR write (`write_rgfi_size4_run`), `dispatch_movoi` (symbolic `B8..BF`), `movoi32_exec_run`, `movoi32_step_plain/rex`; `imm32_value` (Kraken's truncated `Int64` = the model's little-endian read) | `Model/Lib/MovImm.lean`, `Sim/Lib/MovImm.lean` | `MovRImm32` |
| Boolean classifiers with soundness, `progIn_of_all` | `Sim/Lib/Classify.lean`, `ClassifySound.lean`, `Lib.lean` | `S_pilot` (`pilotB_sound`), `S_lib` (`libB_sound`) |

`S_lib i := XorRR i ∨ CmpRR i ∨ PushR i ∨ MovRImm32 i` and `instrSim_lib : InstrSimFor Enc.enc
S_lib` (`Sim/Lib/Lib.lean`). The four forms cover 147 + 11 + 38 + 46 = 242 of the 1,819
instruction directives, so `S_pilot ∨ S_lib` covers 677 + 242 = 919.

Sections 1a to 1e record what each pass added; the "Effect on the batches" notes of earlier
passes are folded into section 2, which is the current assignment and the only one a batch agent
needs.

### 1a. Pass 2 additions (`S_lib2`)

Pass 2 added these pieces to the library. Each is used in at least one fully proved form, and
`S_lib2 i := S_lib i ∨ PopR i ∨ CmpRImm i ∨ LeaRip i ∨ MovLoadRip i ∨ MovRImm64 i` with
`instrSim_lib2 : InstrSimFor Enc.enc S_lib2` and `lib2B_sound` (`Sim/Lib/Lib2.lean`).

| piece | files | used in |
|---|---|---|
| pop: `dispatch_pop` (symbolic `58..5F`), `pop_exec_run`, `pop_step_plain/rex`; post helper `sim_gpr2_rip` (two GPR writes, then rip) | `Model/Lib/Pop.lean`, `Sim/Lib/Pop.lean` | `PopR` |
| 1-byte zero-extended read `rme_size1_run`, `rml08_run`; group 1 dispatch `dispatch_81_raw`/`dispatch_83_raw`, `grp1Chain_eq`, `grp1Num`; generic `alu_ei_r_run` (any ALU number and immediate size); sign extension of imm8/imm32 (`logext8`, `logext32`, `signExtend_ofInt8/32`); `alu83_r_run`, `alu81_r_run`; encoder bytes `enc_alu_ri` for every `aluOp k` with a 64-bit register other than rax | `Model/Lib/AluImm.lean`, `Sim/Lib/AluImm.lean` | `CmpRImm` |
| rip-relative effective address `effaddr_rip_run` (mod 00 rm 101, displacement read at pc+3, added to the end of the instruction); Kraken side `krAddrRip_eq`; `dispatch_8D_raw`, `lea_rip_run` | `Model/Lib/RipRel.lean`, `Sim/Lib/RipRel.lean` | `LeaRip`, `MovLoadRip` (via the pilot's `mov_load_core`) |
| imm64: `movoi64_step` (`REX.W B8+r io`), `dispatch_C7_raw`, `movmi64_r_run` (`REX.W C7 /0 id`, sign-extended) | `Model/Lib/MovImm64.lean`, `Sim/Lib/MovImm64.lean` | `MovRImm64` |

Kernel counts (`test/census/DecideCost.lean`, `lib2_count`, `decide +kernel`, axioms
`[propext]`): `PopR` 34, `CmpRImm` 34, `LeaRip` 2, `MovLoadRip` 8, `MovRImm64` 8, so 86 new
instructions; `S_pilot ∨ S_lib2` covers 1,005 of the 1,819 instruction directives (per program
10, 10, 91, 363, 64, 45, 145, 277). The classifiers overlap neither `pilotB` nor `libB`.

### 1b. Pass 3 additions (`S_lib3`)

| piece | files | used in |
|---|---|---|
| ModRM decode without REX `fde_modrm_run` (opcode + ModRM, no prefix, no SIB; the twin of `fde_rex_modrm_run`); operand size 4 `select_operand_size_norexw`; 32-bit register reads `rgfi_size4_run`, `operand_rm_reg4_run`; the two ALU handlers at size 4 and mod = 11 after decode, for any prefix count, `alu_eg_rr32_exec_run`/`alu_ge_rr32_exec_run` (generic in the ALU number, zero-extending write `aluWrite32`/`aluWriteGE32`) | `Model/Lib/AluRR32.lean` | `XorRR32` |
| 32-bit logic flags `logicFlags32`, `gpr_xor_spec_size4_run` (`gpr_arith_logic_spec 4 5`), `rflagsMergeAF_logicFlags32`, `sf_spec32_eq`, `zf_spec32_eq`, `pf32_eq` | `Model/Lib/AluSpec32.lean` | `XorRR32` |
| encoder bytes `enc_alu_rr32` for every `aluOp k` on two 32-bit registers (optional REX `rexOpt`, both `swap` values); `alu32_decode` (all 256 register pairs); `alu32_fetch` (the decode with or without REX, giving the REX value and prefix count for the exec lemmas); Kraken `get_low32`, `status_from_result32` (PF of a 32-bit result) | `Sim/Lib/AluRR32.lean` | `XorRR32` |

`S_lib3 i := S_lib2 i ∨ XorRR32 i`, `instrSim_lib3`, `lib3B` (light `Classify.lean`) and
`lib3B_sound` (`Sim/Lib/Lib3.lean`). Kernel count (`test/census/DecideCost.lean`, `lib3_count`,
axioms `[propext]`): `XorRR32` covers all 25 `xor r32, r32` instructions, so `S_pilot ∨ S_lib3`
covers 1,030 of 1,819 (per program 12, 12, 97, 363, 65, 47, 147, 287).

### 1c. Pass 4 additions (`S_lib4`)

| piece | files | used in |
|---|---|---|
| 8-bit register write: `mergeLow8 old b` (`changeSlice_bits old 0 8 b`), `write_rgfi_size1_run` (operand size 1, `wr08` for any REX byte or an index below 4 without REX: bits 0..7 replaced, the rest kept; the ah..bh path is excluded by hypothesis); two-byte opcode with ModRM after the one-byte stage (`setcc_exec_run`, generic in the length `L` and prefix count, so it serves `fde_plain_run` and `fde_rex_plain_run` with opcode `0F`); `dispatch_setcc` (`0x90..0x9F`, symbolic); `cond_spec_lowNibble`, `setcc_cond_run` (the condition reads only the opcode's low nibble, so the pilot's `jcc_cond_run`/`ccHolds` serve setcc and, later, cmovcc `0x40..0x4F`) | `Model/Lib/Setcc.lean` | `SetccR` |
| Kraken side of the merge: `mergeLow8_eq : mergeLow8 old b = old.replaceLow b` (Kraken's `Reg64s.set` on `.low r .W8`); encoder bytes `enc_setcc` (`setccRex d ++ [0F, 90+cc, modrm 3 0 r]`, REX `40` for spl..dil, `41` for r8b..r15b); `setcc_decode` (all 16 registers) | `Sim/Lib/Setcc.lean` | `SetccR` |

`S_lib4 i := S_lib3 i ∨ SetccR i` with `SetccR i := ∃ aw cc d, i = .regular aw .W8 (.setcc cc
(.reg (.low d .W8)))`, `instrSim_lib4`, `lib4B` (light `Classify.lean`) and `lib4B_sound`
(`Sim/Lib/Lib4.lean`). Kernel count (`lib4_count`, axioms `[propext]`): `S_pilot ∨ S_lib4`
covers 1,031 of 1,819 (per program 12, 12, 98, 363, 65, 47, 147, 287; the one `sete %al` is in
xmss_verify).

### 1d. Pass 5 additions (`S_lib5`, `S_lib6`)

| piece | files | used in |
|---|---|---|
| no-REX opcode + ModRM + SIB decode (`fde_modrm_sib_run`, the twin of `fde_rex_modrm_sib_run`); `mov r32, m32` after decode (`mov_load32_exec_run`: `x86_mov_op_en_rm` at operand size 4 with a memory operand, generic in the prefix length `L`, prefix count, REX value without REX.W, SIB byte and the `x86_effective_addr` run; 4-byte read `rme_size4_run` at the effective address, zero-extending write) | `Model/Lib/MovLoad32.lean` | `MovLoad32` |
| generic memory operand `memOperandAt`: the pilot's `memOperand` for a prefix `pre` of any length and any REX value `rx`, with the decoded ModRM/SIB fields as hypotheses (`modrm_rm32`, `modrm_sib32`, `modrm_reg32`, `rx32_facts` discharge them for the optional-REX prefix `rex32 r b`); `bytes_after`; encoder bytes `enc_mov_load32` (`MemShape` after `rex32 d b ++ [8B]`, every hint); Kraken 4-byte load `load32_all`, `MemAgree.load4`, `rbAcc4_ofBytes`; `mov_load32_finish` (decode result + effective address to the post-state) | `Sim/Lib/MovLoad32.lean` | `MovLoad32` (and `MovStore32` for `memOperandAt`) |
| 4-byte store, model side: `wr32` (4-byte twin of `wr64`), `getElem?_wr32_self/_of_ne`, `wml32_run`, `wme_size4_run`, `address_aligned_p4_run'`; `mov m32, r32` after decode (`mov_store32_exec_run`, generic like `mov_load32_exec_run`) | `Model/Lib/MovStore32.lean` | `MovStore32` |
| 4-byte store, Kraken side: `store32_all`, `toBytes4_toBitVec`, `MemAgree.store4`, `mem_storeInt4`, `CodeAt.store4`, `R.of_store4`, `sameDom_store4`, `frame_of_store4`, `sim_store4_rip` (the 4-byte twins of the pilot's 8-byte store bridge) | `Sim/Lib/Store32.lean` | `MovStore32` |
| encoder bytes `enc_mov_store32` (`MemShape` after `rex32 r b ++ [89]`), `mov_store32_finish` | `Sim/Lib/MovStore32.lean` | `MovStore32` |

`S_lib5 i := S_lib4 i ∨ MovLoad32 i` with `MovLoad32 i := ∃ d b e, i = .regular .W64 .W32 (.mov
(.reg (.low d .W32)) (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))`, `instrSim_lib5`, `lib5B`
(light `Classify.lean`) and `lib5B_sound` (`Sim/Lib/Lib5.lean`). Kernel count (`lib5_count`,
axioms `[propext]`): `S_pilot ∨ S_lib5` covers 1,036 of 1,819 (per program 12, 12, 99, 363, 65,
47, 147, 291; `countInstrs movLoad32B` = 1 in xmss_verify, 4 in wots_leaf).

`S_lib6 i := S_lib5 i ∨ MovStore32 i` with `MovStore32 i := ∃ r b e, i = .regular .W64 .W32 (.mov
(.mem ⟨some (.reg b), none, e⟩) (.regOrMem (.reg (.low r .W32))))`, `instrSim_lib6`, `lib6B` and
`lib6B_sound` (`Sim/Lib/Lib6.lean`). Kernel count (`lib6_count`, axioms `[propext]`):
`S_pilot ∨ S_lib6` covers 1,044 of 1,819 (per program 12, 12, 102, 363, 65, 47, 147, 296;
`countInstrs movStore32B` = 3 in xmss_verify, 5 in wots_leaf).

### 1e. Round 1 additions (`S_lib7`, rip-relative address for any prefix length)

| piece | files | used in |
|---|---|---|
| `and`, `or`, `sub` on two 64-bit registers in both encodings (`REX.W 21/23`, `09/0B`, `29/2B`): `AndRR`, `OrRR`, `SubRR`, Kraken effects `and_instrEffect`, `or_instrEffect`, `sub_instrEffect`; they exercise `dispatch_21/23/09/0B/29/2B`, `gpr_and_spec_8_run`, `gpr_or_spec_8_run` (unused before) and `gpr_sub_spec_8_run` with a register write | `Sim/Lib/AluRR64.lean` | `AndRR`, `OrRR`, `SubRR` |
| `effaddr_rip_at_run`: `[rip + disp32]` with the disp32 at `pc + L` for any `L`, address `pc + (L + 4) + disp`; `effaddr_rip_run` is now its `L = 3` instance (statement unchanged) | `Model/Lib/RipRelAt.lean` | `LeaRip`, `MovLoadRip` (through `effaddr_rip_run`); `L = 2` is `call [rip + GOT]` (`ff 15 disp32`, B5) |

`S_lib7 i := S_lib6 i ∨ AndRR i ∨ OrRR i ∨ SubRR i`, `instrSim_lib7`, `lib7B` (light
`Classify.lean`) and `lib7B_sound` (`Sim/Lib/Lib7.lean`). Kernel count (`lib7_count`, axioms
`[propext]`): `S_pilot ∨ S_lib7` covers 1,117 of 1,819 (per program 12, 12, 103, 413, 67, 47, 147,
316). The census rerun reports the same: `in S_pilot: 677; in S_lib7: 440`
(`test/census/results/summary-llvm.txt`), with per-row (`lib`) and per-form (`in_S_lib7`)
columns.

The one library lemma still without a user is `dispatch_85` (`test r/m64, r64`); proving
`TestRR64` with it is B1's first step (section 2).

## 2. Batches

Rules shared by all batches:

* A batch owns only the directories `KrakenRefinement/Sim/Forms/<B>/` and
  `KrakenRefinement/Model/Forms/<B>/` (names below) plus its root modules
  `Sim/Forms/<B>.lean`, `Model/Forms/<B>.lean`. It never edits `Sim/Lib`, `Model/Lib`, the pilot
  files, `Sim.lean`, `Model.lean` or `KrakenRefinement.lean`; the C3 integrator adds the two
  import lines per batch.
* Every new library piece has exactly one owner batch (its "New pieces (owned)" line) and lives
  in that batch's directories. A batch that needs another batch's piece names it in its
  "Depends on" line and imports the owner's file after the owner's merge; it never re-proves it.
  Nothing in a "Library used" line is to be re-proved: it exists in `Sim/Lib`, `Model/Lib` or the
  pilot, under the name given.
* Two-byte opcodes (`0F xx`): `setcc_exec_run` is already generic in the REX byte, the length
  `L` and the prefix count, but it is one monolithic handler lemma for `0F 90..9F`. It is a
  template, not a reusable piece: each batch writes one handler lemma per two-byte opcode it
  needs, after that template, and owns it (B1: `0F 40..4F` cmovcc and `0F AF` imul; B2: `0F AD`
  shrd; B4: `0F B6`/`0F B7` movzx). No batch owns a shared "two-byte decode" piece.
* Logic ALU forms: `instrSim_xorRR`, `instrSim_andRR` and `instrSim_orRR` (and the `*_instrEffect`
  lemmas beside them) are the same proof up to the operator, the ALU number, the encoder opcode,
  the two dispatch lemmas and the spec run. B1 factors a core generic in those (in its own
  `Sim/Forms/AluReg/LogicCore.lean`) before `TestRR64`/`AluRR32`, and uses it for its logic forms;
  B3 follows the same factoring for its memory `xor` instead of copying the block again.
* Declaration names: a batch puts its declarations in the namespaces
  `KrakenRefinement.Sim.<B>` and `KrakenRefinement.Model.<B>` (e.g.
  `KrakenRefinement.Model.AluImm.gpr_and_spec_1_run`), so two batches cannot collide with each
  other or with the library when C3 imports all of them.
* A batch exports, in `Sim/Forms/<B>.lean`: `S_<b> : Instr → Prop` (a disjunction of its form
  predicates; this is the brief's `S_batchN`), `instrSim_<b> : InstrSimFor Enc.enc S_<b>` (by
  `instrSim_or`; the brief's `instrSim_batchN`), and in a light file
  `Sim/Forms/<B>/Classify.lean` (imports only `Kraken.X64.Semantics`) a Boolean mirror `<b>B`
  with `<b>B_sound : <b>B i = true → S_<b> i` in `Sim/Forms/<B>/Sound.lean`.
* A form predicate must be proved for every register, every hint (`StepSimFor` quantifies over
  hints) and every value: the census rows show only the registers that occur. The predicates
  below fix width and operand kinds, never register names or immediate values (the exceptions,
  `rax` in `CmpRaxImm` and `none` in `NopAlign`, are stated).
* Every file elaborates in under 60 CPU-s (measured with `/usr/bin/time lake env lean`); no
  `sorry`, `native_decide`, `bv_decide`, new axioms.

Notation: `R64 r` is `.reg (.low r .W64)`, `R32 r` is `.reg (.low r .W32)`, `R8 r` is
`.reg (.low r .W8)` (ah..bh are excluded by the predicate where the encoder forbids REX with them);
`M m` is `.regOrMem (.mem m)`; `BD b e` is `⟨some (.reg b), none, e⟩`; `BI b x s e` is
`⟨some (.reg b), some ⟨x, s⟩, e⟩`; `RIP e` is `⟨some .rip, none, e⟩`. `aw` is free unless
stated. The encodings listed are all those `Enc.enc` can emit for the predicate, over all hints.
The "instr." column counts the census instructions (`forms-llvm.tsv`) the predicate covers that
are in neither `S_pilot` nor `S_lib7`.

Dependency summary: B1, B2, B3, B5 and B6 depend on nothing beyond C1 and can start at once. B4
depends on B2 (the 8-bit register read and the 8-bit logic spec runs, see B2's owned pieces); it
is the smallest batch, so it can start with its other forms and take B2's two pieces last.

### B1 `AluReg`: register-register `test`, 32-bit ALU, moves, `cmovcc`, `imul` (Sim/Forms/AluReg, Model/Forms/AluReg)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `TestRR64` | `.regular aw .W64 (.test (.reg (.low d .W64)) (.regOrMem (R64 r)))` (first operand as `RegOrMem`) | 8 | `REX.W 85 /r` mod 11 (no G-E twin) |
| `AluRR32 op` for op ∈ {or, add, test} | `.regular aw .W32 (op (R32 d) (.regOrMem (R32 r)))` (`test`: first operand as `RegOrMem`) | 3+2+2 | `09/01/85 /r` mod 11 with optional `REX.R/REX.B`; G-E twins `0B/03` under `swap` (`test` has none) |
| `MovRR64` | `.regular aw .W64 (.mov (R64 d) (.regOrMem (R64 r)))` | 171 | `REX.W 89 /r`, `REX.W 8B /r` (swap) |
| `MovRR32` | `.regular aw .W32 (.mov (R32 d) (.regOrMem (R32 r)))` | 13 | `89 /r`, `8B /r`, optional REX |
| `Cmov64` | `.regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))` | 9 | `REX.W 0F 4x /r` |
| `Imul64` | `.regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (R64 r)))` (no explicit destination: Kraken writes `src1`) | 5 | `REX.W 0F AF /r` |

* Library used: `alu_eg_rr_run` (E-G, any ALU number), `dispatch_85` (first step: `TestRR64`,
  which gives it its first user), `AluSpec` (`gpr_and_spec_8_run` for `test` = ALU 7 with the and
  flags and no write; `logicFlags`, `rflagsMergeAF_logicFlags`, `write_user_rflags_af_run`),
  `alu_eg_rr32_exec_run`/`alu_ge_rr32_exec_run`, `alu32_fetch`, `enc_alu_rr32`, `AluSpec32`
  (`logicFlags32`, `sf_spec32_eq`, `zf_spec32_eq`, `pf32_eq`), `fde_modrm_run`,
  `fde_rex_modrm_run`, `write_rgfi_size4_run`, `setcc_exec_run` (as the template only),
  `cond_spec_lowNibble`, pilot `jcc_cond_run`/`ccHolds`, `Flags`, `Post`, `add_decode`,
  `alu_rr_bytes`.
* New pieces (owned): encoder lemma for `Enc.testOp` on two registers (64 and 32 bit); size-4
  spec runs `gpr_or_spec_4_run`, `gpr_and_spec_4_run` (logic, `logicFlags32`) and
  `gpr_add_spec_4_run` (32-bit add flags, the size-4 twin of the pilot's add flags); the mov
  handler at mod 11 (`x86_mov_op_en_mr`/`_rm` with a register operand, sizes 8 and 4, dispatch
  `89`/`8B` with the mod-11 path); the logic-op core (see the shared rules); one two-byte handler
  lemma per opcode after the `setcc_exec_run` template: `0F 40..4F` (`x86_cmovcc`, condition
  symbolic) and `0F AF` (`x86_imul_op_en_rm` at size 8).
* Model lemmas expected: one `*_rr_run` per handler (mov at size 4/8, cmovcc, imul), flags for
  imul: the model leaves SF/ZF/AF/PF undefined and so does Kraken (`undefined` four times,
  demonic), CF = OF = signed overflow on both sides; check before starting.
* Depends on: nothing beyond C1. Size: 213 instructions.

### B2 `AluImm`: register-immediate ALU, unary, shifts (Sim/Forms/AluImm, Model/Forms/AluImm)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `AluRI64 op` op ∈ {add, sub, and} | `.regular aw .W64 (op (R64 d) (.imm e))`, any `d` | 26+6+2 | `REX.W 83 /k ib`, `REX.W 81 /k id`, `REX.W 05+8k id` (rax, under `imm := long` and `acc`) |
| `CmpRaxImm` | `.regular aw .W64 (.cmp (.reg (.low .rax .W64)) (.imm e))` (the `d ≠ rax` case is `CmpRImm` in `S_lib2`) | 1 | `REX.W 83 /7 ib`, `REX.W 81 /7 id`, `REX.W 3D id` |
| `AluRI32 op` op ∈ {cmp, or} | `.regular aw .W32 (op (R32 d) (.imm e))` | 1+1 | `83 /k ib`, `81 /k id`, `05+8k id` (eax), optional REX |
| `AluRI8 op` op ∈ {test, and} | `.regular aw .W8 (op (R8 d) (.imm e))` (`test`: `.reg` as `RegOrMem`) | 4+2 | `F6 /0 ib`, `A8 ib` (al), `80 /4 ib`, `24 ib` (al), REX for spl..dil |
| `Not64`, `Inc64`, `Inc8` | `.regular aw .W64 (.not (R64 d))`, `.regular aw .W64 (.inc (.reg (.low d .W64)))`, `.regular aw .W8 (.inc (.reg (.low d .W8)))` | 50+6+1 | `REX.W F7 /2`, `REX.W FF /0`, `FE /0` |
| `ShiftI w op` op ∈ {rol, shr, shl}, w ∈ {64, 32, 8} | `.regular aw w (op (.reg (.low d w)) (.imm8 e))` | 58+16+1+4+2+1 = 82 (rol 64: 58; shr 64: 16; shl 64: 1; shr 32: 4; shl 32: 2; shl 8: 1) | `C1 /k ib`, `D1 /k` (count 1 under default), `C0`/`D0` for 8-bit |
| `ShiftCL64 op` op ∈ {shr, shl} | `.regular aw .W64 (op (R64 d) .cl)` | 4+2 | `REX.W D3 /k` |
| `Shrd64` | `.regular aw .W64 (.shrd (R64 d) (.low r .W64) .cl)` | 2 | `REX.W 0F AD /r` |

* Library used: `alu_ei_r_run` (any ALU number, imm8 or imm32), `alu83_r_run`, `alu81_r_run`,
  `dispatch_81_raw`/`dispatch_83_raw`, `grp1Chain_eq`, `grp1Num`, `enc_alu_ri` (`d ≠ rax`),
  `logext8`/`logext32`/`signExtend_ofInt8/32`, `rme_size1_run`/`rml08_run` (imm8 and shift count
  reads), `rme_size4_run`, `fde_rex_plain_run` (accumulator forms), `fde_modrm_run` and
  `fde_rex_modrm_run`, `write_rgfi_size4_run`, `write_rgfi_size1_run`/`mergeLow8_eq` (8-bit
  write), `AluSpec` (`gpr_and_spec_8_run`, `gpr_sub_spec_8_run`, `subFlags`, `logicFlags`),
  `AluSpec32`, `setcc_exec_run` (as the template for `0F AD`), `Flags`, `Post`.
* New pieces (owned): the accumulator forms (`REX.W 05+8k id`, `3D id`, `05+8k id` at size 4,
  `A8 ib`, `24 ib`: decode without ModRM plus the imm read, encoder lemma for the `acc` hint); the
  8-bit register read `rr08` through `rgfi_size 1` with the REX/no-REX split (also used by B4);
  8-bit logic spec runs `gpr_and_spec_1_run`, `gpr_xor_spec_1_run` with the 8-bit
  `logicFlags8` (the xor one is for B4's `xor m8, imm8`); `gpr_add_spec_8_run` (64-bit add flags
  from the pilot's add, if not reusable directly) and size-4 `cmp`/`or` spec runs; group-1 at size
  4 and at size 1 (`80`); group 2 (`C0 C1 D0 D1 D3`), group 3 (`F6 F7`), group 5 (`FE FF`)
  dispatch with the `/digit` symbolic; flags: `inc` (CF kept), `not` (none), `rol`
  (CF/OF only, OF defined for count 1), `shr`/`shl` (Kraken: AF `undefined`, OF defined only for
  count 1, flags unchanged for count 0; model: x86isa's rules, compared per op before proving),
  `shrd`; the two-byte handler lemma for `REX.W 0F AD /r` mod 11 (`x86_shld_shrd` with the count
  in `cl`) after the `setcc_exec_run` template.
* Depends on: nothing beyond C1. Size: 190 instructions.

### B3 `MemAlu`: 64-bit memory `xor` and 64-bit `lea` (Sim/Forms/MemAlu, Model/Forms/MemAlu)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `XorMR64` | `.regular .W64 .W64 (.xor (.mem (BD b e)) (.regOrMem (R64 r)))` | 104 | `REX.W 31 /r` mod 00/01/10, SIB for rsp/r12, no mod 00 for rbp/r13 |
| `XorRM64` | `.regular .W64 .W64 (.xor (R64 d) (M m))`, `m` ∈ {`BD b e`, `BI b x s e`} | 23+2 | `REX.W 33 /r` with the same address variants, SIB with index |
| `Lea64` | `.regular .W64 .W64 (.lea (.low d .W64) m)`, `m` ∈ {`BD b e`, `BI b x s e`} (the `RIP e` shape is `LeaRip` in `S_lib2`) | 67+6 | `REX.W 8D /r` (base+disp and base+index shapes) |

* Library used: the pilot's REX.W memory operand (`memOperand`, `MemShape`, `Model/EffAddr`,
  `MovLoadSib`, `MovIdx`, `fde_rex_modrm_sib_run`), the 8-byte store bridge (`wr64`,
  `MemAgree.store`, `R.of_store`, `frame_of_store`, `Sim/Bridge/Mem`), `load64_all`,
  `MemAgree.load`, `AluSpec` (`gpr_xor_spec_8_run`, `logicFlags`, `write_user_rflags_af_run`),
  `dispatch_31`/`dispatch_33` (register forms; the memory path needs their mod ≠ 11 twins),
  `dispatch_8D_raw`, `Flags`, `Post`.
* New pieces (owned): the E-G ALU step with a memory `rm` at size 8 (read-modify-write:
  `x86_operand_from_modr_m_and_sib_bytes` at the effective address, then
  `x86_operand_to_reg/rm` writing memory), the G-E ALU step with a memory source, `lea` at size 8
  for base+disp and base+index (`x86_lea` after `x86_effective_addr` with a register base).
* Depends on: nothing beyond C1. Size: 202 instructions.

### B4 `NarrowMem`: 8/16-bit memory, `mov m, imm`, `movzx`, 8-bit memory ALU, 32-bit `lea` (Sim/Forms/NarrowMem, Model/Forms/NarrowMem)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `MovStoreW w` w ∈ {8, 16} | `.regular .W64 w (.mov (.mem m) (.regOrMem (.reg (.low r w))))`, `m` ∈ {`BD`, `BI`} | 10+5 | `88 /r` (REX for sil..dil), `66 89 /r` |
| `MovMI w` w ∈ {64, 16, 8} | `.regular .W64 w (.mov (.mem (BD b e)) (.imm c))` | 11+1+6 | `REX.W C7 /0 id` (sign-extended imm32 after the displacement), `66 C7 /0 iw`, `C6 /0 ib` |
| `Movzx8to32`, `Movzx16to32` | `.regular .W64 .W32 (.movzx (R32 d) src)` with `src : RegOrMem .W8/.W16`, register or `BD`/`BI` memory | 3+1 | `0F B6 /r`, `0F B7 /r` |
| `AluMI8 op` op ∈ {cmp, xor} | `.regular .W64 .W8 (op (.mem m) (.imm e))`, `m` ∈ {`BD`, `BI`} | 2+4 | `80 /7 ib`, `80 /6 ib`, optional REX.X/REX.B |
| `Lea32` | `.regular .W64 .W32 (.lea (.low d .W32) m)`, `m` ∈ {`BD`, `BI`} | 2+1 | `8D /r`, optional REX; the 64-bit address truncated to 32 bits |

* Library used: `memOperandAt` (optional-REX base+disp operand, any prefix `pre`: `66`, a REX
  byte, or a longer `pre` ending in `0F` for two-byte opcodes; it serves only the forms whose
  instruction ends at the displacement: `MovStoreW`, the memory `Movzx*`, `Lea32`), `modrm_rm32`/`modrm_sib32`/
  `modrm_reg32`/`rx32_facts` (the decode-fact pattern), `fde_modrm_run`, `fde_modrm_sib_run`,
  `mov_load32_exec_run`/`mov_store32_exec_run` (the templates for the narrow load/store handlers),
  the 4-byte bridges `Sim/Lib/Store32.lean` and `load32_all`/`MemAgree.load4` (the templates for
  1 and 2 bytes; `memKey_add_inj`, `getElem?_wbMem_*` are already generic in `n ≤ 8`),
  `rme_size1_run`, `rme_size4_run`, `logext32`, `write_rgfi_size4_run`, `setcc_exec_run` (as
  the template for `0F B6/B7`), `AluSpec` (`gpr_sub_spec_8_run` pattern), `Flags`, `Post`.
* New pieces (owned): 1- and 2-byte memory loads and stores on both sides (`wr8`/`wr16` over
  `wbMem`, `wme_size 1/2`, `rme_size 1/2` at an address, `load8_all`/`load16_all`,
  `Mem.storeInt _ _ 1/2`, and the `MemAgree`/`R`/`frame`/`sim_store*_rip` twins of
  `Sim/Lib/Store32.lean` at n = 1, 2); the optional-REX base+index memory operand
  (`memOperandIdxAt`: the pilot's `MovIdx` pattern generalised to any prefix and REX value, the
  index twin of `memOperandAt`); suffix-generic memory operands for the forms with an immediate
  after the displacement (`MovMI`, 18 instructions, and `AluMI8`, 6): `memOperandAt` and
  `memOperandIdxAt` cannot be instantiated there, because `MemShape` says the instruction ends
  right after the displacement and evaluates `e` over `<a, a + bs.length>`, so B4 proves twins
  for the shape `pre ++ modrm :: sib ++ disp ++ suf` with `e` evaluated over the whole instruction
  (`suf` the imm8/16/32) and the ModRM reg field a `/digit` (`memOperandSufAt`,
  `memOperandIdxSufAt`); the 16-bit register read through `rgfi_size 2` (for `MovStoreW 16`); the
  `66` operand-size prefix decode and the imm16 read; the
  `REX.W C7 /0` memory handler with an imm32 after a displacement; the `movzx` handlers (size-1/2
  read, zero-extending 32-bit write); the 8-bit `sub` spec run for `cmp m8, imm8`
  (`gpr_sub_spec_1_run`); `lea` at size 4 (truncation, optional REX).
* Depends on: B2's `rr08` (for `MovStoreW 8` and the register form of `Movzx8to32`) and B2's
  `gpr_xor_spec_1_run`/`logicFlags8` (for `xor m8, imm8`). Size: 46 instructions.

### B5 `Control`: `jmp rel`, indirect `call` (Sim/Forms/Control, Model/Forms/Control)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `JmpRel` | `.regular aw w (.jmp (.rel e))` | 12 | `EB rel8`, `E9 rel32` |
| `CallReg` | `.regular aw .W64 (.call (.reg (.low r .W64)))` | 12 | `FF /2` mod 11, optional REX.B |
| `CallGot` | `.regular .W64 .W64 (.call (.mem (RIP e)))` | 11 | `FF /2` mod 00 rm 101 disp32, no REX (`ff 15 disp32`) |

* Library used: `effaddr_rip_at_run` with `L = 2` (the GOT slot address; `krAddrRip_eq` on the
  Kraken side), `rme_size8_run`/`load64_all`/`MemAgree.load` for the slot read, `fde_plain_run`,
  `fde_modrm_run`, `fde_rex_modrm_run`, pilot `Call` (return-address push, `R.of_store`,
  `frame_of_store`, `CanonSucc` for the target), pilot `Jcc` (rel8/rel32 target arithmetic).
* New pieces (owned): `jmp` rel8/rel32 model steps (`EB`, `E9`); the group-5 `FF /2` dispatch
  and its register and memory paths (`x86_call_ff_2_op_en_m`), and `x86_near_jmp_op_en_d` for `EB`/`E9`.
* The GOT slot must be inside Kraken's data memory for Kraken's load to succeed (`Effects.All`
  is `False` otherwise, so the obligation holds), and inside `R`'s memory agreement for the
  model read.
* Depends on: nothing beyond C1. Size: 35 instructions.

### B6 `NopAlign`: alignment padding (Sim/Forms/NopAlign, Model/Forms/NopAlign)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `NopAlign` | `.regular aw w (.nopalign a none)`: no fill byte (all 16 census rows are `nopalign 16, none`) | 16 (14 non-empty) | `alignBytes h.nops addr a none = nops h.nops n`: `n / m` NOPs of `m` bytes then one of `n % m` bytes, `m` = 10 (LLVM style) or 11 (GNU style); the NOPs are `nop1 1..11`: `90`, `66 90`, `0F 1F /0` with mod 00/01/10 (SIB for 5, 6 and 8 to 11 bytes), with prefixes `66`, `66 2E` or `66 66 2E` |

* An explicit fill `some p` is not in the predicate: for `p ≠ 0x90` (and for `0x90` under the
  LLVM style) `alignBytes` returns `List.replicate n p`, which is code the CPU executes while
  Kraken's step for `nopalign` is `next s` (issue I-4, Kraken #303; `NopAlignFill` in
  `Statement/Align.lean`). `some 0x90` would be provable (its bytes are NOPs in both styles) but
  does not occur, so it is left out to keep the predicate simple.
* The model executes the padding as several instructions, so the proof uses `n > 1` model steps
  (`InstrSimFor` allows any `n`). The Kraken side is the identity on data.
* An empty padding (`n = 0`) gives `bs = []`, whose length cannot equal `instrSize k ≥ 1`
  (`instrSize_pos`), so `Encodable` (a premise of `InstrSimFor`) is false there and that case is
  closed by contradiction. The two empty `nopalign`s are in the predicate; what they block is
  `Encodable` for their programs (section 4).
* New pieces (owned): the decode of every NOP form `nop1` can emit (`0F 1F` is a two-byte opcode
  with a ModRM memory operand that is decoded but not accessed); a loop lemma over the NOP list.
* Depends on: nothing. Size: 16 directives.

### Coverage

Each census form belongs to exactly one set below (the rows above); counts are from
`test/census/results/forms-llvm.tsv` (`in_S_pilot`, `in_S_lib7` columns) and the kernel counts.

| set | instr. directives |
|---|---|
| `S_pilot` | 677 |
| `S_lib7` (C1 library, passes 1 to 5 and round 1) | 440 (242 + 86 + 25 + 1 + 5 + 8 + 73) |
| B1 `AluReg` | 213 |
| B2 `AluImm` | 190 |
| B3 `MemAlu` | 202 |
| B4 `NarrowMem` | 46 |
| B5 `Control` | 35 |
| B6 `NopAlign` | 16 (14 non-empty) |
| total | 1,819 |

Form-by-form: every row of `forms-llvm.tsv` with `in_S_pilot = none` and `in_S_lib7` ≠ `all`
appears in exactly one batch table above (the 1 remaining row of `cmp a64 w64 r64,imm:int`, with
`in_S_lib7 = 34/35`, is `CmpRaxImm`). The C3 integrator re-checks this with the classifiers
(`countInstrs` per program, the `DecideCost.lean` pattern).

## 3. Assembly of `S_xmss` and the C3 membership check

```lean
def S_xmss (i : Instr) : Prop :=
  S_pilot i ∨ S_lib7 i ∨ S_aluReg i ∨ S_aluImm i ∨ S_memAlu i ∨ S_narrowMem i ∨ S_control i ∨
    S_nopAlign i
theorem instrSim_xmss : InstrSimFor Enc.enc S_xmss :=
  instrSim_or instrSim_pilot <| instrSim_or instrSim_lib7 <| instrSim_or instrSim_aluReg <| …
theorem stepSim_xmss : StepSimFor Enc.enc S_xmss := stepSim_of_instrSim instrSim_xmss
```

Membership (`ProgIn S_xmss p` for each of the eight programs):

* `xmssB i := pilotB i || lib7B i || aluRegB i || …` in a light module (imports only Kraken and the
  batches' `Classify.lean`); `xmssB_sound : xmssB i = true → S_xmss i` by cases from the
  per-batch soundness lemmas (pattern: `pilotB_sound`, `libB_sound`, `lib2B_sound` … `lib7B_sound`).
* `progIn_of_all xmssB_sound (h : allInstrs xmssB p = true) : ProgIn S_xmss p`
  (`Sim/Lib/ClassifySound.lean`); `allInstrs` also checks `popToRspB` (none in the corpus).
* `h` by `decide +kernel` on the concrete program. Plain `decide` hits `maxRecDepth` in the
  elaborator on keccak_f (615 instructions); `decide +kernel` checks it in the kernel. Measured
  (`test/census/DecideCost.lean`, `/usr/bin/time lake env lean`): all eight programs,
  `countInstrs pilotB` and `allInstrs (fun _ => true)`, 2.20 s user in total against 0.38 s for
  the imports alone, so about 1.8 CPU-s for the eight checks, peak RSS 1.98 GB; axioms
  `[propext]`. With the seven `lib*_count` theorems added the file takes 13.0 s user (2.3 GB), so
  one count over all eight programs with a disjunction of up to 30 classifiers costs about 1.5
  CPU-s. The classifier is a pattern match per instruction, so a classifier with 8 batch
  disjuncts costs a small multiple of `pilotB`'s; no `native_decide`.
* `ProgIn S_xmss p` is decidable this way for all eight programs, xmss_verify and wots_leaf
  included: `ProgIn` constrains the forms only, not sizes, and `NopAlign` contains the empty
  `nopalign`s. The hypothesis that fails for those two programs is `Encodable` (section 4).
* The programs come from leanVM's `RustcIngest` (`NativeRustcX64.Code.*`). C3 needs them in the
  build: either a Lake dependency on the leanVM formal package at PR #990 head `ae850bda` (as
  `test/census/setup.sh` does), or a vendored copy produced by a script; both change the
  lakefile, which is outside C1's file set.

## 4. Out of reach, with reasons

* `Encodable` at the true (ELF) layout for **xmss_verify** (the top-level function; empty
  `nopalign` at index 52, address 0x204b40) and **wots_leaf** (the second-largest program, 588
  directives; index 447, address 0x2067f0): issue I-2. An empty padding encodes to 0 bytes,
  while Kraken's `Layout` has `instrSize_pos` (every instruction at least 1 byte) and
  `Encodable` requires `bs.length = instrSize k`. No proof inside the current statement can
  supply `Encodable` for these two programs; their `ProgIn S_xmss` still holds and is decided as
  in section 3. Resolving it is decision D-B (DESIGN §8), outside Stage C. The other six
  programs are not affected.
* `nopalign a (some p)`: not in `S_xmss` (B6's predicate has `pad = none`). For `p ≠ 0x90` the
  step simulation is false (issue I-4, Kraken #303: Kraken skips bytes the CPU executes); the
  corpus has none (all 16 are `none`), and `S_xmss` is disjoint from `NopAlignFill`.
* `PopToRsp`: excluded by `ProgIn` itself; the corpus has none (`allInstrs` checks it).
* Nothing else is known to be out of reach. Risks to check first in each batch: Kraken and the
  model must agree on which flags are undefined (`imul` SF/ZF/AF/PF, shifts and rotates for
  counts other than 1, `shrd`); where the model defines a flag that Kraken leaves undefined the
  proof still goes through (Kraken's `undefined` is demonic), but where Kraken defines a flag
  the model leaves undefined it does not. `call [rip+GOT]` and `mov r, [rip+GOT]` need the GOT
  slot inside the data memory of the layout (a property of the host layout, not of the proof).
