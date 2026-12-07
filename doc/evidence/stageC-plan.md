# Stage C plan: from `S_pilot` to `S_xmss`

Inputs: the census (`doc/evidence/census.md`, `test/census/results/forms-llvm.tsv`), the pilot
recipe (`doc/evidence/pilot-bridge.md`) and the Stage C1 library (`KrakenRefinement/Model/Lib/`,
`KrakenRefinement/Sim/Lib/`).

## 1. What C1 delivers

| piece | files | used in (fully proved `InstrSimFor Enc.enc F`) |
|---|---|---|
| generic ALU step, register-register, both directions (`01`-style E-G under `alu_eg_rr_run`, `03`-style G-E under `alu_ge_rr_run`), for any ALU number `n` and a `gpr_arith_logic_spec` fact | `Model/Lib/AluRR.lean` | `XorRR`, `CmpRR` |
| ALU dispatch `09 21 29 31 39 85` (E-G) and `0B 23 2B 33 3B` (G-E) | `Model/Lib/AluDispatch.lean` | `XorRR` (31/33), `CmpRR` (39/3B) |
| flag framework: `subFlags`, `logicFlags`, `updFlags`, `afMask`, `rflagsMergeAF`; `sub`/`xor`/`and`/`or` spec runs; `write_user_rflags` with an undefined AF bit taken from the choice source (`write_user_rflags_af_run`) | `Model/Lib/AluSpec.lean` | `XorRR` (undefined AF), `CmpRR` (all six flags) |
| Kraken flags: `FlagsAgree.upd`, `status_from_result`; post-state helpers `sim_gpr_flags_rip`, `sim_flags_rip` | `Sim/Lib/Flags.lean`, `Sim/Lib/Post.lean` | `XorRR`, `CmpRR` |
| encoder bytes for every `aluOp k` on two 64-bit registers (`enc_alu_rr`, both `swap` values) | `Sim/Lib/AluRR.lean` | `XorRR`, `CmpRR` |
| decode REX + one opcode byte without ModRM (`fde_rex_plain_run`) | `Model/Lib/Push.lean` | `PushR`, `MovRImm32` |
| push/stack: `dispatch_push` (symbolic `50..57`), `push_exec_run`, `push_step_plain`, `push_step_rex`; `insert_insert_ne` | `Model/Lib/Push.lean`, `Sim/Lib/Push.lean` | `PushR` |
| imm32 read (`rme_size4_run`), 32-bit zero-extending GPR write (`write_rgfi_size4_run`), `dispatch_movoi` (symbolic `B8..BF`), `movoi32_exec_run`, `movoi32_step_plain/rex`; `imm32_value` (Kraken's truncated `Int64` = the model's little-endian read) | `Model/Lib/MovImm.lean`, `Sim/Lib/MovImm.lean` | `MovRImm32` |
| Boolean classifiers with soundness, `progIn_of_all` | `Sim/Lib/Classify.lean`, `ClassifySound.lean`, `Lib.lean` | `S_pilot` (`pilotB_sound`), `S_lib` (`libB_sound`) |

`S_lib i := XorRR i ∨ CmpRR i ∨ PushR i ∨ MovRImm32 i` and `instrSim_lib : InstrSimFor Enc.enc
S_lib` (`Sim/Lib/Lib.lean`). The four forms cover 147 + 11 + 38 + 46 = 242 of the 1,819
instruction directives, so `S_pilot ∨ S_lib` covers 677 + 242 = 919.

Not delivered by C1 (each is assigned to a batch below, which owns the new file): a sign-extended
imm8 read, the imm64 read (`movabs`), 8- and 16-bit register merges (`replaceLow`), 1/2/4-byte
memory loads and stores, the rip-relative effective address, the ModRM decode without REX
(`fde_modrm_run`, needed by every 32-bit form whose registers are all below r8) and the
memory-operand ModRM decode beyond the pilot's base+disp and base+index shapes.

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

These forms leave their batches (file ownership stays disjoint): B2 drops `cmp r64, imm` with
`d ≠ rax` (34 of the 35; the rax form with `imm := long` and `acc` stays in B2), B3 drops the
`RIP e` shape of `Lea64` (2), B4 drops `MovRImm64` (8), and B5 drops `PopR` (34) and the GOT
load `mov r64, [rip+e]` (8). B3's rip-relative address piece now exists (`effaddr_rip_run`), so
B5's `call [rip+GOT]` no longer waits on B3. B2 can reuse `alu_ei_r_run`, `enc_alu_ri` and the
sign-extension lemmas directly for the other ALU numbers (`add`, `sub`, `and`, `or`, `xor`):
only the `gpr_arith_logic_spec` fact and the Kraken flag computation change.

Still not in the library after pass 2: 8- and 16-bit register merges, 1/2/4-byte memory loads
and stores (the store bridge `wr64`/`MemAgree.store`/`frame_of_store` is 8-byte only), the
ModRM decode without REX (`fde_modrm_run`), and memory-operand ModRM shapes beyond base+disp,
base+index and rip-relative. Each stays with the batch named in section 2.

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

Effect on the batches: B1 drops `xor r32, r32` (25) from `AluRR32` and no longer owns
`fde_modrm_run` (it exists now); B2, B3 and B4 no longer wait on B1 for it. B1's other 32-bit
ALU forms (`or`, `add`, `test`) need only `alu_eg_rr32_exec_run`/`alu_ge_rr32_exec_run`,
`alu32_fetch`, `enc_alu_rr32` (`test` has its own encoder function `Enc.testOp`), the
dispatch for their opcode and a size-4 spec-run lemma (`gpr_or_spec_4`, `gpr_add_spec_4`,
`gpr_and_spec_4`); `MovRR32` needs a size-4 twin of the mov handler on top of `alu32_fetch`.

Still not in the library after pass 3: 8- and 16-bit register merges (`replaceLow` on the Kraken
side; `rr08`/`wr08` with the REX-dependent high-byte registers on the model side), 1/2/4-byte
memory loads and stores (the pilot's `memOperand`/`MemShape` machinery is REX.W-only; a 32-bit
load or store needs its optional-REX twin, a `loadBytes … 4` version of `load64_all` and
`MemAgree.load`, and for stores a narrow `storeInt` version of `MemAgree.store`/`R.of_store`),
and memory-operand ModRM shapes beyond base+disp, base+index and rip-relative.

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

Effect on the batches: B4 drops `Setcc8` (1). The 8-bit register *write* exists now
(`write_rgfi_size1_run`, `mergeLow8_eq`), so B2's `AluRI8 and`, `Inc8` and `ShiftI 8` need only
the 8-bit register *read* (`rr08`, the same REX split, through `rgfi_size 1`) and their flags;
B4 no longer waits on B2 for the write. B1's `Cmovcc64` can reuse `setcc_exec_run`'s two-byte
decode shape and `cond_spec_lowNibble`.

Still not in the library after pass 4: the 8-bit register read and the 16-bit merge (`wr16`),
1/2/4-byte memory loads and stores, and memory-operand ModRM shapes beyond base+disp,
base+index and rip-relative.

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

Effect on the batches: B4 drops `MovLoad32` (5) and `MovStoreW 32` (8). `memOperandAt` is the address piece for every
optional-REX ModRM memory form, so B4's narrow stores (`MovStoreW 8/16/32`), `MovMI 16/8` and
`Movzx*` from memory, and B3's 32-bit and 8-bit memory ALU forms reuse it with their own prefix
(`66` for 16-bit, the `rex32`-style optional REX, or `0F` for two-byte opcodes, which is just a
longer `pre`). Each needs only its own `rx` decode facts (the `modrm_*32` pattern, by `decide`
over registers). `mov_load32_exec_run`'s shape (decode result + `x86_effective_addr` run + read)
is the template for the size-2/size-1 loads (`movzx`) and, mirrored with `wme_size`, for the
narrow stores.

The 1- and 2-byte stores (`MovStoreW 8/16`, `MovMI 16/8`) follow `Sim/Lib/Store32.lean` with
`n = 1, 2` (a `wr8`/`wr16` over `wbMem`, `Mem.storeInt _ _ n`); `memKey_add_inj` and
`getElem?_wbMem_*` are already generic in `n ≤ 8`.

Still not in the library after pass 5: the 8-bit register read and the 16-bit merge (`wr16`),
1- and 2-byte memory loads and stores (the 4-byte ones are the template), and memory operands with an index register under
an optional REX (`memOperandAt` covers base+disp only; the index case is the pilot's `MovIdx`
pattern with `rx`).

## 2. Batches

Rules shared by all batches:

* A batch owns only the directories `KrakenRefinement/Sim/Forms/<B>/` and
  `KrakenRefinement/Model/Forms/<B>/` (names below) plus its root modules
  `Sim/Forms/<B>.lean`, `Model/Forms/<B>.lean`. It never edits `Sim/Lib`, `Model/Lib`, the pilot
  files, `Sim.lean`, `Model.lean` or `KrakenRefinement.lean`; the C3 integrator adds the two
  import lines per batch. A new library piece goes into the batch that owns it (column "new
  pieces"); a second batch that needs it waits for the owner's merge (the dependency column).
* A batch exports, in `Sim/Forms/<B>.lean`: `S_<b> : Instr → Prop` (a disjunction of its form
  predicates), `instrSim_<b> : InstrSimFor Enc.enc S_<b>` (by `instrSim_or`), and in a light file
  `Sim/Forms/<B>/Classify.lean` (imports only `Kraken.X64.Semantics`) a Boolean mirror `<b>B` with
  `<b>B_sound : <b>B i = true → S_<b> i` in `Sim/Forms/<B>/Sound.lean`.
* A form predicate must be proved for every register, every hint (`StepSimFor` quantifies over
  hints) and every value: the census rows show only the registers that occur. The predicates
  below fix width and operand kinds, never register names or immediate values.
* Every file elaborates in under 60 CPU-s (measured with `/usr/bin/time lake env lean`); no
  `sorry`, `native_decide`, `bv_decide`, new axioms.

Notation: `R64 r` is `.reg (.low r .W64)`, `R32 r` is `.reg (.low r .W32)`, `R8 r` is
`.reg (.low r .W8)` (ah..bh are excluded by the predicate where the encoder forbids REX with them);
`M m` is `.regOrMem (.mem m)`; `BD b e` is `⟨some (.reg b), none, e⟩`; `BI b x s e` is
`⟨some (.reg b), some ⟨x, s⟩, e⟩`; `RIP e` is `⟨some .rip, none, e⟩`. `aw` is free unless
stated. The encodings listed are all those `Enc.enc` can emit for the predicate, over all hints.

### B1 `AluReg`: register-register ALU, moves, `cmovcc`, `imul` (Sim/Forms/AluReg, Model/Forms/AluReg)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `AluRR64 op` for op ∈ {and, sub, or, test} | `.regular aw .W64 (op (R64 d) (.regOrMem (R64 r)))` (`test`: first operand `.reg (.low d .W64)` as `RegOrMem`) | 64+8+1+8 | `REX.W 21/29/09/85 /r` mod 11; G-E twin `23/2B/0B` under `swap` (`test` has none) |
| `AluRR32 op` for op ∈ {or, add, test} (`xor` is in `S_lib3`) | same with `.W32`, `R32` | 3+2+2 | `31/09/01/85 /r` mod 11 with optional `REX.R/REX.B`; G-E twins |
| `MovRR64` | `.regular aw .W64 (.mov (R64 d) (.regOrMem (R64 r)))` | 171 | `REX.W 89 /r`, `REX.W 8B /r` (swap) |
| `MovRR32` | `.W32`, `R32` | 13 | `89 /r`, `8B /r`, optional REX |
| `Cmov64` | `.regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))` | 9 | `REX.W 0F 4x /r` |
| `Imul64` | `.regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (R64 r)))` (no explicit destination: Kraken writes `src1`) | 5 | `REX.W 0F AF /r` |

* Library used: `alu_eg_rr_run`/`alu_ge_rr_run`, `AluDispatch`, `AluSpec` (and/or/sub/test
  specs; `test` = ALU 7, no write), `enc_alu_rr`, `Flags`, `Post`.
* New pieces (owned): `fde_modrm_run` (opcode + ModRM, optional REX: the no-REX twin of
  `fde_rex_modrm_run`), the 32-bit zero-extending write is `write_rgfi_size4_run` (C1);
  `rgfi_size 4` read; the two-byte decode for `0F 4x`/`0F AF` (pilot `Jcc` has the `0F` path);
  dispatch lemmas `01 85 89 8B` with the mod-11 lock conditions.
* Model lemmas expected: one `*_rr_run` per handler (E-G ALU at size 4 and 8, mov `89`/`8B` at
  size 4/8, `x86_cmovcc` with the condition symbolic, `x86_imul_op_en_rm`), flags as in C1
  (imul: CF = OF, SF/ZF/AF/PF undefined in the model; Kraken's `imul` must be checked against
  that before the batch starts).
* Depends on: nothing beyond C1. Size: 311 instructions (286 after pass 3, which moved `xor r32, r32` and `fde_modrm_run` into the library, §1b).

### B2 `AluImm`: immediates, unary, shifts (Sim/Forms/AluImm, Model/Forms/AluImm)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `AluRI64 op` op ∈ {cmp, add, sub, and} | `.regular aw .W64 (op (R64 d) (.imm e))` | 35+26+6+2 | `REX.W 83 /k ib`, `REX.W 81 /k id`, `REX.W 05+8k id` (rax, under `imm := long` and `acc`) |
| `AluRI32 op` op ∈ {cmp, or} | `.W32`, `R32` | 1+1 | `83 /k ib`, `81 /k id`, `05+8k id` (eax), optional REX |
| `AluRI8 op` op ∈ {test, and} | `.regular aw .W8 (op (R8 d) (.imm e))` (`test`: `.reg` as `RegOrMem`) | 4+2 | `F6 /0 ib`, `A8 ib` (al), `80 /4 ib`, `24 ib` (al), REX for spl..dil |
| `Not64`, `Inc64`, `Inc8` | `.regular aw .W64 (.not (R64 d))`, `(.inc (.reg (.low d .W64)))`, `.W8 (.inc (.reg (.low d .W8)))` | 50+6+1 | `REX.W F7 /2`, `REX.W FF /0`, `FE /0` |
| `ShiftI w op` op ∈ {rol, shr, shl}, w ∈ {64, 32, 8} | `.regular aw w (op (.reg (.low d w)) (.imm8 e))` | 46+14+4+2+1+1+12+2 | `C1 /k ib`, `D1 /k` (count 1 under default), `C0`/`D0` for 8-bit |
| `ShiftCL64 op` op ∈ {shr, shl} | `(op (R64 d) .cl)` | 4+2 | `REX.W D3 /k` |
| `Shrd64` | `.regular aw .W64 (.shrd (R64 d) (.low r .W64) .cl)` | 2 | `REX.W 0F AD /r` |

* Library used: `AluSpec`, `Flags`, `Post`, `fde_rex_modrm_run`, `write_rgfi_size4_run`.
* New pieces (owned): sign-extended imm8 read (`rime_size1_run` exists in `Model/EffAddr.lean`
  for disp8; the immediate path is `rme/rime_size 1` at `temp_rip`), imm32 sign-extended to 64
  (`rime_size4_run`, existing), the 8-bit register read with REX/no-REX (`rr08`; the write
  `write_rgfi_size1_run`/`mergeLow8_eq` exists since pass 4, section 1c), the group-1/2/3/5 dispatch at
  `80 81 83 C0 C1 D0 D1 D3 F6 F7 FE FF` with the `/digit` symbolic, `inc` flags (CF kept),
  shift/rotate flags (Kraken: `undefined` AF, OF defined only for count 1, flags unchanged for
  count 0; model: x86isa's rules, to be compared per op before proving).
* Depends on: B1's `fde_modrm_run` for the 32/8-bit forms without REX. Size: 224 instructions.

### B3 `MemAlu`: memory ALU and `lea` (Sim/Forms/MemAlu, Model/Forms/MemAlu)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `XorMR64` | `.regular .W64 .W64 (.xor (.mem m) (.regOrMem (R64 r)))`, `m` = `BD b e` | 104 | `REX.W 31 /r` mod 00/01/10, SIB for rsp/r12, no mod 00 for rbp/r13 |
| `XorRM64` | `.regular .W64 .W64 (.xor (R64 d) (M m))`, `m` ∈ {`BD b e`, `BI b x s e`} | 25 | `REX.W 33 /r` with the same address variants |
| `AluMI8 op` op ∈ {cmp, xor} | `.regular .W64 .W8 (op (.mem m) (.imm e))`, `m` ∈ {`BD`, `BI`} | 6 | `80 /7 ib`, `80 /6 ib` |
| `Lea64` | `.regular .W64 .W64 (.lea (.low d .W64) m)`, `m` ∈ {`BD b e`, `BI b x s e`, `RIP e`} | 75 | `REX.W 8D /r` (all address shapes, rip-relative mod 00 rm 101) |
| `Lea32` | `.regular .W64 .W32 (.lea (.low d .W32) m)`, `m` ∈ {`BD`, `BI`} | 3 | `8D /r`, optional REX; the 64-bit address truncated to 32 bits |

* Library used: pilot effective-address lemmas (`Model/EffAddr`, `MovLoadSib`, `MovIdx`),
  `AluSpec` (xor, cmp), `Flags`, `Post`; `Sim/Bridge/Mem` for the 8-byte read-modify-write.
* New pieces (owned): rip-relative effective address (model: `x86_effective_addr` with mod 00 rm
  101 = `temp_rip + disp32` at the end of the instruction, which needs the full instruction length
  before the displacement is added; Kraken: `AddrExpr.interp` with base rip uses `p.upper`); the
  1-byte load/store (`rme_size 1`, `wme_size 1`, `Mem.storeInt _ _ 1`); a generic E-G ALU step
  with a memory `rm` (the C1 `alu_eg_rr_run` with `x86_operand_from_modr_m_and_sib_bytes` in place
  of the register read, write back through `x86_operand_to_reg/rm`).
* Depends on: nothing beyond C1 (B1's `fde_modrm_run` for `Lea32` without REX and `AluMI8`).
  Size: 213 instructions.

### B4 `NarrowMov`: 8/16/32-bit loads and stores, `mov m, imm`, `movzx`, `setcc`, `movabs` (Sim/Forms/NarrowMov, Model/Forms/NarrowMov)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `MovStoreW w` w ∈ {8, 16} | `.regular .W64 w (.mov (.mem m) (.regOrMem (.reg (.low r w))))`, `m` ∈ {`BD`, `BI`} | 10+5 | `88 /r` (REX for sil..dil), `66 89 /r` (the w = 32 case, 8 instructions, moved to `S_lib6` by pass 5) |
| `MovMI w` w ∈ {64, 16, 8} | `.regular .W64 w (.mov (.mem (BD b e)) (.imm c))` | 11+1+6 | `REX.W C7 /0 id` (sign-extended imm32), `66 C7 /0 iw`, `C6 /0 ib` |
| `Movzx8to32`, `Movzx16to32` | `.regular .W64 .W32 (.movzx (R32 d) src)` with `src : RegOrMem .W8/.W16`, register or `BD`/`BI` memory | 3+1 | `0F B6 /r`, `0F B7 /r` |
| `MovRImm64` | `.regular aw .W64 (.mov (R64 d) (.imm e))` | 8 | `REX.W B8+r io` (default), `REX.W C7 /0 id` (`imm := short`, when the value fits) |

* Library used: `rme_size4_run`, `write_rgfi_size4_run`, `fde_rex_plain_run`, `dispatch_movoi`
  (`movoi32_exec_run` generalises to operand size 8 for `movabs`), pilot `MovLoad`/`MovStore`
  address lemmas.
* Pass 5 moved `MovLoad32` (5) to `S_lib5` and `MovStoreW 32` (8) to `S_lib6` (section 1d);
  `memOperandAt`, `load32_all`, `MemAgree.load4`, `mov_load32_exec_run`, the 4-byte store
  bridge (`Sim/Lib/Store32.lean`) and `mov_store32_exec_run` are available.
* New pieces (owned): 1- and 2-byte loads, 1/2/4-byte stores (`rme_size 2/4` with an address, `wme_size
  1/2/4`, `Mem.storeInt _ _ n` for n = 1, 2, 4 and the `MemAgree` store lemma at those sizes),
  imm64 (`rme_size8_run` at `temp_rip`), imm16, the 16-bit merge (`wr16`, `replaceLow`).
* Depends on: B2's 8-bit register read (for `MovStoreW 8`; the write is in `Model/Lib/Setcc.lean`).
  Size: 59 instructions (58 after pass 4 moved `Setcc8` to `S_lib4`, 45 after pass 5 moved
  `MovLoad32` and `MovStoreW 32` to `S_lib5`/`S_lib6`).

### B5 `Control`: `pop`, `jmp`, indirect `call`, GOT loads (Sim/Forms/Control, Model/Forms/Control)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `PopR` | `.regular aw .W64 (.pop (.reg (.low d .W64)))` with `d ≠ rsp` (`PopToRsp` is excluded from `ProgIn` anyway) | 34 | `58+r`, `REX.B 58+r` |
| `JmpRel` | `.regular aw w (.jmp (.rel e))` | 12 | `EB rel8`, `E9 rel32` |
| `CallReg` | `.regular aw .W64 (.call (.reg (.low r .W64)))` | 12 | `FF /2` mod 11, optional REX.B |
| `CallGot` | `.regular .W64 .W64 (.call (.mem (RIP e)))` | 11 | `FF /2` mod 00 rm 101 disp32 |
| `MovLoadRip` | `.regular .W64 .W64 (.mov (R64 d) (M (RIP e)))` | 8 | `REX.W 8B /r` mod 00 rm 101 disp32 |

* Library used: `fde_rex_plain_run`, `push_*` (the pop handler is the mirror: `rme_size8_run` at
  `rsp`, `write_sptr`, then the register write), pilot `Call`/`Jcc`/`Ret` (jump targets,
  `CanonSucc`).
* New pieces (owned): `dispatch_pop` (`58..5F`), `pop_step_plain/rex`; `jmp` rel8/rel32 model
  steps (`EB`, `E9`); the `FF /2` register and memory paths.
* Uses B3's rip-relative effective address (dependency). The GOT slot must be inside Kraken's data
  memory for Kraken's load to succeed (`Effects.All` is `False` otherwise, so the obligation
  holds), and inside `R`'s memory agreement for the model read. Size: 77 instructions.

### B6 `NopAlign`: alignment padding (Sim/Forms/NopAlign, Model/Forms/NopAlign)

| predicate | exact shape | instr. | encodings |
|---|---|---|---|
| `NopAlign` | `.regular aw w (.nopalign a pad)` | 16 (14 non-empty) | `alignBytes h.nops addr a pad`: sequences of 1..15-byte NOPs (`90`, `66 90`, `0F 1F /0` with mod 00/01/10 and SIB, `66` and `2E` prefixes), both `nops` styles of the hint |

* The model executes the padding as several instructions, so the proof uses `n > 1` model steps
  (`InstrSimFor` allows any `n`). The Kraken side is the identity on data.
* New pieces (owned): the decode of every NOP form `alignBytes` can emit (`0F 1F` is a two-byte
  opcode with a ModRM memory operand that is decoded but not accessed); a loop lemma over the
  NOP list.
* Out of reach: the 2 empty `nopalign`s (issue I-2): `Encodable` requires
  `0 < instrSize`, which fails for them, so `ProgIn`/`Encodable` cannot hold for the two programs
  that contain them under the current statement. C3 must either use the I-2 resolution
  (statement change, outside Stage C) or report those programs as not covered.
* Depends on: nothing. Size: 16 directives.

### Coverage

Each census form belongs to exactly one batch (the rows above); counts are from
`test/census/results/forms-llvm.tsv`.

| set | instr. directives |
|---|---|
| `S_pilot` | 677 |
| `S_lib` | 242 |
| `S_lib2` minus `S_lib` (pass 2) | 86 |
| `S_lib3` minus `S_lib2` (pass 3) | 25 |
| `S_lib4` minus `S_lib3` (pass 4) | 1 |
| `S_lib5` minus `S_lib4` (pass 5) | 5 |
| `S_lib6` minus `S_lib5` (pass 5) | 8 |
| B1 `AluReg` | 311 − 25 = 286 |
| B2 `AluImm` | 224 − 34 = 190 |
| B3 `MemAlu` | 213 − 2 = 211 |
| B4 `NarrowMov` | 59 − 8 − 1 − 5 − 8 = 37 |
| B5 `Control` | 77 − 42 = 35 |
| B6 `NopAlign` | 16 (14 provable, see I-2) |
| total | 1,819 |

The C3 integrator re-checks this with the classifiers (`countInstrs` per program, the
`DecideCost.lean` pattern): `allInstrs xmssB` must hold for every program without an empty
`nopalign`.

## 3. Assembly of `S_xmss` and the C3 membership check

```lean
def S_xmss (i : Instr) : Prop :=
  S_pilot i ∨ S_lib6 i ∨ S_aluReg i ∨ S_aluImm i ∨ S_memAlu i ∨ S_narrowMov i ∨ S_control i ∨
    S_nopAlign i
theorem instrSim_xmss : InstrSimFor Enc.enc S_xmss :=
  instrSim_or instrSim_pilot <| instrSim_or instrSim_lib6 <| instrSim_or instrSim_aluReg <| …
theorem stepSim_xmss : StepSimFor Enc.enc S_xmss := stepSim_of_instrSim instrSim_xmss
```

Membership (`ProgIn S_xmss p` for each of the eight programs):

* `xmssB i := pilotB i || lib6B i || aluRegB i || …` in a light module (imports only Kraken and the
  batches' `Classify.lean`); `xmssB_sound : xmssB i = true → S_xmss i` by cases from the
  per-batch soundness lemmas (pattern: `pilotB_sound`, `libB_sound`, `lib2B_sound`, `lib3B_sound`, `lib4B_sound`, `lib5B_sound`, `lib6B_sound`).
* `progIn_of_all xmssB_sound (h : allInstrs xmssB p = true) : ProgIn S_xmss p`
  (`Sim/Lib/ClassifySound.lean`); `allInstrs` also checks `popToRspB` (none in the corpus).
* `h` by `decide +kernel` on the concrete program. Plain `decide` hits `maxRecDepth` in the
  elaborator on keccak_f (615 instructions); `decide +kernel` checks it in the kernel. Measured
  (`test/census/DecideCost.lean`, `/usr/bin/time lake env lean`): all eight programs,
  `countInstrs pilotB` and `allInstrs (fun _ => true)`, 2.20 s user in total against 0.38 s for
  the imports alone, so about 1.8 CPU-s for the eight checks, peak RSS 1.98 GB; axioms
  `[propext]`. The classifier is a pattern match per instruction, so a classifier with 8 batch
  disjuncts costs a small multiple of `pilotB`'s; no `native_decide`.
* The programs come from leanVM's `RustcIngest` (`NativeRustcX64.Code.*`). C3 needs them in the
  build: either a Lake dependency on the leanVM formal package at PR #990 head `ae850bda` (as
  `test/census/setup.sh` does), or a vendored copy produced by a script; both change the
  lakefile, which is outside C1's file set.

## 4. Out of reach, with reasons

* The 2 empty `nopalign` directives: issue I-2 (`Encodable` needs `instrSize k > 0`); no
  proof inside the current statement can cover them.
* `PopToRsp`: excluded by `ProgIn` itself; the corpus has none (`allInstrs` checks it).
* Nothing else is known to be out of reach. Risks to check first in each batch: Kraken and the
  model must agree on which flags are undefined (`imul` SF/ZF/AF/PF, shifts and rotates for
  counts other than 1, `shrd`); where the model defines a flag that Kraken leaves undefined the
  proof still goes through (Kraken's `undefined` is demonic), but where Kraken defines a flag
  the model leaves undefined it does not. `call [rip+GOT]` and `mov r, [rip+GOT]` need the GOT
  slot inside the data memory of the layout (a property of the host layout, not of the proof).
