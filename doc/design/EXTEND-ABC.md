# Extension round 1: groups A, B and C

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 1, condensed.** The design decisions this record made that
still hold are stated in [DESIGN.md](../DESIGN.md) §10, and its open decisions (§7) are resolved
in DESIGN §8; the results of every round are in [RESULTS.md](../RESULTS.md). §5.1 ("Shared
files") still governs how stages edit the shared Lean files.

Status: **implemented** (2026-12-09, main `047a615`). Stages E0-E15 and EL have landed: 208 of
the 216 planned forms are proved, and every one of the other 8, and every exclusion, has its
reason in §5.1 ("Final coverage"). §1-§4 and §6-§7 describe the plan as it was before the stages
ran (2026-12-08, base `5c984b0`), condensed as listed below (the pilot `neg r64`, §5.2, and the
compile checks, §2.5, were run outside the repository). Where a stage departed from it, its
section in §5.3 ("Stages as landed") says so.

**Round 2** (2026-12-09) is recorded in [EXTEND-2.md](EXTEND-2.md), not here. It proved the 8
planned forms this round left (the 4 `bts` forms, after lean-sail's fix for I-8, and
`vpaddd`/`mulx` with a memory source), 210 of the 269 residue cells and all 94 addressing-mode
variants of §1.7, and forms of operations that only upstream Kraken has (§1.6, group E). Its last
section, "Round 2 summary", has the totals and what is still not done.

**What this condensed version keeps** (2026-12-14): every section number and heading that the
repository cites, the §1 tables and row ids, the §2.3 hypotheses and non-vacuity items, the
shared-file rule, the final coverage, the pilot measurement, and per stage what was proved, its
measurements, hardware and G-enc results and what it left open. It drops the plan text for
finished work (the exact Lean of §2.1-§2.2, the option analyses whose decisions are in DESIGN §8
and §10, the per-stage estimate table, the testing plan's per-family instructions) and the
proof-by-proof walkthroughs of the stage records (the lemma names are in the Lean files named).
The full text is `git show 36d7519:doc/design/EXTEND-ABC.md` (on `origin/main`).

Paths: `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`, `Syn` =
`.lake/packages/Kraken/Kraken/X64/Syntax.lean` (Kraken fork `6930e39c`); `Out/` =
`vendor/x86isa/Out/`; `KR/` = `KrakenRefinement/`. "By reading" means that we compared the source
text by hand and had no proof or test yet; every such claim became a proof obligation in the stage
that owned the form (§5).

## 0. Conclusions

**Final status.** Proved (axioms `propext`, `Classical.choice`, `Quot.sound` only):
`headline_ext : RefinementFor Enc.enc S_ext` (`S_ext = S_xmss3a20 ∨ S_A ∨ S_B`, the scalar forms)
and `headline_extX : RefinementFor Enc.encX S_extX` (`S_extX = S_ext ∨ S_sse ∨ S_C`, adding the
legacy SSE and VEX forms under the extended encoder), with their step1 forms
`headline_ext_step1X`/`headline_extX_step1X` over `StackDisciplineX` (§2.6); the original
`headline`, `headline_990`, `headline_sig` and the old step1/ret headlines are re-derived from them
(`headline_of_ext`, `headline_990_of_ext`, …, `headline_of_extX`). Coverage, counted from the
batch predicates (§5.1): A scalar 115 of 119, A-SSE 16 of 16, B 62 of 62, C 15 of 19, total 208
of 216. Not proved: `bts` (4, model defect I-8), `vpaddd` and `mulx` with a memory source (4,
budget). Excluded by the plan and still excluded: the I-6 rotates and the I-7 ymm stores. New
model findings: I-7 (confirmed on hardware), I-8 (`bts`), I-9 (misaligned `movaps`/`movdqa`
complete in the model; no exclusion needed). No `RefinementFor` hypothesis was added and no
existing statement changed. The conclusions below are the plan's.

The plan's conclusions, in brief (the decisions are DESIGN §8 and §10):
1. **Forms.** 216 planned forms, one `InstrSimFor` predicate each: 135 in A (86 tier-1 scalar,
   of which 17 are A-16; 33 tier-2 at W8/W16; 16 SSE integer), 62 in B, 19 in C. They are a
   chosen subset (every register form at W32/W64 of every A/B/C operation except `movzx r64←r8`
   and `movzx r64←r16`, plus the forms leanXMSS-style output uses); the same operations have
   **269 further cells** at address size 64 and **94 addressing-mode variants** (§1.7). Every
   planned form dispatches to a real model function. Two model defects were excluded
   statically: the 8/16-bit rotates (I-6, §3.3) and the two ymm stores (I-7, §3.5; not counted in
   the 216).
2. **Corrections to the provisional grouping:** C needs no change to R (§4.1); `rcl`/`rcr` at
   32/64 bits move to A, at 8/16 bits join I-6 in B; `mulx` goes with C for the encoder; SSE
   integer is A in semantics but needs C's encoder branch (`KR/Encoder/Core.lean:561`); `vpaddd`,
   `vmovups`, `vmovdqu` at zmm are D; `nop n`, `dec`, `jmp r/m64`, `call [mem]` are A; the ymm
   stores leave C (I-7).
3. **Statement:** `S_ext := S_xmss3a20 ∨ S_A ∨ S_B` under `Enc.enc`, `S_extX := S_ext ∨ S_sse ∨
   S_C` under a separate `Enc.encX` (D-N), the mono lemmas, the derived old headlines, the step1
   route through a parallel classifier (EL, D-R), no new hypothesis, existing files
   byte-identical except the root import list.
4. **I-6:** static exclusion (D-L (i)). 5. **D-H:** include address size 32 (B-3).
6. **Cost:** pilot `neg r64` 1.6 CPU-s, 1.75 GB, 155 lines (§5.2); extrapolated 23,600-34,600
   lines and 4-21 CPU-min in twelve stages (as run: eighteen, §5.1).
7. **C** needs no statement change; D-K (R's CR4 pin) was left open (§4.3).

## 1. Form-level inventory

The columns are:
- **K**: Kraken semantics (`Sem:line`).
- **M**: model function and dispatch (`Out/<file>:line`). Dispatch lines are the call sites in
  `one_byte_opcode_execute` (`Out/Step.lean:60`) or `two_byte_opcode_execute`
  (`Out/TwoByteOpcodesDispatch.lean:59`), or in the VEX tables
  (`vendor/x86isa/Out/VexOpcodesDispatch.lean`, `vex_0f_execute:51`, `vex_0f38_execute:11358`). They
  were extracted by `brief/tools/dispatch.py` and kept in `brief/tools/*.txt` (run directory). **The
  tool records only the first call site of each function per opcode.** It does not show that a
  form's prefix, VEX.pp, VEX.L or VEX.W variant reaches that function. For the C forms the
  per-variant branches were read by hand and are cited per form (§1.5). For the legacy forms the
  cited line is the first call site; checking the mandatory-prefix / REX.W / 0x66 condition of each
  form's branch is a **stage obligation** of the stage that owns the form.
- **Flags**: CF PF AF ZF SF OF. "def" means defined, "undef" means Kraken quantifies with
  `undefined` (`OmniSemantics.lean:19`: ∀ v) and the model draws from its choice source.
  **The SDM entries are from memory of the Intel SDM, with no page cited and no SDM text
  consulted.** Kraken and the model were compared by reading the cited lines. Before a stage
  proves a form whose SDM flags are partly undefined (mul, imul, bt/bts, shifts, rotates,
  shld/shrd), it cites the SDM Vol. 2 instruction page for that form in its evidence file;
  the hardware vectors (§6) check the defined flags against the CPU.
- **Enc**: the `Enc.enc` candidate generator (`KR/Encoder/Core.lean`).
- **n**: the number of forms (predicates) planned.

The `Effects.All` semantics (`.lake/packages/Kraken/Kraken/X64/OmniSemantics.lean:13-22`) has two
consequences for the proofs:
- Wherever Kraken's step is `unimplemented`, `gp_unaligned` or `nonmem_*`, Kraken's step is
  `False`, so `InstrSimFor` holds with nothing to prove there. Kraken being stricter than the
  model never blocks a proof.
- Wherever Kraken's step is `undefined`, the proof chooses the value v that the model produced.
  This is the existing pattern: `instrSim_xorRR` instantiates `hstep ((undefBit σ).getLsbD 0)`
  (`KR/Sim/Lib/AluRR.lean:155`).

### 1.1 Group A, tier 1 (69 forms)

The flag comparisons in this table are by reading unless the Pilot column says otherwise. The
SDM column lists only where the SDM differs from "all defined".

| id | forms (n) | K | M (dispatch → function) | Flags: SDM / Kraken / model | Enc | Pilot / reason |
|---|---|---|---|---|---|---|
| A-1 | `adc`, `sbb`: r64,r64 · r64,imm · r32,r32 · r32,imm · r64,[mem] (10) | `Sem:679-688`, `734-743` | 10-13 → `Step:285/301/318/337`, 18-1B → `487/512/536/560`, 80-83 /2,/3 → `e_i` `3163/3362/3562/3778`; spec `gpr_adc_spec_8` `Out/AddSpec.lean:254`, `gpr_sbb_spec_8` `Out/SubSpec.lean:183`; AF `adc_af_spec` `Out/RflagsSpec.lean:176-206`, `sbb_af_spec` `:208` | all defined in all three; the carry input is CF in all three | `aluOp` (existing generic) | the same recipe as `AluRR64`/`AluRI64`; the shared ALU entry (op 2/6, `Out/ArithAndLogicSpec.lean:85-99`) |
| A-2 | `neg`, `dec`: r64, r32 (4) | `Sem:717-724`, `709-716` | F7 /3 → `x86_not_neg_f6_f7` `Out/ArithAndLogic.lean:330-379` (`Step:12075`); FF /1 → `x86_inc_dec_fe_ff` `Out/ArithAndLogic.lean:264` (`Step:12409`) | neg: CF = (src≠0) in K (`Sem:720`) and M (the CF rewrite after the sub spec, `ArithAndLogic.lean:364-372`); AF: K `take 4 ≠ 0`, M the sub-AF of 0−x (equal: §5.2 `neg_status`); dec: CF kept in both | `unaryOp` | **neg r64 piloted (§5.2), all flags proved equal**; dec is the `inc` path (`instrSim_inc64`) with sub-by-1 |
| A-3 | `mul`, `imul1` (one operand): r64, r32 (4) | `Sem:753-762`, `772-786` | F7 /4 → `x86_mul` `Out/Multiply.lean:42` (`Step:12120`); F7 /5 → `x86_imul_op_en_m` `Out/Multiply.lean:128` (`Step:12142`) | SDM: SF ZF AF PF undefined. K: the same four undefined, CF = OF = (high half ≠ 0) for mul. M (`Multiply.lean:42-126`): CF = OF = (high ≠ 0), the four from `undef_flg`. imul1: CF = OF = (result ≠ sign-extension), K `Sem:772-786`, M `Multiply.lean:128-186` not yet read line by line (**stage obligation**) | `unaryOp` | rdx:rax are both written, so the post needs `sim_gpr2_flags_rip` (new; two GPR writes, as `cqo`-style forms would need) |
| A-4 | `sar` imm/cl r64,r32 (4); `ror` imm/cl r64,r32 (4); `rol` cl r64,r32 (2); `shl`/`shr` cl r32 (2); `shld` imm/cl r64,r32 (4); `shrd` imm r64, imm/cl r32 (3) (19) | `Sem:815-885`, `843-869` | C0/C1/D0-D3 → `Step:5385/5547/6107/6269/6431/6593` → `x86_sal_sar_shl_shr_rcl_rcr_rol_ror` `Out/RotateAndShift.lean:45-166` (count mask 63 with REX.W, else 31, the same as K `Sem:559-560`); 0F A4/A5 → `x86_shld_shrd` `Out/RotateAndShift.lean:167` (`TwoByte:8473/8496`), 0F AC/AD → the same function (`TwoByte:8605/8628`) | sar: K CF = sign bit when count ≥ w, OF = 0 when count = 1, else undefined, AF undefined; M `sar_spec_8` `Out/ShiftsSpec.lean:566-616` the same (`sar_spec_64` `:722`); count 0 keeps the flags in both. ror/rol: CF from the result, OF only when count = 1, else undefined, in both. shld/shrd, per flag (K `Sem:843-869`, M `shld_spec_32/64` `Out/ShiftsSpec.lean:862/926`): CF defined (the last bit shifted out) in K and M; OF defined only at count 1, else undefined, in K and M; AF undefined in K and M; SF ZF PF defined from the result (`.from_result`) in K and M; count 0 keeps every flag in both; count > w (W16 only) makes the flags and the result undefined in K. SDM (from memory): the same. The r32 count-0 write-back (K `s.set dst a` zero-extends) is the same **stage obligation** as for rcl/rcr (§3.2) | `shiftOp` (`Core.lean:360-369`) | the same recipe as `Shift64`/`Shift32`/`Shrd64` (`KR/Sim/Forms/AluImm/`) |
| A-5 | `rcl`, `rcr` imm/cl r64, r32 (8) | `Sem:886-901` | as A-4; `rcl_spec_32/64` `Out/RotatesSpec.lean:92/120` | K: rotation over w+1 bits (`(ofBool cf ++ a).rotateLeft count`), count 0 keeps everything, OF defined only for count 1, else undefined. M `rcl_spec_64` `RotatesSpec.lean:120-148`: `rotate_left_bits new_dst 65 src` with CF at bit 64, count 0 keeps the flags, count 1 sets OF, otherwise OF is in `undefined_flags`. Here src ≤ 63 < 65 and src ≤ 31 < 33, so `rotate_left_bits` does not hit I-6 | `shiftOp` | moved here from B: no new mechanism |
| A-6 | `movsx` r64←r8, r64←r16, r32←r8, r32←r16; `movsxd` r64←r32; r64←[m8], [m16], [m32] (8) | `Sem:634` | 0F BE/BF → `x86_movsx` `Out/Move.lean:305` (`TwoByte:9617/9640`); 63 → `x86_movsxd` `Out/Move.lean:270` (`Step:2561`) | no flags | `movxOp` (`Core.lean:397-406`, 63 for movsxd) | the same as `Movzx*` (`KR/Sim/Forms/NarrowMem/Movzx.lean`) |
| A-7 | `bswap` r64, r32 (2) | `Sem:902-912` | 0F C8+r → `x86_bswap` `Out/Bit.lean:770` (`TwoByte:10371..`) | no flags | `Core.lean:526-528` (none for W8/W16) | W16 is excluded: K `undefined`, the encoder gives none |
| A-8 | `bt`, `bts`: base r64/r32, offset reg/imm (8) | `Sem:913-926` (the base is a register only, `Syn:239-240`; offset mod w, `Sem:562-566`) | 0F A3 → `x86_bt_0f_a3` `Out/Bit.lean:42-115` (`TwoByte:8450`); 0F AB → `Bit.lean:117` (`TwoByte:8582`); 0F BA /4,/5 → `Bit.lean:371` (`TwoByte:9398`) | CF = the selected bit in both; ZF kept in K and M (`Bit.lean:42-115`); PF AF SF OF undefined in K and M | `btOp` (`Core.lean:430-436`, none for W8) | W8 is `.unimplemented` in K (`Sem:914`), so it holds with nothing to prove; it is not counted |
| A-9 | `cld`, `std` (2) | `Sem:942-943` | FC/FD → `x86_cmc_clc_stc_cld_std` `Out/Flags.lean:38` (`Step:12304/12327`) | DF only; `FlagsAgree` has `f[10] = d.df` (`KR/Statement/Defs.lean:260`) | `Core.lean:531-532` | the post is `sim_flags_rip`-style |
| A-10 | `nop n` (1) | `Sem:944` | 0F 1F / 90 / 66-prefixed NOPs: the same model path as `S_nopAlign` | none | `encodeAt` `Core.lean:558` (`nops h.nops n`) | reuse `instrSim_nopAlign`'s k-model-NOP proof (`KR/Sim/Forms/NopAlign/`) |
| A-11 | `jmp r64`, `jmp [mem]`, `call [mem]` (general base+disp; GOT and `call r` are already covered) (3) | `Sem:931-937`, `RelRegOrMem.interp` `Sem:568-574` | FF /4 → `x86_near_jmp_op_en_m` `Out/JumpAndLoop.lean:71` (`Step:12491`); FF /2 → `x86_call_ff_2_op_en_m` `Out/Subroutine.lean:86` (`Step:12454`) | none | `branchOp` (`Core.lean:457-461`) | the same as `CallReg`/`CallGot` (`KR/Sim/Forms/Control/`); the `CanonSucc` target is as in `CallReg` |

Subtotal: 10 + 4 + 4 + 19 + 8 + 8 + 2 + 8 + 2 + 1 + 3 = **69**.

**A-16: the 32/64-bit register forms of already-covered operations (17 forms, added in round 1).**
These are the register cells at W32 and W64 that the existing predicates leave out. A compiler emits
them for `int`/`long` arithmetic, so leaving them out would defeat the motivation (a `sub %ecx,
%eax` would be outside `S_ext`). The existing predicates were listed with `grep -rhoE "^def
[A-Z][A-Za-z0-9]+ \(i : Instr\) : Prop" KrakenRefinement/Sim KrakenRefinement/Programs3a20`; none of
`SubRR32 AndRR32 CmpRR32 AddRI32 SubRI32 AndRI32 XorRI32 TestRI32 OrRI64 XorRI64 TestRI64 Inc32
Not32 Cmov32 Imul32` exists.

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| A-16 | `add r32,imm`; `sub` r32,r32 · r32,imm; `and` r32,r32 · r32,imm; `or r64,imm`; `xor` r64,imm · r32,imm; `cmp r32,r32`; `test` r64,imm · r32,imm (11); `inc r32`, `not r32` (2); `cmovcc r32,r32` (1); `imul r32,r32` (1); `imul` r64,r64,imm · r32,r32,imm (2) (17) | `Sem:670-811` (ALU, inc, not), `663-666` (cmovcc), `787-796` (imul) | the dispatch paths of the existing forms, with REX.W set for W64 and clear for W32 (01/29/21/39/85, 81/83 /0,/1,/4,/5,/6,/7, F7 /0, FF /0, F7 /2, 0F 4x, 0F AF); imul with imm: 6B/69 → `x86_imul_op_en_rmi` `Out/Multiply.lean:240` (`Step:2657/2703`); 0F AF → `x86_imul_op_en_rm` `Multiply.lean:187` (`TwoByte:9129`) | as the proved W64/W32 forms (`AluRR32`, `AluRI32`, `Imul64`, `Unary64`). imul: CF = OF = (result ≠ sign-extension), SF ZF AF PF undefined in K (`Sem:792-795`); the model's rmi body is a **stage obligation** like imul1. `cmovcc r32` with a false condition: K writes `s.regs.get dst` back at W32, which zero-extends; the model writes the register truncated when `operand_size = 4` in 64-bit mode (`x86_cmovcc` `Out/Conditional.lean:282`, branches `:306-319`). Equal by reading | `aluOp`, `testOp` (`Core.lean:315`), `unaryOp`, `imulOp` (`Core.lean:409-423`: both the `none, .imm` and `some (.reg r), .imm` shapes go to 6B/69) | the same recipe as `AluRR32` (`KR/Sim/Forms/AluReg/Alu32.lean`), `AluRI32` (`KR/Sim/Forms/AluImm/AluRI32.lean`), `Imul64`, `Cmov64` |

Tier 1 with A-16: 69 + 17 = **86**.

### 1.2 Group A, tier 2: 8- and 16-bit register forms (33 new forms)

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| A-12 | `add sub and or xor cmp test` × {r,r; r,imm} × {W8, W16}: 28 cells, of which `test r8,imm` (`TestRI8`) and `and r8,imm` (`AndRI8`) are already proved (`KR/Sim/Forms/AluImm/AluRI8.lean:23, :27`) (26) | `Sem:670-811` | the byte opcodes 00-3D/84/85 and 80/81/83/F6 /0 at size 1; 0x66 for size 2 (`select_operand_size`) | as for 64 and 32 bits; the 8-bit flag lemmas exist (`cmp_status8`, `KR/Sim/Forms/NarrowMem/AluMI8.lean:83`) | `aluOp` with `opsz` (0x66), byte opcodes | 8/16-bit register writes merge (`set8`/`set16`); a library for this exists (`NarrowMem`) |
| A-13 | `inc not neg dec` × {W8, W16}: 8 cells, of which `inc r8` (`Inc8`, `KR/Sim/Forms/AluImm/Inc8.lean:20`) is already proved (7) | `Sem:701-724, 811` | FE/FF, F6/F7 groups (`KR/Model/Forms/AluImm/Unary.lean:23-159`) | as tier 1 | `unaryOp` | the same |

Tier 2: 26 + 7 = **33**. It is lower priority. Compilers emit these widths mainly for byte and word
data. The leanXMSS census uses none of them (`doc/evidence/census.md`).

### 1.3 Group A, SSE integer (16 forms): A in semantics, staged with C's encoder

| id | forms (n) | K | M | Flags / state | Enc | reason |
|---|---|---|---|---|---|---|
| A-14 | `movups`, `movdqu`, `movaps`, `movdqa` × {xmm,xmm; xmm,[m]; [m],xmm} (12) | `Sem:951-953, 966-967` | 0F 10/11 → `movups/movupd/movdqu` op-en-rm/mr `TwoByte:859/925`; 0F 28/29 → `movaps` `TwoByte:2282/2352`; 66 0F 6F/7F → `movdqa` `TwoByte:6220/7588`; F3 0F 6F/7F → `movdqu` `TwoByte:6251/7619` | no flags. K writes with `setAvxLegacy` (keeps bits ≥ 128, `Sem:181-184`); M writes with `wx128`, regtype 1, which keeps the upper bits (`Out/RegisterReadersAndWriters.lean:321`). Alignment: K `checkAlign` gives `gp_unaligned`, which is False (stricter); M checks only when AC is set (`inst_ac? := true`, `Out/MoveSse.lean:288,340`), and R pins AC = 0 | **none today** (`Core.lean:561`) | the encoder branch for 0F / 66 0F / F3 0F with ModRM is shared with C |
| A-15 | `paddd`, `pshufd` × {xmm,xmm; xmm,[m]} (4) | `Sem:970, 978` | 66 0F FE → `x86_paddb_paddw_paddd_paddq_sse` `Out/Padd.lean:273` (`TwoByte:13578`); 66 0F 70 → `x86_pshufd` `Out/Pshuf.lean:72` (`TwoByte:6314`) | as above. K: `paddd` is `packedBinOp 32 (+)`, `pshufd` is `shuffleDwords (imm.take 8)`, both with `checkAlign := true` on the source (`Sem:970-981`). The model bodies (lane selection of `x86_pshufd`, the chunked add of the sse function) were **not read**; their agreement is a **stage obligation** of E10 | none today | the same |

Every legacy SSE handler calls `chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE"]` before it runs
(`Out/DispatchMacros.lean:36`). That function faults on CR0.TS (`:nm`), on CR0.EM or on
CR4.OSFXSR = 0. R pins CR0 = 0x80050033, which has TS = EM = 0, and CR4 = 0x620, which has
OSFXSR = 1 (`KR/Statement/Defs.lean:222`). So no fault is reachable. `feature_flag_fn` is the
constant 1 (`Out/Prelude.lean:37-46`). Only `AvxWidth.xmm` is encodable for the legacy forms, so
the predicates fix `w = .xmm`.

The legacy SSE **stores** do not read their destination: `x86_movaps_movapd_op_en_mr`
(`Out/MoveSse.lean:302`), `x86_movups_movupd_movdqu_op_en_mr` (`:354`) and
`x86_movdqa_from_xmm` (`:184`) compute the address with `x86_effective_addr` only (`:316`,
`:368`, `:199`) and then write. The VEX store does read it (§1.5, C-1).

### 1.4 Group B (62 forms)

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| B-1 | `movs`, `stos` × rep {no, yes} × w {8,16,32,64} × aw {64, 32} (32) | `Sem:600-626` (`stringPtr`, `stepString`, `repeatString`, `repString`), `Sem:646-660` | A4/A5 → `x86_movs` `Out/String0.lean:43-149` (`Step:4735/4758`); AA/AB → `x86_stos` `Out/String0.lean:350` (`Step:4875/4898`) | no flags; DF is read | `stringOp` (`Core.lean:464-470`: 67/F3/66 and the `repFirst` hint) | one Kraken step versus count+1 model steps (§3.1) |
| B-2 | `rol ror rcl rcr` × {W8, W16} with a literal imm whose masked count is ≤ the rotation width (8) | `Sem:870-901` | `Out/RotateAndShift.lean:45-166`; `rol_spec_8` `Out/RotatesSpec.lean:172-195`, `rcl_spec_8/16` `:36-62/64-91`, `rcr_spec_8` `:296-323` | I-6: `rotate_left_bits`/`rotate_right_bits` (`Out/Prelude.lean:370-388`) do not reduce the count modulo the width | `shiftOp` | §3.3; `%cl` forms are excluded |
| B-3 | address size 32 for each memory predicate that uses a base register: `MovLoad MovStore MovLoadIdx MovStoreIdx MovLoad32 MovStore32 MovStore8 MovStore16 Movzx8M Movzx16M MovMI64 MovMI32 MovMI16 MovMI8 XorMI8 CmpMI8 XorRM64BD XorRM64BI XorMR64 Lea64BD Lea64BI Lea32` (22) | `AddrExpr.interp` `Sem:481-489` (`toAddressSize.signed`, then `BitVec.ofInt 32`); callers zero-extend | the model's effective address at address size 4 (zero-extended) | as the 64-bit form | `memMod` `Core.lean:185-215` (0x67; rip-relative only at W64) | D-H (§3.4); rip-relative forms stay W64 (the encoder gives none) |

The B-1 forms without `rep` take one step on both sides. They are listed in B because they share
B-1's pointer and DF library.

B-3 also needs a further generalisation, which adds no new predicates: the register-only
predicates that fix `aw = .W64` get `aw` free. Examples are `Movzx8R`, `Movzx8H`, `Movzx16R`
(`KR/Sim/Forms/NarrowMem/Movzx.lean:19-27`). The encoder emits no 0x67 for register-only
operands, so their proofs carry over unchanged. Each one can be added as a new `…AW` predicate
proved by the same lemma, which keeps the old predicates byte-identical. (As landed in E5: these
three are the only ones, and each `…AW` proof is the address-64 proof with `aw` generalised, in
`KR/Sim/Forms/Addr32/RegAW.lean`.)

### 1.5 Group C (19 forms)

| id | forms (n) | K | M | State | Enc | reason |
|---|---|---|---|---|---|---|
| C-1 | `vmovups`, `vmovdqu` × {xmm: r,r · r,[m] · [m],r; ymm: r,r · r,[m]} (10). **Not** `[m256], ymm` (I-7, §3.5) | `Sem:952, 989` (`setAvx`, which zero-extends to 512, `Sem:171-174`; a memory destination goes to `storeAvx`, which stores `w.bytes` = 32 bytes for ymm, `Sem:457-464`) | `vmovups` (pp = 00): VEX 0F 10 L=0 `Vex:141`, L=1 `Vex:155` → `x86_vmovups_vmovupd_vmovdqu_vex_a`; VEX 0F 11 L=0 `Vex:248`, L=1 `Vex:263` → `…_vex_b`. `vmovdqu` (pp = 10, F3): VEX 0F 6F L=0 `Vex:5488`, L=1 `Vex:5523` → `…_vex_a`; VEX 0F 7F L=0 `Vex:7015`, L=1 `Vex:7050` → `…_vex_b` (the pp/L condition sits a few lines above each call, e.g. `Vex:131-133`, `:5466-5468`). `…_vex_a` `Out/MoveVex.lean:40-75` writes the register with regtype 2 (VEX.128) or 3 (VEX.256) through `write_zmmi_size` → `wz128`/`wz256` (`RegisterReadersAndWriters.lean:242-262`), which zero the bits above. Loads read through `rme_size` → `rml_size 32` → `rml256` (`LinearMemory.lean:1155-1164`), full width. `…_vex_b` `MoveVex.lean:76-113` stores through `x86_operand_to_zmm_mem` (`DecodingAndSpecUtils.lean:599-610`) | xmm forms and ymm r,r / r,[m]: equal by reading. ymm store: **unequal** (I-7) | **new VEX branch** | no alignment check in either |
| C-2 | `vzeroupper` (1) | `Sem:993` (`zeroUpper`, registers 0-15, keeps bits < 128, `Sem:177-179`) | VEX 0F 77 → `x86_vzeroupper` `Out/NonArith.lean:39` (`Vex:6555`). Read in round 1 (`NonArith.lean:39-80`): it faults on VEX.L = 1 (`:45-47`; Kraken's `vzeroupper` encodes L = 0), then rewrites zmm0-7 and, in 64-bit mode, zmm8-15 with `write_zmmi_size 64 … (zmm &&& 2^128−1)`, which goes to `wz512` and so zeroes bits ≥ 128; zmm16-31 untouched | equal by reading (both: registers 0-15, low 128 bits kept, rest zeroed; 16-31 untouched) | new VEX branch | |
| C-3 | `vpaddd` × {xmm, ymm} × {r,r,r; r,r,[m]} (4) | `Sem:1014-1017` | VEX 66 0F FE → `x86_vpaddb_vpaddw_vpaddd_vpaddq_vex` `Out/Padd.lean:325` (`Vex:11307`). Read in round 1 (`Padd.lean:325-389`): operand size 16/32 by VEX.L; src1 = zmm[vvvv] truncated to 256; src2 by `x86_operand_from_modr_m_and_sib_bytes` (loads at full width); result `simd_add_spec (8·size) 32 src1 src2` written with `write_zmmi_size size … regtype 2/3` (`:384-388`), which zeroes the bits above. The equality of `simd_add_spec_fuel` (`Padd.lean:43-62`, fuel 1024) with Kraken's per-lane add is a **stage obligation** | equal by reading at the level of operand widths and write-back; lane arithmetic a stage obligation; src1 must be a register (VEX.vvvv) | new VEX branch | `src1 = .mem` is not encodable, so the encoder gives none |
| C-4 | `mulx` r64, r32 × {r; [m]} (4) | `Sem:763-769` (lo then hi; if the two destinations are equal, hi wins) | VEX F2 0F38 F6 → `x86_mulx` `Out/Multiply.lean:307-349` (`Vex 0F38:19538`, W0 and W1, type TYPE-13) | no flags in either; register-equality order equal by reading | `Core.lean:514` returns none today | VEX encoding only |

The model's VEX store `x86_vmovups_vmovupd_vmovdqu_vex_b` **reads the destination before it
writes it**: it obtains the address from `x86_operand_from_modr_m_and_sib_bytes`
(`Out/MoveVex.lean:96-101`), which for a memory operand also performs `rme_size` at the operand
size and discards the value (`Out/DecodingAndSpecUtils.lean:547-552`; no alignment check, since
`inst_ac? = false`, `MoveVex.lean:95`). This does not block the xmm store proofs: Kraken's
`storeAvx` requires the destination bytes in `dmem` (`Sem:457-464`), and `MemAgree` then makes
the read succeed. The E10 model-run lemmas need this read step.

Planned forms of A, B and C: 135 + 62 + 19 = **216**. They are a subset of the form space of
these operations; §1.7 lists the rest.

### 1.6 Out of scope: D and E (with the code that decides it)

| group | item | why |
|---|---|---|
| D | `pshufb palignr pblendw sha256rnds2 sha256msg1 sha256msg2 adcx adox` | 0F 38 / 0F 3A → `unimplemented_three_byte_opcode` (`TwoByte:3152/3166`), which is `x86_model_error` (a gap in the translator's slice, see below; round 4 stage U1 closed it, so `adcx`/`adox` left group D: stage P5 proved them, [EXTEND-4.md](EXTEND-4.md)) |
| D | `subps addps` | 0F 58/5C → `unimplemented_x86_addps…` (`TwoByte:4173/4663`); VEX 58/5C → model_error (a gap in the translator's slice, see below) |
| D | `vmovIn vmovOut vmovq` (vmovd/vmovq) | VEX 0F 6E/7E/D6 → model_error (`brief/tools/vex0f.txt`) |
| D | `vpsrld` | VEX 0F 72 → model_error |
| D | `vmovdqu32 vmovdqa32 vprord vpternlogd`, and every zmm form | the EVEX dispatch has no instruction |
| D | legacy SSE at ymm or zmm | not encodable |
| E | `div idiv bsf bsr tzcnt lzcnt popcnt xchg cmpxchg movbe cmps scas lods andn blsi rorx sarx shlx shrx` | in the model, not in Kraken's `Operation` (`Syn:193-253`), so no Kraken program contains them. (Pointer, 2026-12-09: upstream Kraken has `bsr tzcnt lzcnt popcnt xchg rorx sarx shlx shrx`, and `btc`; round 2 proved forms of all but `xchg`, [EXTEND-2.md](EXTEND-2.md) stages S1, S3, S7; round 3 stage T1 proved `xchg`, [EXTEND-3.md](EXTEND-3.md).) |

**Where the D gaps are (correction of round 3).** The first two D rows are gaps in the Sail
translator's slice of ACL2 x86isa, not instructions missing from ACL2:
- `adcx`/`adox` exist in ACL2 x86isa (since commit 00a21a525c, "Add adcx, adox, blsi
  instructions") and are translated (`x86_adcx_adox`, `Out/ArithAndLogic.lean:91`), but no step
  reaches them: the 0F 38 / 0F 3A maps go to the stub
  `unimplemented_three_byte_opcode_decode_and_execute` (`Out/OpcodeExt.lean:236`), a
  `x86_model_error`. The same stub stops `pshufb`, `palignr`, `pblendw` and the SHA
  instructions. (Round 4: stage U1 translated the three-byte maps and removed the stub, so
  `adcx`/`adox` now execute in the model, and stage P5 proved their 8 cells in `S_ext`;
  `pshufb`, `palignr`, `pblendw` and the SHA instructions still fail, because ACL2 x86isa has
  none of them; [EXTEND-4.md](EXTEND-4.md), "Stage U1 as landed" and "Stage P5 as landed".)
- legacy `addps`/`subps` are implemented in ACL2 x86isa through its RTL floating-point library,
  which the translator cannot handle, so the translation has the stub
  `unimplemented_x86_addps_subps_mulps_divps_maxps_minps_op_en_rm` (`Out/Auxiliary.lean:182`).
Round 3 stage U2 gave the register forms of `pshufb`, `palignr`, `pblendw`, the SHA instructions,
VEX `vmovd`/`vmovq`, VEX `vpsrld` by an immediate and four EVEX operations hand-written SDM
semantics and proved them over the extended step `xstepM` (`headline_extM`,
[EXTEND-3.md](EXTEND-3.md), "Stage U2 as landed"); the model itself is unchanged.

A D form makes the refinement unprovable. The model stops with `x86_model_error`, so no `σ'`
exists, while Kraken has a defined step. Kraken's own `unimplemented` cases are different: 8-bit
`bt`/`bts` (`Sem:914, 920`) and the legacy `nonmem` AVX paths are `False` under `Effects.All`, and
need no proof.

### 1.7 The form space and what is not planned (residue)

The table counts, per operation, the cells of the form space at address size 64 (width × operand
kind), the cells already proved (existing predicates), the cells planned above, and the residue.
Operand kinds: binary ALU `r,r · r,imm · r,[m] · [m],r · [m],imm` (5; for `test` 4, because its
`r,[m]` and `[m],r` shapes both encode as `85 /r` and are counted once); unary `r · [m]`; shifts and
rotates `{r, [m]} × {imm, cl}`; widths W8 W16 W32 W64 unless the syntax restricts them
(`Syn:193-253`). Address size 32 is a separate axis: only the 22 B-3 predicates and the 16 B-1 `aw =
W32` string forms are planned at W32; **every other memory cell below, and every planned memory form
outside B-3, is residue at address size 32.** The addressing mode is a third axis: a memory cell
counts as "proved" or "planned" below when **at least one** mode of it is; the modes that are not
are counted separately under "Addressing modes" after the table.

| operations | cells | proved | planned | residue | what the residue is | reason it is not planned |
|---|---|---|---|---|---|---|
| `add adc sub sbb and or xor cmp` (8 × 5 × 4) + `test` (4 × 4) | 176 | 23 | 47 (A-1 10, A-12 26, A-16 11) | 106 | memory kinds at every width except xor RM64/MR64/MI8, cmp MI8 (proved) and adc/sbb RM64 (planned): 98; adc/sbb at W8/W16 r,r and r,imm: 8 | memory destinations: a read-modify-write library (load, op, store with one address) is new work; not in the leanXMSS census. Narrow adc/sbb: rare |
| `inc dec neg not` (4 × 2 × 4) | 32 | 3 (`Inc64`, `Inc8`, `Not64`) | 13 (A-2 4, A-13 7, A-16 2) | 16 | every memory form | read-modify-write, as above |
| `mul imul1` (2 × 2 × 4) | 16 | 0 | 4 (A-3) | 12 | W8/W16 register (4; W8 writes ax, W16 writes dx:ax); memory at every width (8) | narrow multiplies are rare in compiler output; the two-register write library comes first at W32/W64 |
| `imul` 2/3-operand (`r,r · r,[m] · r,r,imm · r,[m],imm` × W16/W32/W64; no W8) | 12 | 1 (`Imul64`) | 3 (A-16) | 8 | W16 (4); memory source at W32/W64 (4) | memory-source multiply: deferred with the memory-source family |
| `shl shr sar rol ror rcl rcr` (7 × 2 × 2 × 4) | 112 | 10 | 28 (A-4 12, A-5 8, B-2 8) | 74 | memory at every width (56); `sar` W8/W16 imm/cl (4); `shl`/`shr` W16 imm (2); `shl`/`shr` W8/W16 cl (4); narrow rotates by `cl` (8) | memory: read-modify-write. Narrow `cl` rotates: I-6 (§3.3). Narrow `sar`/`shl`/`shr` (14): **untested model paths of the same family as I-6** (`sar_spec_8`, `shl_spec_8/16`, `vendor/x86isa/Out/ShiftsSpec.lean`); plan them only after hw vectors (§6) |
| `shld shrd` (2 × 2 × 2 × {16, 32, 64}) | 24 | 1 (`Shrd64` = shrd r64,r64,cl) | 7 (A-4) | 16 | W16 (8: Kraken's count > 16 is undefined, `Sem:849, 855, 863, 868`); memory at W32/W64 (8) | W16: never emitted for leanVM code, and an undefined-result case to check against the model; memory: read-modify-write |
| `movsx`/`movsxd` (r16←r8/m8; r32←r8/r16/m8/m16; r64←r8/r16/r32/m8/m16/m32) | 12 | 0 | 8 (A-6) | 4 | r16←r8, r16←[m8], r32←[m8], r32←[m16] | r16 destinations are rare; the two r32←mem loads are cheap and can join E4 if D-P says so |
| `movzx` (r16←r8/m8; r32←r8/r16/m8/m16; r64←r8/r16/m8/m16) | 10 | 4 (`Movzx8R/8H/16R/8M/16M`, all r32) | 0 | 6 | r16 destinations (2), r64 destinations (4, of which the register forms `r64←r8`, `r64←r16` are the **one exception to §0's selection rule**) | compilers write `movzbl`/`movzwl` (r32) for zero-extension to 64 bits; the two r64 register forms are cheap (the `Movzx8R`/`Movzx16R` proofs with REX.W) and can join E4 if D-P says so |
| `mov` (`r,r · r,[m] · [m],r · r,imm · [m],imm` × 4) | 20 | 14 | 0 | 6 | W8/W16 `r,r`, `r,[m]`, `r,imm` | narrow register moves and loads are rare (movzx is used for loads) |
| `cmovcc` (`r,r · r,[m]` × W16/W32/W64) | 6 | 1 (`Cmov64`) | 1 (A-16) | 4 | W16 (2); memory source at W32/W64 (2) | memory source: Kraken reads memory even when the condition is false (`Sem:663-666`: `src.interp` first), as the model does; needs the memory-source library |
| `setcc` (`r8 · [m8]`) | 2 | 1 (`SetccR`) | 0 | 1 | `setcc [m8]` | a store form; rare |
| `push` (`imm · r · [m]` × W16/W64), `pop` (`r · [m]` × W16/W64) | 10 | 2 (`PushR`, `PopR`) | 0 | 8 | push imm, push [m], pop [m] at W64; every W16 form | `push imm`/`push [m]`: rare in leanVM code; W16 stack operations: never emitted |
| `lea` (W16/W32/W64) | 3 | 2 | 0 | 1 | `lea r16` | never emitted |
| `bt bts` (base reg W16/W32/W64 × offset reg/imm; W8 `unimplemented`) | 12 | 0 | 8 (A-8) | 4 | W16 | rare. Stage E4 landed none of the 8 planned cells ("Stage E4 as landed"): `bt` (4) is left out and recorded here under D-P; `bts` (4) is excluded for I-8. Stage E11 proved the 4 `bt` cells as `S_bt` ("Stage E11 as landed"), so of this row only `bts` (excluded, I-8) and W16 remain. The counts in this table and in §0 are the plan's and are not changed |
| `bswap` (r32, r64; r16 `undefined` in Kraken) | 3 | 0 | 2 (A-7) | 1 | r16 | Kraken `undefined`, encoder none (§1.1) |
| `movs stos` (rep × w × aw) | 32 | 0 | 32 (B-1) | 0 | — | — |
| `mulx` | 4 | 0 | 4 (C-4) | 0 | — | — |
| `vmovups vmovdqu` (xmm, ymm × 3 kinds) | 12 | 0 | 10 (C-1) | 2 | `[m256], ymm` stores | I-7 (§3.5) |
| `movups movaps movdqu movdqa` (xmm × 3 kinds; ymm/zmm not encodable as legacy SSE) | 12 | 0 | 12 (A-14) | 0 | — | — |
| `paddd pshufd` (xmm × `r · [m]`) | 4 | 0 | 4 (A-15) | 0 | — | — |
| `vzeroupper` | 1 | 0 | 1 (C-2) | 0 | — | — |
| `vpaddd` (xmm, ymm × `r,r,r · r,r,[m]`; zmm is D, §1.6) | 4 | 0 | 4 (C-3) | 0 | — | — |
| `cld std nop jmp call jcc ret nopalign` | — | most | A-9..A-11 | 0 | — | — |

Residue total: 106 + 16 + 12 + 8 + 74 + 16 + 4 + 6 + 6 + 4 + 1 + 8 + 1 + 4 + 1 + 2 = **269 cells**
at address size 64, plus the address-size-32 variants of every memory cell outside B-3. (Pointer:
round 2 proved 210 of the 269 and all 94 mode variants below; [EXTEND-2.md](EXTEND-2.md), "Round 2
summary", lists the 59 cells that remain. Round 3 brought them to 25 and round 4 to 1: stage P4
fixed I-6 and I-7 in the pinned translator and proved the narrow rotates by `cl` (8 register, 8
memory) and the two `[m256], ymm` stores of the rows below, and stage P1 the six `push`/`pop` cells;
only `bswap r16` remains, which Kraken leaves `undefined`. [EXTEND-3.md](EXTEND-3.md),
[EXTEND-4.md](EXTEND-4.md), "Round 4 as integrated".) The largest single block is the
**memory-operand family**: 98 + 16 + 56 + 8 = 178 cells of the binary ALU, unary, shift and
shld/shrd operations, mostly read-modify-write destinations (`cmp`/`test` memory forms and `r,[m]`
sources only read). It needs one new library lemma (load at an address, operate, store at the same
address, `MemAgree` preserved; the existing `XorMR64`/`XorMI8` proofs are its pattern), after which
each cell is thin. Open decision **D-P** (§7) asks whether to add it as a stage.

The counts were made by hand from the `Syntax.lean` constructors and the predicate list
(`grep -rhoE "^def [A-Z][A-Za-z0-9]+ \(i : Instr\) : Prop" KrakenRefinement/Sim
KrakenRefinement/Programs3a20`). A count may be off by a cell where a predicate covers a
sub-case (for example `CmpRaxImm` is the `rax` case of `cmp r64,imm`, counted once).

**Addressing modes (round 2).** Kraken's memory operand is `AddrExpr = ⟨base : Option RegOrRip,
idx : Option AddrIndex, disp⟩` (`Syn:135-139`), so it has four modes: base+disp,
base+index·scale+disp, rip-relative and base-less (absolute disp32, or index·scale+disp32 with
no base). The encoder emits all four (`memMod`, `KR/Encoder/Core.lean:185-215`: rip at
`:195-197`, base-less at `:198-203`, base register from `:204`). The proved memory predicates
admit these modes (listed by `brief/round2/modes.py`, run directory, which prints each
`def … (i : Instr) : Prop` whose body has a memory operand, with its `⟨base, idx, disp⟩`
pattern):

| mode admitted | predicates (file:line) |
|---|---|
| base+disp only (`idx = none`) | `MovLoad` (`Sim/Forms/MovLoad.lean:18`), `MovStore` (`Sim/Forms/MovStore.lean:18`), `MovLoad32` (`Sim/Lib/MovLoad32.lean:329`), `MovStore32` (`Sim/Lib/MovStore32.lean:104`), `MovMI64`/`MovMI8`/`MovMI16` (`Sim/Forms/NarrowMem/MovMI.lean:17/93/158`), `MovMI32` (`Programs3a20/MovMI32/Sim.lean:22`), `XorRM64BD` (`Sim/Forms/MemAlu/XorRM.lean:21`), `XorMR64` (`Sim/Forms/MemAlu/XorMR.lean:23`), `Lea64BD` (`Sim/Forms/MemAlu/Lea.lean:20`): 11 |
| base+index only | `MovLoadIdx`/`MovStoreIdx` (`Sim/Forms/MovIdx.lean:22/27`), `XorRM64BI` (`XorRM.lean:26`), `Lea64BI` (`Lea.lean:24`): 4 |
| both (`ix : Option AddrIndex`) | `MovStore8`/`MovStore16` (`Sim/Forms/NarrowMem/MovStore.lean:36/40`), `Movzx8M`/`Movzx16M` (`NarrowMem/Movzx.lean:30/34`), `XorMI8`/`CmpMI8` (`NarrowMem/AluMI8.lean:22/25`), `Lea32` (`NarrowMem/Lea32.lean:18`): 7 |
| rip-relative | `LeaRip`/`MovLoadRip` (`Sim/Lib/RipRel.lean:31/107`), `CallGot` (`Sim/Forms/Control/CallGot.lean:26`): 3 |
| base-less | none |

**Every planned memory predicate takes `ix : Option AddrIndex` with base `some (.reg b)`**, as
`Movzx8M` does, through `krAddrIx` (`Sim/Forms/NarrowMem/OperandIx.lean:30`). This applies to A-1
`r64,[m]`, A-6 `[m8]/[m16]/[m32]`, A-11 `jmp [m]`/`call [m]`, and the `[m]` forms of A-14,
A-15, C-1, C-3 and C-4. So base+disp and base+index are one predicate per form, and the counts of
§1.1-1.5 stand. Rip-relative and base-less are not admitted by any planned predicate. The B-3
predicates at address size 32 admit the same modes as their W64 originals.

The **mode residue** at address size 64 (variants of cells counted as proved or planned above):

| residue | variants | count |
|---|---|---|
| (a) base+index for cells proved only at base+disp | `mov` W32 load and store (`mov (%rdi,%rcx,4), %eax`), `mov [m],imm` at W64/W32/W16/W8, `xor [m],r64` | 7 |
| (b) rip-relative, proved cells | every proved memory cell except `mov r64,[m]`, `lea r64` and `call [m]`: `mov` W64 store, W32 load/store, W8/W16 store, `mov [m],imm` ×4, `movzx` [m8]/[m16], `xor r64,[m]`, `xor [m],r64`, `xor`/`cmp [m8],imm`, `lea r32` | 16 |
| (b) rip-relative, planned cells | `adc`/`sbb r64,[m]` (2), `movsx` loads (3), `jmp [m]` (1), A-14 (8), A-15 (2), C-1 (6), C-3 (2), C-4 (2) | 26 |
| (c) base-less, every proved or planned memory cell | 19 proved cells (the 16 of (b) plus `mov r64,[m]`, `lea r64`, `call [m]`) and the 26 planned | 45 |

Mode residue total: 7 + 16 + 26 + 45 = **94 variants**. Reasons: (a) is the cheapest and the most
used (array indexing); each variant reuses `krAddrIx` and is a thin form (60-100 lines, §5.2).
(b) needs the `RipRel` library (`KR/Sim/Lib/RipRel.lean`) per form; compilers emit rip-relative
operands for globals and constant pools (for example SSE constants), so (b) for A-14 loads is the
next most useful. (c) addresses are absolute, which position-independent code does not use; we
have not checked whether every leanVM build is position-independent. D-P (§7) covers this residue
too.

## 2. Statement design

### 2.1 New predicates (exact Lean)

These definitions are in new files only (§5.1). Each `S_<batch>` is a disjunction of the
batch's form predicates, as `S_xmss` is (`KR/Sim/Xmss.lean:24`), with a Boolean classifier and a
soundness lemma (`<batch>B`, `<batch>B_sound`). The text is in `KR/Ext/Set.lean`,
`KR/Ext/SetX.lean` and the batch files `KR/Sim/Forms/*.lean`.

**The E0 shape as landed (stage E0, superseding rounds 2-3).** Rounds 2-3 planned
`S_ext i := S_xmss3a20 i` at E0, with E1 creating `S_A` and E5 creating `S_B`. That does not
survive parallel stages: E1-E4 and E8 all add to `S_A`, and whichever lands first would have to
create it. E0 therefore lands the final three-way shape at once, with `S_A` and `S_B` as the
empty disjunction:

```lean
-- KR/Ext/Set.lean (E0)
def S_A (i : Instr) : Prop :=
  False
def S_B (i : Instr) : Prop :=
  False
def S_ext (i : Instr) : Prop := S_xmss3a20 i ∨ S_A i ∨ S_B i
theorem xmss3a20_le_ext : ∀ i, S_xmss3a20 i → S_ext i := fun _ h => Or.inl h
```

The `False` is the value of an empty disjunction, not a placeholder for an unproved form: at E0,
`S_ext i ↔ S_xmss3a20 i`, so `headline_ext` says exactly what `headline_990` says. A stage that
lands batch `S_<b>` appends one line `  ∨ <Ns>.S_<b> i` to the body of `S_A` or `S_B`, and one
line `    | exact <Ns>.instrSim_<b>` to the proof of `instrSim_A` or `instrSim_B`
(`KR/HeadlineExt.lean`), which splits `∨` at reducible transparency whatever the length (so a
batch predicate must be a `def`, not an `abbrev`). `S_ext`, `xmss3a20_le_ext` (statement and
proof), `instrSim_ext` and every statement of `KR/HeadlineExt.lean` then stay byte-identical in
every stage. The protocol is in the header of `KR/Ext/Set.lean`.

So the landed bodies keep the `False` disjunct for good: after E1-E8 they read
`False ∨ S_aluCarry i ∨ S_reg32 i ∨ …` and `False ∨ S_string i ∨ …`, equivalent to the first
block of this section without the `False`. A stage embeds its batch in `S_ext` with the tactic
`ext_embed` (`KR/Ext/Set.lean`), which does not depend on the disjunct's position.

### 2.2 Monotonicity and the derived headlines

`KR/Ext/Mono.lean` proves `refinementFor_mono`, `refinementSigFor_mono` (and, from EL,
`refinementStep1For_mono`): `RefinementFor` is antitone in the instruction set. The old
`headline` (`KR/Headline.lean:74`) and `headline_990` are **not** re-proved through
`headline_ext`; `headline_of_ext`, `headline_990_of_ext` and `headline_sig_of_ext` sit beside
them, so a reviewer can check that the extension strengthens the old result without any old
proof changing. A program that uses new forms gets its own `ProgIn S_ext` theorem, by
`decide +kernel` on the classifier. The step1 forms are §2.6.

### 2.3 Hypotheses

**No new hypothesis.** `RefinementFor`'s hypotheses are `ProgIn`, `Encodable`, `R` and
`Eventually step1C`. They stay exactly as they are. S grows, which weakens `ProgIn`, so the
theorem gets stronger.

There is one narrowing that a reviewer could read as a hidden side condition. B-2's predicates
require `e = .int64 c` and `(c.toBitVec.take 8).toNat &&& 0x1f ≤ width`. This is a property of the
form, decided statically by the classifier, and not a hypothesis. Under lean-spec-authoring it is
"forced by the mathematics": §3.3 gives the instance that breaks without it (`rolb $9, %al`,
`issues/6-model-narrow-rotate/README.md`). It is a restriction of the claim, and it is said so in
`S_rot816`'s docstring and in `doc/evidence`.

**Non-vacuity plan.**
- (1) For each batch, a synthetic program with one instruction of every new form, and
  `ProgIn S_ext prog` by `decide +kernel`. This mirrors `xmss3a20B` (`KR/Programs3a20/Set.lean`).
- (2) `Encodable Enc.enc hints prog` for that program, by `decide +kernel`. This also shows that
  the encoder accepts every form.
- (3) `R` is satisfiable for its start states by `rTotal` (D0, encoder-generic).
- (4) **One `Eventually step1C` run per stage** (E1-E8 and E10), each through at least one form
  of that stage whose Kraken step is not `False`, from a start state of the stage's program.
  For E2 the run is through `neg`; for E6 through `rep movsb` with count 2, as the existing
  one-step memcpy witness does (`doc/evidence/headline.md`). Then `headline_ext` applied to
  that program and state has satisfiable hypotheses and a non-trivial conclusion, and vacuity
  through a Kraken `False` (§1, Effects.All) is excluded family by family.
- (5) **`headline_extX` (E10 deliverable).** A mixed program, for example
  `[add rax, rbx; vmovdqu xmm0, [rdi]; movaps xmm1, [rsi]; ret]`, with `ProgIn S_extX` by
  `decide +kernel`, `Encodable Enc.encX hints` by `decide +kernel` (no `Enc.enc` hint vector
  exists for it, which is the point), `R Enc.encX` by `rTotal`, and an `Eventually step1C` run
  through the VEX form and the SSE form. The `movaps` address is 16-byte aligned in the start
  state, so Kraken's step is not `gp_unaligned` (= `False`).
- (6) **Step1 route (§2.6), a joint witness on one program.** Take
  `p := [push rbx; mul rbx; rep movsb; pop rbx; jmp rax]` (it needs `mul` from E2, `rep movsb`
  from E6 and `jmp r64` from E4 in `S_ext`). The witness gives every premise of
  `headline_ext_step1X` on `p` at once: `ProgIn S_ext p` and `Encodable Enc.enc hints` by
  `decide +kernel`, `stackCheckX p = true` (hence `StackDisciplineX p`) by `decide +kernel`
  together with `stackCheck p = false` (so `p` is outside the old discipline), `R` by `rTotal`,
  `DomMargin` and `StackNear` from a start state with `rsp` mapped, as in `start_lift_hyps`
  (`KR/Headline/Step1.lean:315`), and an `Eventually (step1 Host.exe)` run through `mul` and
  `rep movsb` (count 2) to the `jmp`, whose post is `CanonSucc`. A second program,
  `[mul rbx; ret]`, gives the same for `headline_ext_retX` with the ret-shaped post (`pc = r`,
  `rsp` 8 above). **Where it lands:** the `stackCheckX`-only part (`decide +kernel` on `p` as a
  `Program`, which needs no `S_ext` membership) lands in EL; the joint witness lands in the
  later of EL and E6 (E2 and E4 precede E6 in the stage order, §5.1).

### 2.4 Byte-identity of existing files

`InstrSimFor E S` quantifies over every `Host`, so a program mixing scalar and VEX
instructions is not `Encodable Enc.enc`. Option (a), taken (D-N): a separate encoder `Enc.encX`
and two transfer lemmas, `instrSim_transfer` (a Host substitution, proved in E9) and
`refinementFor_enc_restrict`; option (b), editing `Enc.encodeAt` in place, would have changed a
constituent of every existing statement and was the fallback only.

**Check, per stage:**

```
git diff --diff-filter=MDR --stat <stage-base> -- KrakenRefinement compose \
  ':!KrakenRefinement.lean' ':!KrakenRefinement/Ext' ':!KrakenRefinement/HeadlineExt.lean'
```

The output must be empty (new files are allowed anywhere). Then compare the `.olean.hash` files
of `Headline`, `Headline990` and `Programs3a20.Set` before and after, both snapshots in the same
worktree: the hash of an unchanged module can differ between checkouts
(`Statement/Defs.olean.hash` is `6cacb1dd9f428912` in the main checkout and `0fef301f84f142c3`
in some worktrees, for the same source).

### 2.5 Compile check of §2

The Lean of §2.1-2.4 was compiled in a scratch file outside the repository,
`brief/round1/Stmt.lean` in the run directory (90 lines, sha256 `a957a31e…0af0be`; user 0.53 s,
maxrss 1832012 KB, exit 0, `sorry` only in `instrSim_transfer`). The planned E0 shape and every
statement of §2.6 were compiled in `brief/round2/Stmt2.lean` (150 lines, sha256
`d9b0a971…ea4e65`; user 0.60 s, maxrss 1846708 KB, exit 0, `sorry` only in
`eventually_step1C_of_step1X`, `stackDisciplineX_of` proved). Both were superseded by the landed
files.

### 2.6 The step1 route: `RefinementStep1For` for programs with new forms (round 2)

`RefinementStep1For` (`KR/Headline/Step1.lean:45`) needs `StackDiscipline`, whose
`rspKind` (`KR/Lift/Kinds.lean:60-82`) says `other` for `mul`, `imul1`, `mulx`, `rcl`, `rcr`,
`movs`, `stos`, `jmp` through a register or memory and every `.avx` instruction: 85 of the 216
forms. Tier 1 (E0) is the one-liner `headline_ext_step1`; tier 2 (EL, D-R (a)) is a parallel
classifier `rspKindX`/`StackDisciplineX` in new files `KR/Ext/Lift/{Kinds,Step1,Check}.lean`.
Its statements were compile-checked in scratch before EL (the round-2 scratch file of §2.5, and a
`brief/round3/Stmt3.lean`, 185 lines, sha256 `ca4a37b1…cdc7d08`, with the three remaining
derivations: user 0.66 s, wall 0.84 s, maxrss 1843504 KB, exit 0).

**Landed (stage EL).** Every declaration above is in `KR/Ext/Lift/` as stated, with
`eventually_step1C_of_step1X` proved (all classes, including the `rep` induction and `safe_avx`)
and the `stackCheckX` part of §2.3 (6) (`stackCheckX_witness`, `stackCheck_witness_false`,
`stackCheckX_mulRet`); evidence in `doc/evidence/lift.md` §8.

In E10, `headline_extX_step1X : RefinementStep1XFor Enc.encX S_extX` follows the same way from
`headline_extX`; it is the step1 result for SSE and VEX programs.

**Why each new class is sound.** The lift's invariant is `StackTop ∧ (AtSub → StackNear)`
(`AtSub`, `LiftInv`, `KR/Lift/Step1.lean:205-212`).
- The new `keep` operations: `rsp` and the data-memory domain are unchanged and the pc falls
  through, so `KindPost .keep` (`KR/Lift/Kinds.lean:98`) holds. `mul`/`imul1` write
  rax/rdx (or ax), `mulx` writes `hi` and `lo` (both checked), `rcl`/`rcr` write `d` (checked);
  `movs`/`stos` write rsi, rdi, rcx and store into mapped memory (a store keeps the domain,
  `safe_store`); the `avxKeep` operations write vector registers or store. Each needs a
  `safe_*` lemma like `safe_keepOp` (`:153-161`). For `rep` strings it is an induction over
  `repeatString` (`Sem:610-613`); for `.avx` a new `safe_avx` over `AvxOperation.interp`, since
  `safe_regular` (`:177-181`) covers `.regular` only.
- `jmpInd`: `KindPostX .jmpInd s' := Keep d s'.data` (the pc is unconstrained, as for `call` and
  `ret`, `:105-106`). The pc half of `CanonSucc` needs nothing: it comes from `CodeFits` at the next
  instruction (`pc_of_eventually`, `KR/Lift/Step1.lean:115`). The rsp half needs the invariant to
  extend to `(AtSub ∨ AtJmpInd) → StackNear`. At an indirect `jmp`, `StackNear` holds (the
  invariant), and the jump keeps `rsp` and the domain, so `StackNear` holds at the target, whatever
  it is, including a `sub` or another indirect `jmp`. An `AtJmpInd` state reached by falling through
  has an `Establishes` predecessor by the new clause (as `establishes_of_atSub`,
  `KR/Lift/Step1.lean:229-240`); reached through a label it is impossible, because the predecessor
  directive is an instruction (as `not_atSub_label`, `:242-250`); reached by `call`, `ret`, `push`,
  `pop` or another indirect `jmp`, `StackNear` holds already.

**The restriction, and what it leaves out.** The rule "an indirect `jmp` directly follows an
`Establishes` instruction" is the cheapest sound rule, not the only one. The tail-call shape
`pop %rbx; jmp *%rax` passes. Two shapes fail: a jump-table `jmp *%rax` after
`movslq (%rcx,%rax,4), %rax; add %rcx, %rax` (its predecessor does not establish), and the tail
call that releases its frame without a pop, `add $n, %rsp; jmp *%rax` (rejected twice: the
`addRsp` clause wants an `Establishes` or `ret` successor, and the `jmpInd` clause an
`Establishes` predecessor). Such programs stay outside the step1 route; they are still covered
by `headline_ext` (whose `Eventually step1C` premise the caller supplies directly). Two ways to
widen it: a state-dependent fact (the target is a label of the program, or `StackNear` at the
jump), a hypothesis of the kind §3.3 (ii) rejects; or, not claimed and unproved, a static
forward analysis in `stackCheckX`: a "possibly not near" bit set after `subRsp`/`addRsp`, cleared
by an `Establishes` instruction (and by `push`, `pop`, `call`, `ret`), kept by `keep`, `branch`,
`jmp`, `access` and `jmpInd` (which keep `rsp` and the domain, `KR/Lift/Step1.lean`'s `lift_step`
uses only `hst.1.of_keep` for them), propagated along fall-through and label targets, admitting
an indirect `jmp` wherever the bit is clear. That would need no new hypothesis; it is a follow-up
under D-R, not part of EL.

**Byte-identity.** Every declaration above is in new files. `rspKind`, `StackDiscipline`,
`RefinementStep1For`, `headline_step1`, `headline_ret`, `headline_990_step1`, `headline_990_ret`
and `compose/` are untouched; `stackDisciplineX_of` and `refinementStep1_of_step1X` are the
proved relation that keeps the old step1 headlines derivable from the new ones. The alternative,
an in-place edit of `KR/Lift/Kinds.lean`, changes `StackDiscipline`, a constituent of
`headline_step1`, `headline_ret`, the 990 versions and the compose theorems; it would need the
statement-change profile and a `compose/` rebuild, and is rejected as the default (**D-R**, §7).

## 3. Group B designs

### 3.1 `rep movs` / `rep stos`: one Kraken step, count+1 model steps

**Facts.**
- Kraken `movs rep` (`Sem:646-653`) runs `repString step [.rsi,.rdi] s next` when `rep` is set.
  `repString` (`Sem:619-628`) reads `count` from rcx at the address size. For count 0 at W32 it is
  `undefined (clear : Bool)`: either all three registers are written back as 32-bit registers,
  or none is. Otherwise it runs `repeatString step count`, which does `count` iterations, each
  followed by `rcx := rcx − 1` at the address size (`Sem:610-613`).
- Each iteration loads at `stringPtr .rsi` and stores at `stringPtr .rdi`, both zero-extended
  from the address size (`Sem:601-602`). It then steps rsi and rdi by ±w bytes, by DF
  (`Sem:647`). `stepString` writes the register at the address size, and a W32 write
  zero-extends.
- The model's `x86_movs` (`Out/String0.lean:43-149`) has an F3 prefix:
  - With rcx = 0 (at the address size), it only writes rip.
  - Otherwise it does one iteration and decrements rcx, and **does not write rip** (rip is
    written only without the rep prefix).
  - So a Kraken step with count c is c+1 model steps; the last one sees counter 0 and advances
    rip.
- Without F3 it is one iteration and rip advances.
- Pointers: at address size 4 they are zero-extended; at 8 they are sign-extended with a
  canonical check. A non-canonical address gives `model_error`.
- DF is read from rflags; the step is ±size; 32-bit writes zero-extend.
- `x86_stos` (`Out/String0.lean:350`) has the same structure (`String0.lean:350-420`: the
  F3/counter test at `:358`, the canonical check at `:375`).

**Statement fit.** `InstrSimFor`'s conclusion is `∃ n σ' s', runN n σ = some σ' ∧ …`
(`KR/Glue/Reduction.lean:72`). n = c+1 fits with no change to the statement.

### 3.2 `rcl`/`rcr`: undefined flags

- At W32 and W64 they are A-5 (§1.1). Kraken's OF is `undefined setof` for count ≠ 1 (`Sem:892,
  900`). The model's OF for count ∉ {0,1} is in `undefined_flags`
  (`Out/RotatesSpec.lean:140-145`), so `write_user_rflags` draws it from the choice source. The
  proof instantiates Kraken's `setof` with the model's drawn bit. This is the AF pattern of
  `instrSim_xorRR`.
- Count 0: both sides keep every flag and write the destination unchanged. Kraken's
  `s.set dst a` (`Sem:889`) writes a 32-bit destination with zero-extension, so for r32 with
  count 0 the upper half is cleared. The model's `x86_sal_sar_…` must do the same for size 4.
  This is a **stage obligation**: check `RotateAndShift.lean:45-166` for the count-0 write-back
  at size 4.
- `cl` forms: the count is `rcx & 0x3f` or `& 0x1f` on both sides (`Sem:559-560`;
  `RotateAndShift.lean`, countmask).

### 3.3 I-6: the 8- and 16-bit rotates

**Facts.**
- `rotate_left_bits x width places = (x <<< places) ||| (x >>> (width − places))`
  (`Out/Prelude.lean:370-373`). The right rotate is symmetric (`:383-386`).
- When `places > width`, the second shift amount is negative. Sail's `>>>` by a negative Int is a
  left shift, so the result is not a rotation (`doc/evidence/c2-aluImm.md:290-320`).
- The masked count is 0..31. It is wrong for:
  - rol/ror at width 8 for m ∈ 9..31 and at width 16 for m ∈ 17..31;
  - rcl/rcr (width 9 or 17) for m ∈ 10..31 and 18..31.
- For m ≤ width the formula is a correct rotation. When m = width the result is x, which equals a
  rotation by m mod width = 0.
- Hardware confirms the rol/ror cases: 436 MODEL WRONG vectors
  (`issues/6-model-narrow-rotate/README.md`). rcl/rcr are wrong by reading only.

**Recommended default: (i).** It has no statement change, no new trust and no change to proved
files.

Hardware evidence for the bound: the HW run's MODEL WRONG vectors all have masked count > width
(`README.md`, "all 436 … masked count > width"). The new hw vectors (§6) must include m = width
and m = width + 1 for each of the 8 forms, so that the boundary is tested on the CPU, including
rcl/rcr, which were never hardware-tested.

Literal-only is a real restriction. A count given as a label expression (`ConstExpr.label …`)
is excluded even when its value is small. Compilers emit literal rotate counts, so we accept it.

Report I-6 upstream (it is not filed, per `README.md`). If the model is fixed upstream, (iii)
becomes a re-vendor and not a trusted edit. (Round 4 stage P4: I-6 has since been filed upstream
as rems-project/sail-x86-from-acl2#8; P4 fixed it in the pinned translator, I-200, so the model is
regenerated with the fix rather than edited, and every count and `%cl` is proved: `S_rot816X`,
`S_rmwShiftNAll`. [EXTEND-4.md](EXTEND-4.md), "Stage P4 as landed".)

### 3.4 Address size 32 (D-H, encoder 0x67)

**Facts.**
- `memMod` emits 0x67 for `aw = .W32` and refuses rip-relative at W32
  (`memMod`, `KR/Encoder/Core.lean:185-215`: 0x67 at `:188`, the rip refusal at `:196`).
- `AddrExpr.interp` computes `BitVec.ofInt 32 (base + idx + disp)`, with base and index taken as
  `toAddressSize.signed` (`Sem:481-489`). Loads and stores zero-extend it to 64
  (`RegOrMem.interp`, `Sem:491ff`).
- The model, at address size 4, computes the effective address mod 2^32 and zero-extends it.
  Signed and unsigned agree mod 2^32. This is by reading; a stage lemma `ea32_eq` will prove it.
- The canonical check is trivially true below 2^32, but `MemAgree` already requires canonical dmem
  anyway.
- Count-0 `rep` at W32 is `undefined` in Kraken (§3.1 point 5). It is harmless.

**Recommendation.** Re-open D-H and include W32. The cost is 22 thin variants (B-3) plus an
address-32 library of about 300 lines (estimated), and it removes a documented narrowing (DESIGN
§3.8). The `PositionIndependent`/`Labels` story is unaffected, because rip-relative forms stay
W64.

### 3.5 I-7 (new): the model's VEX.256 store writes 128 bits and zeroes the rest

Found in round-1 review. **Facts:**
- `vmovups`/`vmovdqu [m256], ymm` (VEX 0F 11 L=1 `Vex:263`, VEX F3 0F 7F L=1 `Vex:7050`) run
  `x86_vmovups_vmovupd_vmovdqu_vex_b` (`Out/MoveVex.lean:76`), which stores through
  `x86_operand_to_zmm_mem` (`:108`).
- Its memory branch is `wme_size proc_mode operand_size addr seg_reg (bits_of_int operand 128) …`
  (`Out/DecodingAndSpecUtils.lean:599-610`). `wme_size` takes `sailval : BitVec 128`
  (`Out/TopLevelMemory.lean:534`), and `wml_size 32` writes `bits_of_int sailval 256`
  (`Out/LinearMemory.lean:1182-1192`): the low 128 bits of the register, then 16 zero bytes.
- Kraken's `setAvx` on a memory destination goes to `storeAvx`, which stores all `w.bytes` = 32
  bytes of the value (`Sem:457-464`).
- So for any state with ymm[255:128] ≠ 0 the successor memories differ, and no choice-source
  draw repairs it: `InstrSimFor` is **false** for these two forms. The probe
  `#eval (bits_of_int ((2:Int)^200 + 5) 128 : BitVec 128)` gives `5#128`
  (review probe `brief/review2/Probe.lean`, run directory).
- The same helper serves `vmovaps`/`vmovdqa [m256], ymm` (`MoveVex.lean:183`), which are not
  Kraken forms. xmm stores (`operand_size = 16`) are unaffected. Loads are unaffected: they go
  through `rme_size` → `rml_size 32` → `rml256` (`LinearMemory.lean:1155-1164`), full width.
  `vpaddd ymm` writes its register through `write_zmmi_size 32` → `wz256` (`Padd.lean:384-388`).

**Recommendation:** (i), record I-7 in DESIGN §7 when stage E10 starts, add the mandatory hw cell
"ymm store with a non-zero upper half" (§6) to confirm the CPU stores all 32 bytes and the
model does not, and report I-7 upstream together with I-6. (Round 4 stage P4: fixed in the pinned
translator, I-201, by forcing `wme-size`'s value to `bits(256)`; the ymm stores are proved,
`S_vexStoreY`. [EXTEND-4.md](EXTEND-4.md), "Stage P4 as landed".)

## 4. Group C and R's configuration

### 4.1 What the model's VEX decode checks

- `x86_fetch_decode_execute` (`Out/Step.lean:12552`) routes C4/C5 at about `:12579-12590` to
  `vex_decode_and_execute` (`Out/VexOpcodesDispatch.lean:21869-21957`).
- That function faults (#UD) on a REX prefix, LOCK, F2, F3 or 66 before VEX (`:21871-21884`) and
  on an illegal m-mmmm (`:21896-21897`). It then dispatches on the map (`:21941-21956`).
- It reads no control register.
- The VEX operations call `chk_exc_fn` with the `":LEGACY"` context (for example the
  `vmovdqu` path, `brief/tools/vex0f.txt`):
  - For TYPE-VEX-GPR and TYPE-13 (`mulx`), it checks only the feature flags
    (`DispatchMacros.lean:43-47`), which are the constant 1 (`Prelude.lean:37-46`).
  - For the other types it checks CR0.TS, CR4.OSFXSR and CR0.EM (`DispatchMacros.lean:51-66`),
    and all three pass under R's pins.
- `_get_cr4bits_osxsave` is read only at `TwoByteOpcodesDispatch.lean:432, 453, 8905, 8953, 9024`
  (xgetbv, xsetbv, xsave/xrstor). None of these is a Kraken operation.
- The model's `Register` inductive (`Out/Defs.lean:270-310`) has no XCR0 entry, and only the type
  `xcr0bits` exists (`Defs.lean:160`). **Correction (round 3, stage U2):** the state does hold
  XCR0, as `ctrs[16]` (`Defs.lean:344`, a 17-entry `ctrs`; the index of ACL2 x86isa's `*XCR0*` at
  78cd95e). R pins it to 0 (`userInitVal`), and the model's handlers for Kraken's operations do
  not read it, so the conclusion below stands. Earlier versions of this section said "the model
  has no XCR0 register", which was wrong. See `issues/131-manual-osxsave-xcr0/`.

**Conclusion.** Under the current R (`userInitVal`: CR4 = 0x620, OSXSAVE = 0,
`KR/Statement/Defs.lean:222`), every C form executes in the model. Provability needs no R change.

### 4.2 Upper vector state

- `RegsAgree` already relates all 32 zmm registers in full (`σ.regs.get? .zmms = some (zmmVec
  d.zmms)`, `KR/Statement/Defs.lean:253-255`).
- VEX.128 and VEX.256 writes zero bits ≥ 128 or ≥ 256 in both semantics. Kraken uses `setAvx`,
  which goes through `RegZmms.set`, which zero-extends (`Sem:171-174`). The model uses regtype
  2 or 3, which goes through `wz128`/`wz256` (`RegisterReadersAndWriters.lean:242ff`).
- Legacy SSE writes keep the upper bits on both sides (§1.3).
- VEX.256 **stores** differ (I-7, §3.5): the model writes the low 128 bits and 16 zero bytes.
  The two ymm store forms are excluded. (Round 4 stage P4 fixed this in the translator, I-201, and
  proved them.)
- `vzeroupper` acts on registers 0-15 on both sides.

So no new R clause is needed. The proof cost is a library that reasons about `zmmVec` updates at
128 and 256 bits. It is estimated at 400-800 lines and shared with A-SSE (an extrapolation).

### 4.3 The fidelity gap, and option D-K

On hardware, VEX instructions #UD unless CR4.OSXSAVE = 1 and XCR0 enables SSE and AVX state.
Linux user processes run with both set. R pins OSXSAVE = 0, a configuration in which a real CPU
would fault on every C form. The model does not model that fault. The theorem remains a true
statement about the model, but its configuration is not the hardware configuration for VEX code.
This is the same class of gap as the AC pin and `movaps` (§1.3): the model is more permissive than
hardware under the pin.

**Recommendation:** (a) now, and (b) as a separate later stage if hardware-faithful configuration
for VEX programs is wanted. C itself is not a statement-change stage. (Round 4 stage S: by user
decision option (c) was taken. `userInitVal` now pins CR4 = `0x40620` and XCR0 = `0x2E7`, Linux's
values on the reference host. The headline statements keep their text and their meaning changes
through `R` ([EXTEND-4.md](EXTEND-4.md), "Stage S as landed"; DESIGN §3.3, decision D-K).)

### 4.4 Encoder work for C and SSE

`Enc.encodeAt` returns `none` for `.avx` (`KR/Encoder/Core.lean:561`) and for `mulx`; E9
added the VEX and SSE branches in `KR/Encoder/Vex.lean` ("Stage E9 as landed").

## 5. Implementation plan

### 5.1 Stages

Each stage runs the implement / adversarial-review / fix lifecycle and merges only when its last
review is clean, as in DESIGN §6.6.

**Rules for every stage:**
- Each file elaborates in under 60 CPU-s (`doc/evidence/stageC-plan.md`).
- **Shared files.** Every stage E1-E8 (and E11) also appends to files that E0 creates:
  `KR/Ext/Set.lean` (adds its batch predicate to `S_A` or `S_B`), `KR/HeadlineExt.lean` (appends to
  the proof of `instrSim_A` or `instrSim_B`; the text of `headline_ext` never changes),
  `test/headline/Axioms.lean` (appends an import of each of its modules that `KR/HeadlineExt.lean`
  does not import, at least its embedding module, which imports `KR/Ext/Set.lean`, and its §2.3 (4)
  witness module, which imports `KR/HeadlineExt.lean`, and `#check_std_axioms` lines for its
  theorems) and the root `KrakenRefinement.lean` (appends its imports). E10 and E12-E15 do the same
  with `KR/Ext/SetX.lean`. So the text `RefinementFor Enc.enc S_ext` stays, but `S_ext` grows at
  every stage. Each change must be a **strengthening**: the stage proves, in its defence's scratch
  file, `∀ i, S_ext_prev i → S_ext i` (one line: the new disjunction contains the old one). Under
  the landed E0 shape (§2.1) `xmss3a20_le_ext` and its proof `Or.inl h` are fixed from E0 and no
  stage edits them; a stage appends one disjunct line and one `| exact instrSim_<b>` line per batch
  (protocol in the header of `KR/Ext/Set.lean`). A stage proves the embedding of its batch, `∀ i,
  S_<b> i → S_ext i` (for `progIn_mono` in §2.3 (1), (4)), with the tactic `ext_embed` of
  `KR/Ext/Set.lean`, never with an `Or.inl`/`Or.inr` chain: the position of its disjunct changes
  when another stage's line is merged, and a positional proof in the stage's own file would then
  fail. `headline_of_ext`, `headline_990_of_ext`, `headline_sig_of_ext` and (from EL)
  `headline_step1_of_ext`, `headline_990_step1_of_ext` go through `xmss3a20_le_ext`, so their text
  compiles unchanged from E0 on. No stage removes or narrows a disjunct.
- **EL and the shared files.** EL's headlines live in `KR/Ext/Lift/Headline.lean`, a file EL owns
  (it imports `KR/HeadlineExt.lean` and is rebuilt when a stage appends to it), so EL
  does not edit `KR/HeadlineExt.lean` or `KR/Ext/Set.lean`. EL does edit
  `test/headline/Axioms.lean` (adds an import of `KR/Ext/Lift/Headline.lean`, which is outside
  `HeadlineExt.lean`'s import cone, and its names) and the root imports; when EL runs in parallel
  with another stage, the two edits to those two files are merged in landing order, each being
  an append. A later widening of `extraKind` (for example adding `movs`/`stos` or `.avx` after
  tier 2 has landed, §7) changes `StackDisciplineX`, a constituent of `headline_ext_step1X` and
  `headline_ext_retX`. Like an `S_ext` growth it must be a strengthening: the stage proves in its
  defence's scratch file `∀ p, StackDisciplineX_prev p → StackDisciplineX p` (each widened
  `extraKind` sends a former `.old .other` to a kind, and the other clauses only constrain
  `subRsp`, `addRsp`, `branch`, `jmp` and `jmpInd`, which a widening does not produce from
  another kind), and `stackDisciplineX_of` keeps its statement.

The plan's stage table (forms, files, extrapolated lines, CPU and RSS per stage) is in the full
text; the totals were 216 forms, 23,570-34,570 lines (the sum of the per-stage ranges) and 236-1,211
CPU-s, extrapolated at 1.0-3.5 s per 100 lines (the pilot: 155 lines, 1.6 CPU-s; the existing
library: 1,106 lines, 39 CPU-s, `doc/evidence/pilot-bridge.md:181-184`). EL's basis was measured:
the existing lift is 758 counted lines (`KR/Lift/Kinds.lean` 308, `Step1.lean` 355, `Check.lean` 95)
and elaborates in 7.7 CPU-s with 1.91 GB peak RSS (user 5.86 / 1.24 / 0.59 s, maxrss 1906404 /
1751828 / 1726804 KB, load average 0.3); EL's range added 250-750 lines. E5 had to precede E6 (the
W32 string forms use its library); the encoder stages E9 and E10 came last so that A and B landed on
the untouched `Enc.enc`.

**Final coverage (after E0-E15 and EL, main `047a615`).** Counted from the batch predicates in
`KR/Sim/Forms/{AluCarry,Reg32,Unary2,Shift2,ExtMisc,Bt,Narrow,NarrowRI,Rot816,Addr32,Rep,Sse,Vex,
VexPadd,VexMulx,VexMem}.lean`, in the units of §1 (one planned form = one cell of the §1 tables;
a predicate that takes `ix : Option AddrIndex` is one form, as §1.7 counts it). `S_ext` (under
`Enc.enc`) is `S_xmss3a20 ∨ S_A ∨ S_B`; `S_extX` (under `Enc.encX`) adds `S_sse` and `S_C`.

| plan rows | group | planned | proved | batch predicate (stage) and its forms | planned but not proved, and why |
|---|---|---|---|---|---|
| A-1 | A scalar | 10 | 10 | `S_aluCarry` (E1): `Adc/Sbb` `RR64 RR32 RI64 RI32 RM64` | — |
| A-16 | A scalar | 17 | 17 | `S_reg32` (E1): 17 predicates, one per cell | — |
| A-2, A-3 | A scalar | 8 | 8 | `S_unary2` (E2): `Neg64 Neg32 Dec64 Dec32 Mul64 Mul32 Imul1_64 Imul1_32` | — |
| A-4, A-5 | A scalar | 27 | 27 | `S_shift2` (E3): 27 predicates, `SarI64` … `RcrCL32` | — |
| A-6, A-7, A-9, A-10, A-11 | A scalar | 16 | 16 | `S_extMisc` (E4): 8 `movsx`/`movsxd`, `Bswap64/32`, `Cld`, `Std`, `NopN`, `JmpReg`, `JmpMem`, `CallMem` | — |
| A-8 | A scalar | 8 | 4 | `S_bt` (E11): `BtRR64 BtRR32 BtRI64 BtRI32` | `bts` r64/r32 × reg/imm (4): model defect **I-8** (the model writes 0 or −1); excluded |
| A-12 r,r; A-13 | A scalar | 21 | 21 | `S_narrow` (E8): `NarrowRR o w` (7 operations × W8/W16 = 14), `NarrowUn u w` (4 × 2 = 8, `inc r8` already proved as `Inc8`) | — |
| A-12 r,imm | A scalar | 12 | 12 | `S_narrowRI` (E11): `NarrowRI o w` (7 × 2 = 14 cells; `TestRI8`/`AndRI8` were already proved) | — |
| **A scalar** | | **119** | **115** | | **4** |
| A-14 | A-SSE | 12 | 12 | `S_sse`: `SseMovRR` (E10), `SseMovLoad`, `SseMovStore` (E13b), 4 mnemonics each | — |
| A-15 | A-SSE | 4 | 4 | `S_sse`: `SseArithRR`, `SseArithM` (E14): `paddd`, `pshufd` each | — |
| **A-SSE** | | **16** | **16** | | **0** |
| B-1 | B | 32 | 32 | `S_string` (E6): `Movs`, `Stos` over `rep` × 4 widths × address size {64, 32} | — |
| B-2 | B | 8 | 8 | `S_rot816` (E7): `Rol/Ror/Rcl/RcrI8`, `…I16`, literal count ≤ 8, 8, 9, 9 / 16, 16, 17, 17 | — (the larger counts and `%cl` were never planned: **I-6**) |
| B-3 | B | 22 | 22 | `S_addr32` (E5): 18 address-size-32 predicates (each base+disp/base+index pair is one) and the 3 `…AW` register variants | — |
| **B** | | **62** | **62** | | **0** |
| C-1 | C | 10 | 10 | `S_vex`: `VexMovRR` (E12, xmm and ymm, 4); `S_vexMem`: `VexMovLoad` (xmm and ymm, 4), `VexMovStore` (xmm, 2) (E15) | — (the 2 ymm stores were never planned: **I-7**) |
| C-2 | C | 1 | 1 | `S_vex`: `VZeroUpper` (E12) | — |
| C-3 | C | 4 | 2 | `S_vexPadd` (E13a): `VexPaddRR` (xmm, ymm) | `vpaddd` xmm/ymm with a memory second source (2): budget ("Stage E15 as landed", Not done) |
| C-4 | C | 4 | 2 | `S_mulx` (E13a): `MulxRR` (r64, r32) | `mulx` r64/r32 with a memory source (2): budget (same place) |
| **C** | | **19** | **15** | | **4** |
| **total** | | **216** | **208** | | **8** |

Per stage (the forms column of the stage table above, as landed): E1 27, E2 8, E3 27, E4 16 of
its 24 (`bt` moved to E11, `bts` excluded), E5 22, E6 32, E7 8, E8 21 of its 33 (the 12 r,imm
cells moved to E11), E9 0 (encoder), E10 4 of its 35 (the rest moved to E12-E15), E11 16, E12 5,
E13a 4, E13b 8, E14 4, E15 6, EL 0 (step1 route), E0 0: 208.

**What is not proved, with the reason** (beyond the 8 planned forms in the table):
- **I-6** (model defect): 8- and 16-bit `rol`/`ror`/`rcl`/`rcr` at a masked count above the
  rotation width, and every narrow rotate by `%cl` (8 cells of §1.7). The model shifts instead of
  rotating; `S_rot816` admits only literal counts at most the width (decision D-L (i)).
  (Proved in round 4, EXTEND-4 Stage P4, after the translator fix I-200.)
- **I-7** (model defect): `vmovups`/`vmovdqu [m], ymm` (2 cells). The model stores 16 bytes of the
  register and 16 zero bytes; `Ext.not_extX_ymm_store` checks that no `S_extX` form is such a
  store (decision D-Q (i)). (Proved in round 4, EXTEND-4 Stage P4, after the translator fix I-201;
  `not_extX_ymm_store` is narrowed to the forms still out.)
- **I-8** (model defect): `bts` (the 4 cells above). `btr`/`btc` share the model's code but are not
  Kraken operations, so no Kraken program contains them.
- **I-9** (model fidelity gap, no exclusion): a misaligned `movaps`/`movdqa`/`paddd`/`pshufd`
  memory operand. Kraken's step is `gp_unaligned` (`False`), so `InstrSimFor` asks nothing there;
  the aligned case is proved.
- **Address size 32** outside B-1/B-3: every other memory form (`adc`/`sbb r64,[m]`, the `movsx`
  loads, `jmp`/`call [m]`, the SSE and VEX memory forms) fixes address size 64.
- **Address size 16 (and 8)**: no memory or string form. The encoder has no such encoding
  (`memMod` and `stringOp` return `none`) and 64-bit mode has no 16-bit addressing; the
  register-only predicates leave the address-size tag free, which is harmless because no byte
  depends on it.
- **Rip-relative and base-less operands** of every new memory form (SSE, VEX, `adc`/`sbb`,
  `movsx`, `jmp`/`call [m]`), and base+index for the 7 proved cells of §1.7 (a): the 94 mode
  variants of §1.7 stay residue. All new memory predicates are `⟨some (.reg b), ix, e⟩`.
- **The D-P residue** of §1.7: the 269 further cells at address size 64 (178 of them the
  read-modify-write memory family) were not planned and are not proved (decision D-P: leave out,
  record).
- **Beyond the plan**: no D form (§1.6: the translated model has no semantics for it; round 3
  stage U2 later proved some register forms over `xstepM`) and no E form (not a Kraken operation).

### 5.2 The pilot (measured)

The pilot was one form: `neg r64` (`REX.W F7 /3`). It contains the model-side run lemma
`neg64_run`, the dispatch helper `grp3_neg`, the Kraken effect `neg_instrEffect`, the flags lemma
`neg_status` and `instrSim_neg64 : InstrSimFor Enc.enc Neg64`. It was written in the run
directory as `brief/pilot/Neg64.lean` and was not committed (sha256 `53b3cd90…68280`). It imports
only `KrakenRefinement.Sim.Forms.AluImm.Unary64` and reuses the existing library:
- `fde_rex_modrm_run`, `dispatch_F7_raw`, `operand_rm_reg8_run`, `gpr_sub_spec_8_run`,
  `write_user_rflags_run`, `write_rgfi_size8_run`, `write_iptr_run`;
- `enc_unary64`, `unary64_decode`, `sim_gpr_flags_rip`, `update_cf_updFlags`, `subFlags_eq`.

```
cd wt-brief && /usr/bin/time -f "user %U s, sys %S s, wall %e s, maxrss %M KB" \
  timeout 600 lake env lean ../brief/pilot/Neg64.lean
→ 'KrakenRefinement.Pilot.instrSim_neg64' depends on axioms: [propext, Classical.choice, Quot.sound]
→ user 1.25 s, sys 0.35 s, wall 1.16 s, maxrss 1754324 KB      (repeats: 1.23/0.37, 1.17/0.38; 1.75 GB)
lines (grep -cv '^\s*$\|^\s*--'): model part 80, Kraken/sim part 75, total 155 (170 with blanks)
```

The host load average was 15 on 48 cores during the measurement. About 1.6-1.7 GB of the peak
RSS is the imports (`doc/evidence/c2-control.md:130`). The axioms are the same set as the
headline's (`README.md:65`).

The extrapolation per family kind (register forms 100-155 lines and 1.5-3 CPU-s per form;
SSE/VEX 100-150 per form plus a zmm library of 400-800 lines and an encoder of 200-350) gave the
§5.1 totals, well under DESIGN's per-form thresholds (D-G: ≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines).

### 5.3 Stages as landed (history)

One section per stage, in stage order (they landed in the order E0, EL, E2, E3, E4, E1, E7, E9,
E8, E5, E10, E11, E6, E12, E13a, E13b, E15, E14). Each records what the stage proved, measured,
tested and left open at the time, condensed; "Not done" lists are marked where a later stage did
the work. The present state is §5.1 ("Final coverage").

#### Stage E0 as landed (scaffolding)

`KR/Ext/Mono.lean` (the three mono lemmas), `KR/Ext/Set.lean` (`S_A`, `S_B` as the empty
disjunction `False`, `S_ext`, `xmss3a20_le_ext`, the tactic `ext_embed` and the extension
protocol in its header) and `KR/HeadlineExt.lean` (`instrSim_A`/`instrSim_B`, `headline_ext`,
`headline_ext_sig`, `headline_ext_step1`, the three derivations, the guards
`headline_ext_memcpy_witness`, `headline_ext_step1_hyps`). At E0 `S_ext` was equivalent to
`S_xmss3a20`; every existing module's `.olean.hash` was unchanged except the root import file's.

#### Stage E1 as landed (`S_aluCarry`, `S_reg32`)

`S_aluCarry`: all ten A-1 forms (`adc`/`sbb` r64,r64 · r64,imm · r32,r32 · r32,imm · r64,m64
with base+disp and base+index). `S_reg32`: all 17 A-16 forms (`cmovcc r32` zero-extends also when
the condition fails, in both, `Out/Conditional.lean:312`). The model's `sbb` AF is a Sail `while`
loop the kernel does not reduce; `Model/Forms/AluCarry/Spec.lean` unfolds it with
`Lean.Loop.forIn_eq_of_monadTail`. 26 files, 4,790 lines (4,347 non-blank); every file under
12 CPU-s (`Model/Forms/AluCarry/Spec.lean` 11.8 s, `Sim/Forms/Reg32/Imul.lean` 11.7 s,
`Sim/Forms/Reg32/Test.lean` 6.9 s, the
others under 3 s). Hardware: `test/hw/e1/` (151 vectors, CF in {0, 1}, `cmov` r32 taken and
skipped for nine condition codes, all agree); encoder bytes against GNU as: `test/genc/e1/`
(61 texts, all agree). Witness: `KR/Ext/E1/`, a 31-instruction program with `ProgIn S_ext` and
`Encodable` by `decide +kernel`, and `headline_ext_e1_witness` (two Kraken steps through `adc`
and `sub r32` from an `rTotal` start). Not tested in E1: no lockstep3 directed cells, no
`Gen.lean` rows or LLVM comparison, and only the default hint's bytes, so the `swap` encodings
(`13`, `1B`, `2B`, `23`, `3B` /r in place of `11`, `19`, `29`, `21`, `39`) are covered by the
proofs only.

#### Stage E2 as landed (`S_unary2`)

`neg`, `dec`, `mul` and one-operand `imul` on r64 and r32 (8 forms), `KR/Sim/Forms/Unary2.lean`;
witness `KR/Ext/Unary2Witness.lean` (one Kraken step each of `neg rax` and `mul rcx`). The A-3
imul1 obligation was read (`Out/Multiply.lean:128-186`) and proved: low half to rax, then high
half to rdx, CF = OF = "sign-extended low half ≠ product". For `mul`/`imul1` the simulated
Kraken outcome takes the model's four `undef_flg` draws (PF AF ZF SF). No form excluded.
Measured: 1,819 lines in 12 files, every file 0.4-2.8 CPU-s and at most 1.86 GB (below the §5.1
row's 900-1,300 lines × 9-46 s in CPU, above it in lines: about 445 lines of shared `mul`
lemmas). Hardware: `test/hw/unary2/`, 29 vectors (zero, signed minimum, low-nibble borrows, CF
kept by `dec`, nonzero upper bits, REX.B, overflow), all agree with PF AF ZF SF masked for
`mul`/`imul1`. Encoder unchanged.

#### Stage E3 as landed (`S_shift2`)

The 27 register forms of A-4 and A-5 (`SarI64` … `RcrCL32`), `KR/Sim/Forms/Shift2.lean`; witness
`KR/Ext/Shift2Witness.lean` (`sar rax, 4` and `rcl rax, 1`; the 87 bytes equal GNU `as`).
Deviation from §6: no G-enc row and G-enc not run; the substitute (the 87 bytes, one register
and count per form, default hint) does not cover other registers or the `D1 /k` against
`C1 /k ib 1` choice. The §3.2 count-0 obligation was read and proved (the r32 result is
zero-extended at count 0 on both sides, every flag kept). Flag shapes that differ and were
proved equal: `sar` CF at count ≥ 2, `ror` OF at count 1, `rcl`/`rcr` CF through `R`; Kraken's
`shld`/`shrd` `count > w` branch is unreachable at W64/W32. No form excluded. Measured: 4,329
lines in 19 files, 0.4-4.9 CPU-s, at most 1.88 GB (above the row's 2,700-4,000 lines). Hardware:
`test/hw/shift2/`, 1110 vectors at counts 0, 1, 2, 7, 31, 32, 33, 63, 64, 255, CF 0/1 for
`rcl`/`rcr`, REX.B/REX.R; 172 start with ZF, SF and OF set; all 1110 agree.

#### Stage E4 as landed (`S_extMisc`)

16 forms, `KR/Sim/Forms/ExtMisc.lean`: A-6 `movsx`/`movsxd` (5 register sources, 3 memory
sources `[b + e]`/`[b + x*s + e]` at address size 64), A-7 `bswap` r64/r32, A-9 `cld`/`std`,
A-10 `nop N`, A-11 `jmp r64`, `jmp [m]`, `call [m]`. Witness `KR/Ext/ExtMiscWitness.lean`
(`movsxd rax, ecx` with rcx = 0x8000_0000, `jmp rax`); the classifier is checked against
thirteen neighbours (four `bts`). Indirect targets take canonicity from Kraken's `CanonSucc`
(I-1a). Encoder unchanged, no G-enc rows (`test/genc/Gen.lean:191-247` already draws them).
- *Not done (budget): `bt`* (4 forms); it agreed on all 5 hardware vectors. *Update (E11):*
  proved as `S_bt` after 19 vectors ("Stage E11 as landed").
- *Excluded: `bts`* (4 forms), finding **I-8** (DESIGN §7): `changeSlice_int x off 1 1` cuts
  `x` to one bit, so the register gets 0 or −1; three of four vectors MODEL WRONG, the fourth
  agrees by coincidence (base all ones). `btr`/`btc` (not planned) share the code.
- *Measured.* 2,070 lines in 14 files, 0.4-2.8 CPU-s, at most 1.87 GB.
- *Hardware.* `test/hw/extmisc/`, 54 vectors (`RunCases.lean` gained an optional fifth column
  for memory bytes): `movsx` at the sign boundary with 0x7f/0x80, 0x7fff/0x8000,
  0x7fffffff/0x80000000 in the slot; `nop N` (N = 1, 2, 3, 9, 12, 15); `jmp`/`call [m]` with
  canonical and random targets. 47 agree; 4 KRAKEN WRONG (non-canonical random targets: the
  model and CPU fault, Kraken steps; the I-1 class, handled by `CanonSucc`); 3 MODEL WRONG
  (`bts`, I-8).

#### Stage E5 as landed (`S_addr32`)

18 forms at address size 32 (`67` prefix, a base and an optional index) plus the three `…AW`
register variants (`Movzx8RAW`, `Movzx8HAW`, `Movzx16RAW`, added in review round 1): the 22 B-3
predicates of §1.4. The address-64 predicates `MovLoad32`, `MovStore32`, `MovMI64` … `MovMI8`
and `XorMR64` take no index, so at address size 32 those forms admit more modes than at 64.
Witness `KR/Ext/Addr32Witness.lean`: `lea rax, [ebx + 8]` from rbx = 2^32 − 4 gives rax = 4.
The address (§3.4) was proved on both sides (`effaddr_p4_run`, `krAddrIx32_eq`): the 64-bit sum
truncated to 32 bits and zero-extended. `KR/Model/Lib/Addr32.lean` is the shared library E6
used. The `…AW` variants are all the register-only predicates that fixed `aw = .W64` (23 of 106
predicates under `KR/Sim/Forms/` fix `.regular .W64`: these 3, 19 with a memory operand, and
`CallGot`, rip-relative, kept at 64 by D-H); no host-transfer lemma was needed (the round-1
defence claimed one; that was wrong).
- *Measured.* 3,459 lines in 22 files (round 0); round 1 adds `RegAW.lean` (192 lines,
  1.2 CPU-s, 1.76 GB). 0.4-5.6 CPU-s, at most 1.90 GB (inside the row's 16-77 s, above its
  1,600-2,200 lines).
- *Hardware.* `test/hw/addr32/`, 37 vectors (the 32-bit sum wrapping at 2^32, discarded upper
  base bits, index registers with upper bits or bit 31 set; memory forms at lockstep3's GOT slot
  0x600000, also through a 32-bit wrap from base 0xfffffff0 plus 0x600010). Three run the
  `…AW` bytes, parsed as the `aw = .W64` instruction. All 37 agree (AF masked for `xor`).
- *G-enc.* Row set `addr32`: 2304 rows (18 forms × 16 bases × 4 displacements 0, −8,
  0x12345678, 0xfffffff0 × index or not; each scale in 288 indexed rows) and 576 `…AW` rows;
  2848 of 2880 agree with GNU as and LLVM MC in all six variants; the other 32 (`movzx
  r8d..r15d, ah..bh`) are rejected by the encoder and both assemblers
  (`test/genc/results-addr32.txt`). The seeded sets are unchanged.

#### Stage E6 as landed (`S_string`)

`movs` and `stos`, with and without `rep`, at widths 8-64 and address sizes 64 and 32: the 32
B-1 forms (`KR/Sim/Forms/Rep.lean`; libraries `KR/Model/Forms/Rep/`, `KR/Sim/Forms/Rep/` in place
of the planned `String` files). Witness `KR/Ext/RepWitness.lean`: `rep movsb` with rsi =
0x600000, rdi = 0x600002, rcx = 2 copies two bytes (`11 22`), rcx = 0. One iteration lemma per
operation covers all widths, address sizes and both `rep` values; `rep_loop` gives `count + 1`
model steps (§3.1); both prefix orders `66 F3`/`F3 66` are proved. At address size 32 and count
zero Kraken's `repString` is `undefined fun clear`; the proof takes `clear := false`, which is
what the model does (§3.1 item 5).
- *Measured.* 2,110 lines in 15 files (1,768 without the §2.3 (6) witness), 0.4-7.0 CPU-s,
  at most 2.29 GB (row estimate 3,500-5,000 lines, 35-175 s).
- *Hardware.* `test/hw/rep/`, 181 vectors (counts 0, 1, 2, 17, DF 0/1, overlap, address size 32
  with upper pointer bits and a 2^32 wrap); `test/hw/RunRep.lean` runs the model `count + 1`
  steps and the runner single-steps the CPU until rip leaves the instruction. All 181 agree; no
  defect.
- *G-enc.* Row set `string`, 32 forms: all agree with GNU as; LLVM MC 28 under the default hint
  and 4 under another (`rep movsw`/`rep stosw`: LLVM emits `f3 66`).
- *§2.3 (6), the joint witness* (`KR/Ext/RepJointWitness.lean`): every premise of
  `headline_ext_step1X` on `push rbx; mul rbx; rep movsb; pop rbx; jmp rax` at 0x401000 (rsp =
  0x600018 inside the 32 mapped bytes at 0x600000; `joint_run` runs all five instructions and
  jumps back with rsp restored and `11 22` copied), and `headline_ext_retX_joint` on `mul rbx;
  ret`. Caveat: in the latter, with rax = 0x401000 and rbx = 1 only the rsp conjunct (8 above)
  separates the post from the start state.
- *Not tested.* No lockstep3 cells or mutation self-test for the family; the CPU runs only the
  `66 F3` order (`F3 66` is proved and checked against LLVM MC). The `test/hw` mutation
  self-test: `--mutate flag` 181/181, `store` 117/117 (64 vectors store nothing), `rip` 181/181.

#### Stage E7 as landed (`S_rot816`)

The 8 B-2 forms, option (i) of §3.3: `rol`/`ror`/`rcl`/`rcr` at W8/W16 with a literal count whose
masked value `rotCount c` is at most 8, 8, 9, 9 / 16, 16, 17, 17; no `%cl` form. Witness
`KR/Ext/Rot816Witness.lean` (`rcr bl, 2`, `ror r10w, 3`; the 29 bytes equal GNU `as`); the
classifier rejects 14 neighbours. Encoder unchanged. Deviations from §6 as in E3 (no G-enc row,
G-enc not run; the substitute is the witness's 29 bytes) and E2/E3 (no lockstep3 directed cells, no
mutation self-test for the family); the count restriction is recorded in the docstrings of
`S_rot816` but not in `doc/evidence` (§2.3).
- *The bound is exact.* `KR/Sim/Forms/Rot816/Excluded.lean` (`*_exact_iff`): the model's primitive
  equals Kraken's rotate on every operand iff `rotCount c ≤ b`; the all-ones operand is the
  counterexample at every excluded masked count (kernel evaluation over 0..31); `*_count_test`
  checks the classifier for all 256 count bytes. Not stated in Lean: that the model's whole step
  reaches the primitive with the unreduced count (read in `vendor/x86isa/Out/RotateAndShift.lean`;
  `test/c2-aluImm/RolI8Finding.lean` has it for `rol r8, 9`).
- *rcl/rcr.* I-6 holds as predicted by reading: above 9 (17) the model is wrong on the CPU and
  Kraken equals the CPU. No new defect: every vector at an admitted count agrees, so no further
  exclusion was needed. OF at counts other than 1 is undefined on both sides; at count 1 the
  formulas differ in shape and are proved equal.
- *Measured.* 2,713 lines in 12 files (mostly generated; the row's 900-1,300 exceeded),
  0.4-3.9 CPU-s, at most 1.88 GB.
- *Hardware.* `test/hw/rot816/`, 728 vectors (8 bits: counts 0, 1, 2, 7, 8, 9, 10, 16, 17, 18,
  31, 33, 40, 41, 255; 16 bits: 0, 1, 2, 15, 16, 17, 18, 19, 31, 33, 48, 49, 50, 255; two or
  three operand values, CF 0/1, `sil`/`si`, `r9b`/`r9w`). The 448 at admitted counts all agree;
  of the 280 at excluded counts, 247 are MODEL WRONG (every form at its smallest excluded count)
  and 33 agree by coincidence.

#### Stage E8 as landed (`S_narrow`, partial: register-register and unary forms)

`NarrowRR o w` (`add or and sub xor cmp test` r,r) and `NarrowUn u w` (`inc dec not neg`) at W8
and W16, every register (`ah`..`bh` included) and address-size tag: the 14 r,r cells of A-12 and
all 8 of A-13 (`Inc8` overlaps harmlessly). Witness `KR/Ext/NarrowWitness.lean` (`add ah, bl`,
`neg ax`; the 63 bytes equal GNU `as`). AF of `and or xor test` is Kraken-undefined and takes the
model's draw. No form excluded.
- *Residue, not done: the 12 r,imm cells of A-12.* *Update (E11):* all 14 r,imm cells proved as
  `S_narrowRI`, so A-12 is complete.
- *Measured.* 2,357 lines in 17 files, 0.4-2.3 CPU-s, at most 1.88 GB.
- *Hardware.* `test/hw/narrow/`, 44 vectors over all 22 forms (`ah ch dh bh`, `sil dil bpl`
  with empty REX, r8-r15, carries out of bit 7/15, AF edges); all agree (AF masked). Deviation
  from §6: no G-enc row and G-enc not run (`test/genc/Gen.lean:54` already draws these).
- *Encoder hint.* Only the default hint ran on hardware; the `swap` encodings (`02/03 …
  3A/3B`, `84/85` exchanged) are covered by the proof of `enc_bop_rr` only.

#### Stage E9 as landed (encoder `Enc.encX`, transfer lemmas)

D-N stays (a): `KR/Encoder/Core.lean` and `KR/Encoder.lean` are unchanged; besides appends to the
root import list and `test/headline/Axioms.lean`, only the G-enc driver files and docs changed.
- `KR/Encoder/Vex.lean`: `HintX := Hint × VexHint`, `isVexB`, `encodeAtX`, `encodeX` (equal to
  `encode` when `isVexB i = false`). Covers the A-SSE forms (address size 64 and 32),
  `vmovups`/`vmovdqu` at xmm and ymm (ymm stores included; I-7 is for `S_C`), `vpaddd` at xmm
  and ymm, `vzeroupper` and `mulx`; registers 16-31 and zmm give `none` (EVEX). The scalar hint's
  `swap` exchanges the two sources of a register `vpaddd`, so its proofs cover both orders.
- `KR/Glue/EncTransfer.lean`: **`instrSim_transfer` proved** (the substituted `Host` replaces
  every directive other than the simulated one by its `E'` bytes) and
  `refinementFor_enc_restrict`; up to the end of `instrSim_transfer` the file has 273 lines, 233
  non-blank, under the 1,400-line budget.
- `KR/Ext/EncXScalar.lean`: `instrSim_ext_encX` (E10 later proved the planned
  `instrSim_extX_scalar`), and a `decide` example that `Enc.encX` encodes `vmovdqu (%rdi), %ymm0`
  as `c5 fe 6f 07`.
- G-enc mode x: 3000 cases per seed, seeds 1 and 2, both assemblers, three printers each; every
  non-agreeing row has a cause, 0 unmapped; the `vex3` hint and negative `pshufd` immediates are
  12 fixed rows in `test/genc/x/` (all agree). The scalar mode is unchanged except one legend
  line (`evex`).

#### Stage E10 as landed (`S_extX`, `headline_extX`; partial)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- A-SSE, 4 of the 16 forms (8 encodings): `movups`, `movaps`, `movdqu`, `movdqa` xmm, xmm
  (`SseMovRR`), through the load and the store opcode. The legacy exception check holds under
  `UserMode64` (CR0.TS = CR0.EM = 0, CR4.OSFXSR = 1); bits 128-511 are kept on both sides.
  `KR/Model/Lib/Zmm.lean` evaluates no concrete 512-bit term.
- `KR/Ext/SetX.lean`: `S_C` (`False`), `S_extX`, `ext_le_extX`, and `ext_not_vex`, proved once
  for the whole set by the tactics `unfold_instr_preds`/`cases_finite_local`; it holds while every
  form is `∃ …, i = .regular …` with a closed operation once enumeration parameters are split.
- `KR/HeadlineExtX.lean`: `instrSim_extX_scalar`, `headline_extX`, and the `Enc.enc` statements
  through `refinementFor_enc_restrict`; `KR/Ext/Lift/HeadlineX.lean`: `headline_extX_step1X`.
- Witness (§2.3 (5)): `KR/Ext/SseWitness.lean`, `add rax, rbx; movaps xmm1, xmm2; movdqu xmm3,
  xmm1; ret`, a three-step run through `headline_extX`; no VEX form and no aligned memory form
  yet.
- G-enc: no new rows; E9's mode-x rows already cover the four `x r,r` forms
  (`test/genc/results-x.txt`, `movups/movaps/movdqu/movdqa x r,r`).
- Hardware: `test/hw/sse/`, 48 cases (both opcodes, six register pairs), CPU (AVX-512F, all 512
  bits of zmm0-15) against Kraken executed; all 48 agree, the mutated expectation fails on all
  48. The model is not executed (it agrees by proof); only address size 64 is emitted.

Not done then (*later:* E13b and E14 did the A-SSE forms; E12, E13a and E15 the C forms except
`vpaddd`/`mulx` with a memory source; E15 the I-7 vector; §5.1): no lockstep3 cells for the SSE
forms; the ymm support of the shared vector pipeline (`runner.c`, `RunCases.lean`,
`test/hw/HwVec/Emit.lean`) was not added.

#### Stage E11 as landed (`S_narrowRI` and `S_bt`)

`NarrowRI o w` (`op r, imm` for the seven operations at W8/W16, every register and immediate the
encoder accepts): the 14 r,imm cells of A-12. The encoder emits one of three shapes (accumulator
unless the hint's `noAcc`; `80/81 /d`; at W16 `66 83 /d ib` for a signed byte or a value in
`[0xFF80, 0xFFFF]`); `enc_bop_ri` covers every hint. Witness `KR/Ext/NarrowRIWitness.lean` (57
bytes equal GNU `as`; `add al, 5` from rax = 0x1_0000_00FE gives 0x1_0000_0003).
- *Hardware.* `test/hw/narrowri/`, 43 vectors over all 14 forms and the three shapes (`66 83`
  with -128, -1, 1, 127 and 0xFF80, 0xFFF0); all agree (AF masked for the logic operations). No
  G-enc row; the witness bytes were compared with GNU `as` by hand.
- *`bt`, `S_bt`.* `bt r, r` and `bt r, imm8` at r64/r32 (4 forms), run on the CPU before the
  proof: `test/hw/bt/`, 19 vectors, all agree with PF AF SF OF masked. CF := bit `offset mod
  width`; ZF kept. Witness `KR/Ext/BtWitness.lean` (30 bytes; `bt rax, rcx` from rax = 2, rcx =
  65 sets CF). `bts` stays excluded (I-8).
- *Measured.* 1,896 lines in 17 files (`S_narrowRI` 1,113 in 10, `S_bt` 783 in 7); every file under
  4 CPU-s (`KrakenRefinement/Sim/Forms/NarrowRI/Enc.lean` 2.5 s,
  `KrakenRefinement/Model/Forms/Bt/Exec.lean` 3.4 s).

#### Stage E12 as landed (group C, partial: `S_vex`)

Landed (all under `Enc.encX`, proved, standard axioms):
- The model-side VEX decode as reusable run lemmas (`KR/Model/Lib/Vex.lean`) for `C5` and `C4`
  prefixes, dispatched by `simp +decide` (about 1 s per lemma); no 512-bit literal evaluated.
- C-1, 4 cells: `vmovups`/`vmovdqu` xmm,xmm and ymm,ymm (`VexMovRR`), load and store opcode,
  `C5` and `C4`. C-5 `vzeroupper` (`VZeroUpper`); the model's `logand_int` loop is evaluated on
  naturals once (`logand_int_nat`).
- I-7: `Ext.not_extX_ymm_store` (no ymm store with a memory destination is in `S_extX`) and, on
  the model side, `store_ignores_upper` / `i7_store_step` (ymm values 2^200 + 5 and 5 store the
  same) and `i7_kraken_bytes` (Kraken's bytes differ at byte 25). Not a Lean counterexample to
  `InstrSimFor`: that the handler reaches the step with the full value is by reading.
- Witness (§2.3 (5)): `KR/Ext/VexWitness.lean`, `add rax, rbx; vmovdqu ymm1, ymm2; vzeroupper;
  ret` (`48 01 d8`, `c5 fe 6f ca`, `c5 f8 77`, `c3`): zmm2 = 2^200 + 7 gives zmm1 = 2^200 + 7
  after the move and 7 after `vzeroupper`.
- The encoder is unchanged, so there are no new G-enc rows.
- Hardware: `test/hw/vex/`, 82 distinct encodings of the 100 combinations (33 `c5`, 49 `c4`),
  82 of 82 agree, CPU (AMD EPYC 9254, AVX-512F) against Kraken executed; the legacy-SSE
  self-test differs on all 82. Model not executed.

Not done then (*later:* E13a, E13b, E14 and E15 did all of it except `vpaddd`/`mulx` with a
memory source, the I-7 counterexample as a Lean model run (E15 has it on hardware) and the model
runs through the shared pipeline; §5.1). The C memory forms were deferred behind `vzeroupper` and
the witness because they needed the 16/32-byte memory lemmas and memory ModRM under VEX.

#### Stage E13a as landed (group C, partial: `S_vexPadd`, `S_mulx`)

Landed (standard axioms):
- `KR/Model/Lib/Simd.lean`: `simd_add_spec_packed`, the model's lane sum equals Kraken's
  `packedBinOp 32 (·+·)` for `B = 32*k`, `k < 1024` (the fuel).
- C-3, 2 cells: `vpaddd` xmm and ymm, three registers, both source orders and prefixes
  (`VexPaddRR`). C-4, 2 cells: `mulx` r64 and r32 (`MulxRR`), every register triple including
  `hi = lo` (both write `lo` first), any address size.
- `S_C := False ∨ S_vex ∨ S_vexPadd ∨ S_mulx`; the proofs of `not_extX_ymm_store` and
  `extXVB_sound`, which named disjuncts by position, were rewritten (statements unchanged).
  Program check `KR/Ext/VexCWitness.lean` (`ProgIn`, `Encodable`; no Kraken run stepped).
- The encoder is unchanged, so there are no new G-enc rows.
- Hardware (AMD EPYC 9254): `vpaddd`, 56 distinct encodings, 56 agree (CPU, Kraken executed,
  Python restatement); self-test differs on all 56. `mulx`, 140 cases, 140 agree; the self-test
  (halves exchanged) differs on 94 and agrees on the 46 where exchanging changes nothing. The
  model executed one step (`ModelPadd.lean`, `ModelMulx.lean`, trivial choice source): 56 and
  140 agree. Cells resting on the proof alone: `rsp` as an operand of `mulx` (not seeded) and
  address sizes other than 64 (same bytes). No new model defect.

Not done then (*later:* E15 did the C-1 memory forms; the rest stays open, §5.1):
`vpaddd`/`mulx` with a memory source; a Kraken run through the new forms applied to
`headline_extX`; the model through the shared hardware pipeline under four choice sources.

#### Stage E13b as landed (A-SSE memory moves; partial)

Landed (standard axioms): `SseMovLoad`/`SseMovStore`, `movups`, `movaps`, `movdqu`, `movdqa` with
`[b + ix + e]` at address size 64, both directions; `S_sse := SseMovRR ∨ SseMovLoad ∨
SseMovStore`. Not in the predicates: rip-relative and base-less operands and address size 32.
Kraken checks 16-byte alignment for `movaps`/`movdqa` (an unaligned access is `gp_unaligned`,
`False`); the model does not (**I-9**, `issues/9-model-sse-align/README.md`): a fidelity gap of
the model, no exclusion needed. Witness `KR/Ext/SseMemWitness.lean`: `add rax, rbx; vmovdqu
ymm1, ymm2; movaps xmm3, [rsi]; movdqa [rsi], xmm1; ret`, a four-step run with sixteen data
bytes at the aligned 0x600000, neither memory step `False`. The proof (not statement) of
`not_extX_ymm_store` and the list `Ext.extXB_rejects` were adjusted; `KR/Ext/SetX.lean`'s stale
docstring was rewritten in the final pass.
- Encoder: unchanged (`Enc.sseMove` already emitted the memory forms), so no G-enc rows.
- Hardware: `test/hw/sse/mem/`, 384 cases (4 mnemonics × load/store × xmm3/xmm9 × eight
  addressing forms × offsets 0, 4, 8), CPU (AMD EPYC 9254), Kraken executed and the model
  (`runModel 1`): 256 agree on all three; the 128 misaligned `movaps`/`movdqa` cases are CPU #GP
  (SIGSEGV, si_code 128), Kraken `gp_unaligned`, model completes (I-9). Self-test fails on all
  256.

Not done then (*later:* E14 did `paddd`/`pshufd`): rip-relative, base-less and address-size-32
SSE memory operands (about 1 row; done in round 2).

#### Stage E14 as landed (A-SSE `paddd`, `pshufd`, A-15)

Landed (standard axioms): `SseArithRR` (`paddd`, `pshufd` xmm, xmm, any immediate `Enc.imm8`
admits) and `SseArithM` (memory source `[b + ix + e]`, address size 64). `pshufd_eq`: the model's
`pshufd` equals Kraken's `shuffleDwords` on the low 8 bits of the immediate, for every source and
immediate. Misaligned sources are `gp_unaligned` in Kraken, completed in the model (I-9
addendum). Witness `KR/Ext/SseArithWitness.lean` (`paddd xmm1, xmm2; pshufd xmm3, xmm1, 0x1b`, a
lane carry-out `0xffffffff + 2`, bits above 128 kept). Encoder unchanged.
- Hardware (AMD EPYC 9254): register forms, 104 cases, CPU = Kraken and model = Kraken on all
  104; self-tests fail on 104/104 (CPU) and 102/104 (model; the 2 survivors are `pshufd` 0xe4
  with equal registers, a no-op). Memory forms, 144 cases: 48 aligned agree on all three, 96
  misaligned are CPU #GP / Kraken `gp_unaligned` / model completes (I-9); self-test fails on all
  48 aligned. No new model defect.

Not done: rip-relative, base-less and address-size-32 memory sources (for `pshufd` rip-relative
the model's displacement base counts the immediate byte); a `headline_extX` witness through a
memory-form step (evidence for `SseArithM` is the 48 aligned hardware cases); `paddd`/`pshufd`
at W256 (not A-15).

#### Stage E15 as landed (group C: the C-1 memory forms)

Landed (standard axioms): `VexMovLoad`/`VexMovStore`, `vmovups`/`vmovdqu` with `[b + ix + e]` at
address size 64: xmm and ymm loads, xmm stores (6 cells); `S_C` gains `S_vexMem`. The ymm stores
stay excluded (I-7). A scratch proof (`run-E15/scratch/Grows.lean`, not in the tree) shows
`S_extX` only grows. The proof of `Ext.extXCB_sound` gained `true_or`; the next append to `S_C`
must add it to `extXMB_sound` too. Witness `KR/Ext/VexMemWitness.lean`: `add rax, rbx; vmovdqu
ymm1, [rsi]; vmovups xmm9, [rsi + r8*8 + 8]; vmovups [rsi + 0x10], xmm2; ret` (`48 01 d8`,
`c5 fe 6f 0e`, `c4 21 78 10 4c c6 08`, `c5 f8 11 56 10`, `c3`; r8 = 1, so the address is
0x600010; amended in review rounds 1 and 2), 32 data bytes at 0x600000, through `headline_extX`
(`headline_extX_vmem_witness`). The four-step run (`vmem_four_steps`) ends with rax = 7, zmm1 =
the 32 bytes zero-extended, zmm9 = data bytes 16-31 zero-extended, and data bytes 16-31 replaced
by xmm2's low 16 bytes; none of the memory steps is `False`.
- Encoder: unchanged (`Enc.vexMove` already emitted the memory forms), so no G-enc rows. No new
  model defect: I-7 is reconfirmed on hardware (below), nothing else.
- Hardware: `test/hw/vex/mem/`, 432 cases (2 mnemonics × load/store × xmm/ymm × registers 3 and
  9 × nine addressing forms × offsets 0, 4, 8). The 324 loads and xmm stores agree on CPU,
  Kraken and the model. The 108 ymm stores are class I-7: CPU = Kraken = the 32-byte store, the
  model writes 16 bytes and then 16 zero bytes. Self-test fails on all 432. No new defect.

Not done: rip-relative, base-less and address-size-32 VEX memory operands; `vpaddd`/`mulx` with
a memory source (budget); ymm stores (I-7); the model under the four choice sources. (Round 2
did the rip-relative and base-less operands at address size 64 and `vpaddd`/`mulx` with a memory
source; the address-size-32 VEX memory cells stayed open, EXTEND-2 "Round 2 summary".)

#### Stage EL as landed (the step1 route, `StackDisciplineX`)

`KR/Ext/Lift/{Kinds,Step1,Check,Headline}.lean` (§2.6, D-R (a)): `rspKindX` (through `extraKind`,
the forms `rspKind` calls `other`, with an indirect `jmp` as the new class `jmpInd`),
`StackDisciplineX`, `stackDisciplineX_of`, the lift `eventually_step1C_of_step1X`, the checker
`stackCheckX` with its soundness, `RefinementStep1XFor`, `headline_ext_step1X`,
`headline_ext_retX`, and the old step1 and ret headlines re-derived from them
(`headline_step1_of_ext`, `headline_990_step1_of_ext`, `headline_ret_of_ext`,
`headline_990_ret_of_ext`). `KR/Lift/` is unchanged. Details: `doc/evidence/lift.md` §8. The
joint witness of §2.3 (6) landed with E6 (`KR/Ext/RepJointWitness.lean`, "Stage E6 as landed").
`headline_extX_step1X` (`KR/Ext/Lift/HeadlineX.lean`) landed with E10.

## 6. Testing plan

The plan: one G-enc row per new form (every register, disp class, scale, `0x67`, rep with and
without `repFirst`, VEX2 and VEX3), undefined-aware hardware vectors before each proof stage
(with mandatory cells such as narrow rotates at m ∈ {0, 1, width−1, width, width+1, 31}, rep at
count {0, 1, 2, 17} × DF × aw, and the ymm store with a non-zero upper half, expected MODEL WRONG,
I-7), lockstep3 directed cells, and the axiom audit with footprint `[propext,
Classical.choice, Quot.sound]` or a subset. What each stage actually ran is in §5.3; the
deviations (no lockstep3 cells, G-enc skipped in E3, E7, E8) are recorded there.

- **How rep vectors line up.** The runner single-steps (`PTRACE_SINGLESTEP`, `test/hw/README.md`,
  `runner.c`), and a `rep` string instruction traps after each iteration: one step executes one
  iteration (`doc/evidence/hw-model.md:116-117`; probe `test/hw/repro/singlestep-probe.in` and its
  `.out`, `rep stosb` with rcx = 3 stops with rcx = 2 and rip unchanged). Kraken takes one step for
  the whole instruction, and the model c+1 steps (§3.1). The rep vectors therefore compare **final
  states only**: the runner steps until rip leaves the instruction (bounded by c+1 steps, and the
  step count is recorded; a new runner option, since `runner.c` today takes a fixed step count `n`,
  `doc/evidence/hw-model.md:80`), the model runs until rip leaves the instruction (c+1 steps), and
  both are compared with Kraken's single step. Intermediate states are not compared. Whether the CPU
  leaves the instruction after c steps or c+1 for c > 0 is recorded by the count-1 and count-2
  cells, not assumed.

## 7. Risks, open decisions, scope

### Risks

The risk table of the plan named, besides the two below: a model bug on a path never tested
on hardware (mitigated by vectors before proofs), vacuous forms through Kraken `False`
(mitigated by the witnesses of §2.3 (4)/(5)), the rep-string induction's cost, encoder transfer
cost (D-N fallback (b)), byte-identity breakage by the root imports, the EL lift's cost, and
jump-table programs outside the step1 route (§2.6).

| risk | trigger | mitigation |
|---|---|---|

| a vacuous form through Kraken `False` (`gp_unaligned`, `unimplemented`) | a form proved "too easily" | the non-vacuity witnesses run a non-False form per stage (§2.3 (4)) and, for `headline_extX`, through one VEX and one aligned SSE form (§2.3 (5)); the review checks each `instrSim_*` for `False.elim` of `hstep` |

| the cost of 512-bit `zmmVec` terms (simp or decide blowup) | E10 file over 60 CPU-s | prove at abstract `BitVec 512` with `setWidth` lemmas, with no concrete vectors |

### Open decisions (IDs D-K to D-R are new; recommended defaults in bold)

| ID | question | options | default |
|---|---|---|---|
| D-K | R's CR4 pin for VEX | **(a) keep and document**; (b) a parametric pin in a separate statement stage; (c) pin OSXSAVE = 1 (rejected) | **(a)** |
| D-L | I-6 policy | **(i) static exclusion**; (ii) a guarded `RefinementForG`; (iii) a postprocess patch | **(i)** |
| D-H (re-open) | address size 32 | **include (B-3)**; keep narrowed | **include** |
| D-M | tier-2 widths (A-12/13) in this campaign | **yes, as E8, after B**; defer | **yes** |
| D-N | how SSE/VEX enter the encoder | **(a) a separate `Enc.encX` plus `instrSim_transfer` (Host substitution) and `refinementFor_enc_restrict` (§2.4)**; (b) edit `Enc.encodeAt` in place: the statement texts stay, but `Enc.enc`, a constituent of every existing statement, changes meaning (statement-change profile, old-vs-new relation, recompilation) | **(a)**, switching to (b) only if E9 exceeds its budget |
| D-P | the residue of §1.7: 269 cells at address size 64 (mostly memory operands) and 94 addressing-mode variants of proved or planned memory cells (7 base+index, 42 rip-relative, 45 base-less) | **leave it out of this campaign and record it**; add the memory-operand family as a stage E11 after E10 (one read-modify-write library, then thin forms); add selected cells to existing stages: `movsx r32←[m8]/[m16]` and `movzx r64←r8/r16` to E4, the 7 base+index variants (`mov (%rdi,%rcx,4), %eax`) to E5, rip-relative A-14 loads to E10 | **leave out, record**; if any of it is taken up, the 7 base+index variants first (cheapest, most used) |
| D-R | the step1 route (`RefinementStep1For`) for the 85 forms `rspKind` calls `other` (§2.6) | **(a) a parallel classifier `rspKindX`/`StackDisciplineX` in new files (stage EL), with `stackDisciplineX_of` keeping the old step1 headlines derivable**; its price is a second copy of the lift (EL's `KR/Ext/Lift/` repeats `KR/Lift/{Kinds,Step1,Check}.lean`, 758 counted lines, §5.1, with the new kinds and the `jmpInd` case); a later statement-preserving clean-up can re-prove `eventually_step1C_of_step1` from the X version through `stackDisciplineX_of`, removing the duplicate without changing any statement; (b) an in-place edit of `KR/Lift/Kinds.lean`, which changes `StackDiscipline`, a constituent of `headline_step1`, `headline_ret`, the 990 versions and the compose theorems (statement-change profile, `compose/` rebuild, byte-identity dropped for `Lift/` and `Headline/Step1`); (c) leave out: only tier 1 (`headline_ext_step1`, 131 forms) | **(a)** |
| D-Q | I-7 policy (model's ymm store) | **(i) static exclusion**; (ii) a guarded statement; (iii) a postprocess patch | **(i)** |
| D-O | literal-only counts for narrow rotates | **literal only**; also label-valued counts with a kernel-decided value at the layout | **literal only** |

### Out of scope

- D (§1.6): impossible against this model. `x86_model_error` or the three-byte stub means there
  is no model successor.
- E: not Kraken operations, so there is no Kraken program to refine.
- D-K (b) unless chosen.
- 8/16-bit `%cl` rotates (I-6) unless D-L (iii).
- `bswap r16`, which is `undefined` in Kraken and not encodable.
- `shld`/`shrd` at W16: Kraken makes the flags and the result `undefined` for count > 16
  (`Sem:849, 855, 863, 868`); the model's 16-bit path was not read.
- `vmovups`/`vmovdqu [m256], ymm` (I-7, §3.5) unless D-Q (iii).
- The §1.7 residue (269 cells, plus address size 32 for memory cells outside B-3) unless D-P
  says otherwise.
- Whole-program `Eventually` proofs for programs that use the new forms. Those are leanVM's.
- The step1 route for indirect `jmp`s that do not directly follow a push, pop or small `rsp`
  access (jump tables, §2.6), and for every form if D-R (c) is chosen: such programs get
  `headline_ext`/`headline_extX` only, with `Eventually step1C` supplied by the caller.
- New `compose/` theorems for programs with new forms: `compose/` stays as it is; a program
  that needs one composes with `headline_ext_retX` the way `compose/` uses `headline_ret` today.
