# Extending the refinement to groups A, B and C: design brief

Status: design only (2026-12-08, base `5c984b0`). No Lean statement or proof in the repository
changes in this stage. The one Lean pilot (`neg r64`, §5.2) was run outside the repository and is
not committed.

Paths: `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`, `Syn` = `.../X64/Syntax.lean`
(Kraken fork `6930e39c`); `Out/` = `vendor/x86isa/Out/`; `KR/` = `KrakenRefinement/`. "By reading"
means that we compared the source text by hand and have no proof or test yet. Every such claim
becomes a proof obligation in the stage that owns the form (§5).

## 0. Conclusions

1. **The forms.** There are 204 forms in total. A form is one `InstrSimFor` predicate, as in
   `KR/Sim/Forms/*`. Of these, 121 are in A, 62 in B and 21 in C (§1.5).
   - A splits into 69 tier-1 scalar forms, 36 tier-2 forms (8- and 16-bit widths of operations
     that are already covered) and 16 SSE-integer forms.
   - The vendored model dispatches every one of the 204 forms to a real semantic function. None
     of them reaches `x86_model_error` or the three-byte stub.
   - By reading, every one has the same results and flags as Kraken, or Kraken's undefined set
     contains the model's. The exception is the 8- and 16-bit rotates, where I-6 makes the
     refinement false for some counts (§3.3).
2. **Corrections to the provisional grouping** (`CONTEXT.md`):
   - (a) **C needs no change to R.** The model's VEX path never reads CR4.OSXSAVE, and the model
     has no XCR0 register (§4.1). C is "needs VEX encoder code", not "needs a new pin".
   - (b) `rcl`/`rcr` at 32 and 64 bits move from B to A. The undefined OF uses the existing
     ∀-instantiation pattern, and these widths are outside I-6 (§1.2 A-5).
   - (c) `rcl`/`rcr` at 8 and 16 bits join I-6 in B (`Out/RotatesSpec.lean:36-62, 64-91,
     296-323`).
   - (d) `mulx` is a scalar `Operation` (`Syn:218`), but it is VEX-encoded, so it goes with C for
     the encoder work.
   - (e) The SSE-integer forms are A in semantics. They need the same new encoder branch as C,
     because the encoder rejects every `.avx` instruction (`KR/Encoder/Core.lean:561`).
   - (f) `vpaddd` at xmm and ymm is C; at zmm it is D, because EVEX dispatch has no instructions.
     `vmovups` and `vmovdqu` at zmm are D for the same reason.
   - (g) `nop n`, `dec`, `jmp r/m64` and `call [mem]` are A.
3. **Statement.**
   - Add `S_A`, `S_B` and `S_ext := S_xmss3a20 ∨ S_A ∨ S_B` under the unchanged `Enc.enc`.
   - Add `S_C` and `S_extX := S_ext ∨ S_sse ∨ S_C` under a separate encoder `Enc.encX`, which
     adds VEX and SSE. The encoder decision is D-N (§2.4).
   - Add `refinementFor_mono` and `refinementSigFor_mono`.
   - Add `headline_ext : RefinementFor Enc.enc S_ext` and, in the last stage,
     `headline_extX : RefinementFor Enc.encX S_extX`. Also add derivations of the two existing
     headlines from them.
   - Add no new hypothesis. The I-6 restriction is part of `S_B`, not a hypothesis (§2, §3.3).
   - Existing files stay byte-identical. The only exception is the root import list
     `KrakenRefinement.lean` (§2.4).
4. **I-6 default:** option (i), static exclusion. It admits 8- and 16-bit rotates only with a
   literal immediate whose masked count is at most the rotation width, and admits no `%cl` form.
   Option (ii) changes the shape of `RefinementFor`. Option (iii) adds a trusted edit and
   re-opens proved 32- and 64-bit rotate proofs (§3.3).
5. **D-H:** re-open it and include address size 32 (B-3). The encoder already has the 0x67 path
   (`KR/Encoder/Core.lean:185-215`), and Kraken's count-0 `undefined` is harmless under ∀ (§3.1,
   §3.4).
6. **Cost.** The measured pilot `neg r64` (model run plus `InstrSimFor`) took 1.6 CPU-s, 1.75 GB
   peak RSS and 155 counted lines (§5.2). By extrapolation, all of A+B+C would take about
   21,000-31,000 lines and 10-20 CPU-min of elaboration, in eleven stages E0-E10 (§5).
7. **C as a statement-change stage.** No, because there is no statement change. An optional,
   separate stage D-K could make R's CR4 pin faithful for VEX, which on hardware needs
   OSXSAVE = 1. The recommended default is not to do it now. The gap is documented in §4.3.

## 1. Form-level inventory

The columns are:
- **K**: Kraken semantics (`Sem:line`).
- **M**: model function and dispatch (`Out/<file>:line`). Dispatch lines are the call sites in
  `one_byte_opcode_execute` (`Out/Step.lean:60`) or `two_byte_opcode_execute`
  (`Out/TwoByteOpcodesDispatch.lean:59`), or in the VEX tables
  (`Out/VexOpcodesDispatch.lean`, `vex_0f_execute:51`, `vex_0f38_execute:11358`). They were
  extracted by `brief/tools/dispatch.py` and kept in `brief/tools/*.txt` (run directory).
- **Flags**: CF PF AF ZF SF OF. "def" means defined, "undef" means Kraken quantifies with
  `undefined` (`OmniSemantics.lean:19`: ∀ v) and the model draws from its choice source.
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
| A-3 | `mul`, `imul1` (one operand): r64, r32 (4) | `Sem:753-762`, `772-786` | F7 /4 → `x86_mul` `Out/Multiply.lean:42` (`Step:12120`); F7 /5 → `x86_imul_op_en_m` `Out/Multiply.lean:128` (`Step:12142`) | SDM: SF ZF AF PF undefined. K: the same four undefined, CF = OF = (high half ≠ 0) for mul. M (`Multiply.lean:42-126`): CF = OF = (high ≠ 0), the four from `undef_flg`. imul1: CF = OF = (result ≠ sign-extension), K `Sem:772-786`, M not yet read line by line (**stage obligation**) | `unaryOp` | rdx:rax are both written, so the post needs `sim_gpr2_flags_rip` (new; two GPR writes, as `cqo`-style forms would need) |
| A-4 | `sar` imm/cl r64,r32 (4); `ror` imm/cl r64,r32 (4); `rol` cl r64,r32 (2); `shl`/`shr` cl r32 (2); `shld` imm/cl r64,r32 (4); `shrd` imm r64, imm/cl r32 (3) (19) | `Sem:815-885`, `843-869` | C0/C1/D0-D3 → `Step:5385/5547/6107/6269/6431/6593` → `x86_sal_sar_shl_shr_rcl_rcr_rol_ror` `Out/RotateAndShift.lean:45-166` (count mask 63 with REX.W, else 31, the same as K `Sem:559-560`); 0F A4/A5/AC/AD → `x86_shld_shrd` `Out/RotateAndShift.lean:167` (`TwoByte:8473/8496`) | sar: K CF = sign bit when count ≥ w, OF = 0 when count = 1, else undefined, AF undefined; M `sar_spec_8` `Out/ShiftsSpec.lean:566-616` the same (`sar_spec_64` `:722`); count 0 keeps the flags in both. ror/rol: CF from the result, OF only when count = 1, else undefined, in both. shld/shrd: K `Sem:843-869`, M `shld_spec_32/64` `Out/ShiftsSpec.lean:862/926` | `shiftOp` (`Core.lean:360-369`) | the same recipe as `Shift64`/`Shift32`/`Shrd64` (`KR/Sim/Forms/AluImm/`) |
| A-5 | `rcl`, `rcr` imm/cl r64, r32 (8) | `Sem:886-901` | as A-4; `rcl_spec_32/64` `Out/RotatesSpec.lean:92/120` | K: rotation over w+1 bits (`(ofBool cf ++ a).rotateLeft count`), count 0 keeps everything, OF defined only for count 1, else undefined. M `rcl_spec_64` `RotatesSpec.lean:120-148`: `rotate_left_bits new_dst 65 src` with CF at bit 64, count 0 keeps the flags, count 1 sets OF, otherwise OF is in `undefined_flags`. Here src ≤ 63 < 65 and src ≤ 31 < 33, so `rotate_left_bits` does not hit I-6 | `shiftOp` | moved here from B: no new mechanism |
| A-6 | `movsx` r64←r8, r64←r16, r32←r8, r32←r16; `movsxd` r64←r32; r64←[m8], [m16], [m32] (8) | `Sem:634` | 0F BE/BF → `x86_movsx` `Out/Move.lean:305` (`TwoByte:9617/9640`); 63 → `x86_movsxd` `Out/Move.lean:270` (`Step:2561`) | no flags | `movxOp` (`Core.lean:397-406`, 63 for movsxd) | the same as `Movzx*` (`KR/Sim/Forms/NarrowMem/Movzx.lean`) |
| A-7 | `bswap` r64, r32 (2) | `Sem:902-912` | 0F C8+r → `x86_bswap` `Out/Bit.lean:770` (`TwoByte:10371..`) | no flags | `Core.lean:526-528` (none for W8/W16) | W16 is excluded: K `undefined`, the encoder gives none |
| A-8 | `bt`, `bts`: base r64/r32, offset reg/imm (8) | `Sem:913-926` (the base is a register only, `Syn:239-240`; offset mod w, `Sem:562-566`) | 0F A3 → `x86_bt_0f_a3` `Out/Bit.lean:42-115` (`TwoByte:8450`); 0F AB → `Bit.lean:117` (`TwoByte:8582`); 0F BA /4,/5 → `Bit.lean:371` (`TwoByte:9398`) | CF = the selected bit in both; ZF kept in K and M (`Bit.lean:42-115`); PF AF SF OF undefined in K and M | `btOp` (`Core.lean:430-436`, none for W8) | W8 is `.unimplemented` in K (`Sem:914`), so it holds with nothing to prove; it is not counted |
| A-9 | `cld`, `std` (2) | `Sem:942-943` | FC/FD → `x86_cmc_clc_stc_cld_std` `Out/Flags.lean:38` (`Step:12304/12327`) | DF only; `FlagsAgree` has `f[10] = d.df` (`KR/Statement/Defs.lean:260`) | `Core.lean:531-532` | the post is `sim_flags_rip`-style |
| A-10 | `nop n` (1) | `Sem:944` | 0F 1F / 90 / 66-prefixed NOPs: the same model path as `S_nopAlign` | none | `encodeAt` `Core.lean:558` (`nops h.nops n`) | reuse `instrSim_nopAlign`'s k-model-NOP proof (`KR/Sim/Forms/NopAlign/`) |
| A-11 | `jmp r64`, `jmp [mem]`, `call [mem]` (general base+disp; GOT and `call r` are already covered) (3) | `Sem:931-937`, `RelRegOrMem.interp` `Sem:568-574` | FF /4 → `x86_near_jmp_op_en_m` `Out/JumpAndLoop.lean:71` (`Step:12491`); FF /2 → `x86_call_ff_2_op_en_m` `Out/Subroutine.lean:86` (`Step:12454`) | none | `branchOp` (`Core.lean:457-461`) | the same as `CallReg`/`CallGot` (`KR/Sim/Forms/Control/`); the `CanonSucc` target is as in `CallReg` |

Subtotal: 10 + 4 + 4 + 19 + 8 + 8 + 2 + 8 + 2 + 1 + 3 = **69**.

### 1.2 Group A, tier 2: other widths of operations already covered (36 forms)

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| A-12 | `add sub and or xor cmp test` × {r,r; r,imm} × {W8, W16} (28) | `Sem:670-811` | the byte opcodes 00-3D/84/85 and 80/81/83/F6 /0 at size 1; 0x66 for size 2 (`select_operand_size`) | as for 64 and 32 bits; the 8-bit flag lemmas exist (`cmp_status8`, `KR/Sim/Forms/NarrowMem/AluMI8.lean:83`) | `aluOp` with `opsz` (0x66), byte opcodes | 8/16-bit register writes merge (`set8`/`set16`); a library for this exists (`NarrowMem`) |
| A-13 | `inc not neg dec` × {W8, W16} (8) | `Sem:701-724, 811` | FE/FF, F6/F7 groups (`KR/Model/Forms/AluImm/Unary.lean:23-159`) | as tier 1 | `unaryOp` | the same |

Tier 2 is lower priority. Compilers emit these widths mainly for byte and word data. The
leanXMSS census uses none of them (`doc/evidence/census.md`).

### 1.3 Group A, SSE integer (16 forms): A in semantics, staged with C's encoder

| id | forms (n) | K | M | Flags / state | Enc | reason |
|---|---|---|---|---|---|---|
| A-14 | `movups`, `movdqu`, `movaps`, `movdqa` × {xmm,xmm; xmm,[m]; [m],xmm} (12) | `Sem:951-953, 966-967` | 0F 10/11 → `movups/movupd/movdqu` op-en-rm/mr `TwoByte:859/925`; 0F 28/29 → `movaps` `TwoByte:2282/2352`; 66 0F 6F/7F → `movdqa` `TwoByte:6220/7588`; F3 0F 6F/7F → `movdqu` `TwoByte:6251/7619` | no flags. K writes with `setAvxLegacy` (keeps bits ≥ 128, `Sem:181-184`); M writes with `wx128`, regtype 1, which keeps the upper bits (`Out/RegisterReadersAndWriters.lean:321`). Alignment: K `checkAlign` gives `gp_unaligned`, which is False (stricter); M checks only when AC is set (`inst_ac? := true`, `Out/MoveSse.lean:288,340`), and R pins AC = 0 | **none today** (`Core.lean:561`) | the encoder branch for 0F / 66 0F / F3 0F with ModRM is shared with C |
| A-15 | `paddd`, `pshufd` × {xmm,xmm; xmm,[m]} (4) | `Sem:970, 978` | 66 0F FE → `Out/Padd.lean:286` (`TwoByte:13578`); 66 0F 70 → `x86_pshufd` `Out/Pshuf.lean:83` (`TwoByte:6314`) | as above; pshufd's imm8 selects dwords in both | none today | the same |

Every legacy SSE handler calls `chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE"]` before it runs
(`Out/DispatchMacros.lean:36`). That function faults on CR0.TS (`:nm`), on CR0.EM or on
CR4.OSFXSR = 0. R pins CR0 = 0x80050033, which has TS = EM = 0, and CR4 = 0x620, which has
OSFXSR = 1 (`KR/Statement/Defs.lean:222`). So no fault is reachable. `feature_flag_fn` is the
constant 1 (`Out/Prelude.lean:37-46`). Only `AvxWidth.xmm` is encodable for the legacy forms, so
the predicates fix `w = .xmm`.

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
proved by the same lemma, which keeps the old predicates byte-identical.

### 1.5 Group C (21 forms)

| id | forms (n) | K | M | State | Enc | reason |
|---|---|---|---|---|---|---|
| C-1 | `vmovups`, `vmovdqu` × {xmm, ymm} × {r,r; r,[m]; [m],r} (12) | `Sem:952, 989` (`setAvx`, which zero-extends to 512, `Sem:171-174`) | VEX 0F 10/11 → `vmovups` `Vex:114/220`; VEX F3 0F 6F/7F → `vmovdqu` `Vex:5488/7015`; `vmovdqu_vex_a` `Out/MoveVex.lean:40-75` writes regtype 2 (VEX.128) or 3 (VEX.256), via `wz128`/`wz256`, which zero the bits above (`RegisterReadersAndWriters.lean:242ff`) | equal by reading | **new VEX branch** | no alignment check in either |
| C-2 | `vzeroupper` (1) | `Sem:993` (`zeroUpper`, registers 0-15, keeps bits < 128, `Sem:177-179`) | VEX 0F 77 → `x86_vzeroupper` `Out/NonArith.lean:39-~100` (zmm0-7 and, in 64-bit mode, zmm8-15 masked to 128 bits) (`Vex:6555`) | equal by reading | new VEX branch | |
| C-3 | `vpaddd` × {xmm, ymm} × {r,r,r; r,r,[m]} (4) | `Sem:1014-1017` | VEX 66 0F FE → `vpaddd` `Vex:11307` | equal by reading; src1 must be a register (VEX.vvvv) | new VEX branch | `src1 = .mem` is not encodable, so the encoder gives none |
| C-4 | `mulx` r64, r32 × {r; [m]} (4) | `Sem:763-769` (lo then hi; if the two destinations are equal, hi wins) | VEX F2 0F38 F6 → `x86_mulx` `Out/Multiply.lean:307-349` (`Vex 0F38:19538`, W0 and W1, type TYPE-13) | no flags in either; register-equality order equal by reading | `Core.lean:514` returns none today | VEX encoding only |

All of A, B and C: 121 + 62 + 21 = **204 forms**.

### 1.6 Out of scope: D and E (with the code that decides it)

| group | item | why |
|---|---|---|
| D | `pshufb palignr pblendw sha256rnds2 sha256msg1 sha256msg2 adcx adox` | 0F 38 / 0F 3A → `unimplemented_three_byte_opcode` (`TwoByte:3152/3166`), which is `x86_model_error` |
| D | `subps addps` | 0F 58/5C → `unimplemented_x86_addps…` (`TwoByte:4173/4663`); VEX 58/5C → model_error |
| D | `vmovIn vmovOut vmovq` (vmovd/vmovq) | VEX 0F 6E/7E/D6 → model_error (`brief/tools/vex0f.txt`) |
| D | `vpsrld` | VEX 0F 72 → model_error |
| D | `vmovdqu32 vmovdqa32 vprord vpternlogd`, and every zmm form | the EVEX dispatch has no instruction |
| D | legacy SSE at ymm or zmm | not encodable |
| E | `div idiv bsf bsr tzcnt lzcnt popcnt xchg cmpxchg movbe cmps scas lods andn blsi rorx sarx shlx shrx` | in the model, not in Kraken's `Operation` (`Syn:193-253`), so no Kraken program contains them |

A D form makes the refinement unprovable. The model stops with `x86_model_error`, so no `σ'`
exists, while Kraken has a defined step. Kraken's own `unimplemented` cases are different: 8-bit
`bt`/`bts` (`Sem:914, 920`) and the legacy `nonmem` AVX paths are `False` under `Effects.All`, and
need no proof.

## 2. Statement design

### 2.1 New predicates (exact Lean)

These definitions go in new files only (§5.1). Each `S_<batch>` is a disjunction of the batch's
form predicates, as `S_xmss` is (`KR/Sim/Xmss.lean:24`). Each has a Boolean classifier and a
soundness lemma (`<batch>B`, `<batch>B_sound`), as `KR/Sim/Forms/*/Classify.lean` has.

```lean
-- KR/Ext/Set.lean
/-- Group A: forms provable by the existing recipe (DESIGN-ext §1.1–1.3). -/
def S_A (i : Instr) : Prop :=
  S_aluCarry i ∨ S_unary2 i ∨ S_shift2 i ∨ S_extMisc i ∨ S_narrow i
/-- Group B: string operations, narrow rotates at safe literal counts, address size 32. -/
def S_B (i : Instr) : Prop := S_string i ∨ S_rot816 i ∨ S_addr32 i
/-- Every proved scalar form, under the unchanged encoder `Enc.enc`. -/
def S_ext (i : Instr) : Prop := S_xmss3a20 i ∨ S_A i ∨ S_B i

theorem instrSim_ext : InstrSimFor Enc.enc S_ext :=
  instrSim_or instrSim_xmss3a20 (instrSim_or instrSim_A instrSim_B)

-- KR/Ext/SetX.lean (stage E10; encoder `Enc.encX`, §2.4)
/-- Group C: VEX-encoded forms (no change to `R`). -/
def S_C (i : Instr) : Prop := S_vex i
/-- Every proved form, including legacy SSE (A-14/15) and VEX (C). -/
def S_extX (i : Instr) : Prop := S_ext i ∨ S_sse i ∨ S_C i
```

`∨` associates to the right, so `S_ext i` unfolds to `S_xmss3a20 i ∨ (S_A i ∨ S_B i)`, and the
`instrSim_or` nesting above follows that. `instrSim_or : InstrSimFor E S → InstrSimFor E T →
InstrSimFor E (fun i => S i ∨ T i)` (`KR/Glue/Reduction.lean:152`).

A batch may land before all of its forms are proved. Until then its predicate is the disjunction
of the forms proved so far. `S_A`, `S_B` and `S_C` are defined only from the batch predicates that
have landed, and the absent ones are left out of the disjunction. They are not written as
`False`, so no placeholder enters a statement.

### 2.2 Monotonicity and the derived headlines

```lean
-- KR/Ext/Mono.lean
/-- `RefinementFor` is antitone in the instruction set. -/
theorem refinementFor_mono {E : Encoder} {S T : Instr → Prop} (hST : ∀ i, S i → T i)
    (h : RefinementFor E T) : RefinementFor E S :=
  fun hints s σ post hp he hR hev => h hints s σ post (progIn_mono hST hp) he hR hev

theorem refinementSigFor_mono {W : Nat} {E : Encoder} {S T : Instr → Prop}
    (hST : ∀ i, S i → T i) (h : RefinementSigFor W E T) : RefinementSigFor W E S
```

The first proof only reorders binders. `RefinementFor`'s only use of S is `ProgIn S Host.prog`
(`KR/Statement/Main.lean:33-37`), and `progIn_mono` already exists
(`KR/Programs3a20/Set.lean:29-30`). The instance binders `[Host] [SailChoice]` are implicit
instance arguments, so the term proof is written with `intro` first. `RefinementSigFor`
(`KR/Statement/RedZone.lean:124-129`) also uses S only through `ProgIn`.

```lean
-- KR/HeadlineExt.lean
theorem headline_ext : RefinementFor Enc.enc S_ext := refinement_of_stepSim (stepSim_of_instrSim instrSim_ext)
theorem headline_ext_sig (W : Nat) : RefinementSigFor W Enc.enc S_ext := refinementSig_of_stepSim …
/-- The campaign headline follows from the extended one. -/
theorem headline_of_ext : RefinementFor Enc.enc S_xmss :=
  refinementFor_mono (fun _ h => Or.inl (Or.inl h)) headline_ext
theorem headline_990_of_ext : RefinementFor Enc.enc S_xmss3a20 :=
  refinementFor_mono (fun _ h => Or.inl h) headline_ext
```

These are the proved relations between the old statements and the new one. The old `headline`
(`KR/Headline.lean:74`) and `headline_990` (`KR/Headline990.lean`) are **not** re-proved through
`headline_ext`. They stay as they are, and `headline_of_ext` and `headline_990_of_ext` sit beside
them. A reviewer can therefore check that the extension strengthens the old result without any
old proof changing. The same applies to the per-program corollaries (`headline_six`,
`headline_<p>Host`, `headline_step1`, `headline_ret`, `headline_990_*`). Their `ProgIn S_xmss`
discharges do not change. A program that uses new forms gets its own `ProgIn S_ext` theorem, by
`decide +kernel` on the classifier as now.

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
- (4) One `Eventually step1C` witness that runs at least one new form. The plan uses `neg` and
  `rep movsb` with count 2, as the existing one-step memcpy witness does
  (`doc/evidence/headline.md`).

Then `headline_ext` applied to that program and state has satisfiable hypotheses and a
non-trivial conclusion. Point (4) must cover at least one form whose Kraken step is not `False`,
so that vacuity through a Kraken `False` (§1, Effects.All) is excluded.

### 2.4 Byte-identity of existing files

The rule is that every new definition and theorem goes in new files, under `KR/Ext/`,
`KR/Sim/Forms/<NewBatch>/`, `KR/Model/Forms/<NewBatch>/`, `KR/Encoder/Vex.lean` and
`KR/HeadlineExt.lean`. The only exception is the root `KrakenRefinement.lean`, which gains
import lines. A second exception, an edit to `KR/Encoder/Core.lean`, arises only under D-N's
alternative (b) below.

The encoder is the one place where an existing file might have to change. `Enc.enc` is used by
every existing `InstrSimFor` proof, through `enc_*` lemmas that unfold `Enc.encodeAt` on scalar
instructions. The VEX and SSE encoder must therefore leave `encodeAt` on `.regular` unchanged.
The plan:
- Keep `Enc.enc` as it is, byte-identical.
- Define `Enc.encX` in `KR/Encoder/Vex.lean`. It equals `Enc.encodeAt` on `.regular` instructions
  other than `mulx`, and adds `.avx` and `mulx`.
- Prove `encX_regular : ∀ i, ¬ IsVexOp i → Enc.encX.encode … i = Enc.enc.encode … i`.
- Lift every existing `InstrSimFor Enc.enc S` to `InstrSimFor Enc.encX S` by a transfer lemma
  `instrSim_transfer`. The transfer needs `Encodable` and `CodeAt` for the two encoders to agree
  on the program, which holds when no instruction is VEX.

**Alternative.** Edit `Enc.encodeAt`'s `.avx` and `mulx` cases in place. That edit is
semantically conservative, but every existing proof file that unfolds `encodeAt` would recompile.
The statements would not change, and the proofs probably would not either, because the scalar
cases are untouched. They would still have to be re-checked, and the `.olean` files would no
longer be byte-identical.

**Recommended default:** the separate encoder `Enc.encX` for C and SSE, so that the A and B
stages can land on `Enc.enc` untouched.

Under (a), stages E0-E8 state `headline_ext : RefinementFor Enc.enc S_ext`, with `S_ext`
containing no SSE or VEX form. E10 adds `headline_extX : RefinementFor Enc.encX S_extX`, where
`S_extX := S_ext ∨ S_sse ∨ S_vex`. Deriving the scalar headlines from `headline_extX` needs one
more step: it needs `RefinementFor Enc.enc S_xmss` from `RefinementFor Enc.encX S_extX`. That is an encoder transfer,
`refinementFor_enc_transfer`, which holds for programs without VEX instructions because the two
encoders produce the same bytes there. This lemma is new and load-bearing. Open decision **D-N**
(§7) asks whether the in-place edit is acceptable instead, which would make this step
unnecessary.

**Check, per stage:**

```
git diff --stat <stage-base> -- KrakenRefinement ':!KrakenRefinement.lean' \
  ':!KrakenRefinement/Ext' ':!KrakenRefinement/Sim/Forms/<New>' ':!KrakenRefinement/Model/Forms/<New>' \
  ':!KrakenRefinement/Encoder/Vex.lean' ':!KrakenRefinement/HeadlineExt.lean'
```

The output must be empty. Then compare the `.olean.hash` files of `Headline`, `Headline990` and
`Programs3a20.Set` before and after:
`cat .lake/build/lib/lean/KrakenRefinement/Headline.olean.hash`.

## 3. Group B designs

### 3.1 `rep movs` / `rep stos`: one Kraken step, count+1 model steps

**Facts.**
- Kraken `movs rep` (`Sem:646-653`) runs `repString step [.rsi,.rdi] s next` when `rep` is set.
  `repString` (`Sem:619-628`) reads `count` from rcx at the address size. For count 0 at W32 it is
  `undefined (clear : Bool)`: either all three registers are written back as 32-bit registers,
  or none is. Otherwise it runs `repeatString step count`, which does `count` iterations, each
  followed by `rcx := rcx − 1` at the address size (`Sem:611-614`).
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

**Proof design** (new library `KR/Model/Lib/String.lean` and `KR/Sim/Lib/String.lean`):
1. **One model iteration lemma.** `movs_iter_run` takes a state with rip at the instruction, F3
   present, counter k+1 at address size a, and the bytes at the src and dst canonical and present.
   It proves that one `x86_fetch_decode_execute` gives the state with `mem[dst] := mem[src]`, the
   pointers stepped, counter k, rip unchanged and rflags unchanged. Final-step lemma: counter 0
   gives rip := next.
2. **Induction on c** for `runN (c+1)`. The invariant is:
   - the bytes copied so far;
   - rsi, rdi and rcx stepped by j;
   - `CodeAt` (unchanged, because writes stay in dmem, which is disjoint from the code:
     `CodeDisjoint`, `KR/Statement/Defs.lean:146`; field `R.disj`, `:286`);
   - `UserMode64` preserved;
   - choiceState unchanged.

   The model re-fetches and re-decodes on every iteration. `CodeAt` makes each fetch give the
   same bytes.
3. **Kraken side.** A lemma `repeatString_All` reduces `(repeatString step c s next).All P` to
   an iterated form with one `require_read_access`/`require_write_access` per iteration. The
   `Effects.All` of these (`OmniSemantics.lean:20-21`, `All_require_*` `:24-34`) is the
   continuation, so each access is in dmem. `MemAgree` then gives canonical, present model bytes
   (`KR/Statement/Defs.lean:268-270`). This rules out the model's `model_error` on non-canonical
   pointers.
4. **DF.** `FlagsAgree` gives `f[10] = s.data.df`. Both sides choose ±w from it.
5. **Count 0.**
   - At aw W64: Kraken is `repeatString 0`, which is `next s`. The model takes 1 step and only
     writes rip. They agree.
   - At aw W32: Kraken is `undefined fun clear`, and the proof instantiates `clear := false` to
     match the model, which writes nothing. `Effects.All` is ∀, so this choice is allowed.
6. **Overlap** (dst within src+len): both sides copy element by element in the same order, so they
   agree with no special case.
7. **Frame / SameDom.** Only dmem keys and tracked GPRs change. rflags is not written.

The form predicates fix `rep` and the width, and leave `aw ∈ {W64, W32}` explicit. B-1 at aw W32
depends on D-H (§3.4).

**Cost risk.** This is the only family whose model run is a loop. The library is estimated at
600-1,000 lines (an extrapolation, not measured). The per-form files should then be thin,
because the 8 widths × 2 ops × 2 aw share one parametric lemma.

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

**Options.**

| option | statement effect | trust effect | cost |
|---|---|---|---|
| (i) static exclusion | `RolI8Safe i := ∃ aw d c, i = .regular aw .W8 (.rol (.reg (.low d .W8)) (.imm8 (.int64 c))) ∧ ((c.toBitVec.take 8).toNat &&& 0x1f) ≤ 8`; the same for ror (≤ 8), rcl and rcr (≤ 9), and at W16 (≤ 16, ≤ 17). No `%cl` predicate. `RefinementFor` is unchanged. A program with a bad count or a `%cl` narrow rotate is simply not in `S_ext` | none | 8 forms, the same recipe as `ShlI8` (`KR/Sim/Forms/AluImm/Shift8.lean`) plus a count bound |
| (ii) state-dependent side condition | `%cl` counts are run-time values, so admitting them needs a guard on Kraken states: `RefinementForG E S G` with `G : Instr → MachineState → Prop`, the conclusion under `Eventually (fun s Q => G (instrAt s) s ∧ step1C s Q)`, a new `StepSimForG` and glue. `RefinementFor` keeps its shape only as the special case `G = ⊤`. leanVM would have to prove `G` at every narrow rotate | none | new statement-level definitions (a statement-change lifecycle), the glue duplicated (`KR/Glue/Reduction.lean`), and a leanVM obligation |
| (iii) translation patch | `scripts/postprocess_model.py` rewrites `rotate_*_bits` to use `places % width`. Then all 16 narrow forms incl. `%cl` are provable | **new trusted edit** to the model (DESIGN §4.4 lists the existing ones); it diverges from upstream Sail | re-vendoring, and the proved `RolI64`/`RolI32`/`Shrd64` model runs (`KR/Model/Forms/AluImm/`) unfold `rotate_left_bits`, so they need a `places % width = places` step and re-checking. That breaks byte-identity of existing files |

**Recommended default: (i).** It has no statement change, no new trust and no change to proved
files.

Hardware evidence for the bound: the HW run's MODEL WRONG vectors all have masked count > width
(`README.md`, "all 436 … masked count > width"). The new hw vectors (§6) must include m = width
and m = width + 1 for each of the 8 forms, so that the boundary is tested on the CPU, including
rcl/rcr, which were never hardware-tested.

Literal-only is a real restriction. A count given as a label expression (`ConstExpr.label …`)
is excluded even when its value is small. Compilers emit literal rotate counts, so we accept it.

Report I-6 upstream (it is not filed, per `README.md`). If the model is fixed upstream, (iii)
becomes a re-vendor and not a trusted edit.

### 3.4 Address size 32 (D-H, encoder 0x67)

**Facts.**
- `memMod` emits 0x67 for `aw = .W32` and refuses rip-relative at W32
  (`KR/Encoder/Core.lean:185-199`).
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
- The model has no XCR0 register. The `Register` inductive (`Out/Defs.lean:270-310`) has none,
  and only the type `xcr0bits` exists (`Defs.lean:160`).

**Conclusion.** Under the current R (`userInitVal`: CR4 = 0x620, OSXSAVE = 0,
`KR/Statement/Defs.lean:222`), every C form executes in the model. Provability needs no R change.

### 4.2 Upper vector state

- `RegsAgree` already relates all 32 zmm registers in full (`σ.regs.get? .zmms = some (zmmVec
  d.zmms)`, `KR/Statement/Defs.lean:253-255`).
- VEX.128 and VEX.256 writes zero bits ≥ 128 or ≥ 256 in both semantics. Kraken uses `setAvx`,
  which goes through `RegZmms.set`, which zero-extends (`Sem:171-174`). The model uses regtype
  2 or 3, which goes through `wz128`/`wz256` (`RegisterReadersAndWriters.lean:242ff`).
- Legacy SSE writes keep the upper bits on both sides (§1.3).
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

**D-K options.**
- **(a) Keep the pin and document the gap.** Default. No cost.
- **(b) Generalise the pin.** Make `userInitVal`'s CR4 a parameter `cr4 ∈ {0x620, 0x40620}`
  (only OSXSAVE added; XCR0 does not exist in the model). This changes `UserMode64`, which every
  proof uses through `R.mode`. The ctrs literal is used in proofs only in
  `KR/Model/Mode.lean:45-47` (`UserMode64.ctrs`) and `:64-76`
  (`alignment_checking_enabled_p_run`). `userInitVal` is also used in `Model/Witness`,
  `Statement/RTotal`, `Check/Clauses` and `UserInit`. With the parameter, the old `R` is
  `R_cfg 0x620`, and old headlines follow by instantiation. This would be a separate
  statement-change lifecycle (two independent reviewers, lean-spec-authoring), after C.
- **(c) Pin OSXSAVE = 1 outright.** This changes R itself. `RefinementFor` under the new R neither
  implies nor is implied by the old one. Old headlines are no longer derivable. Rejected.

**Recommendation:** (a) now, and (b) as a separate later stage if hardware-faithful configuration
for VEX programs is wanted. C itself is not a statement-change stage.

### 4.4 Encoder work for C and SSE

- `Enc.encodeAt` returns `none` for `.avx` (`KR/Encoder/Core.lean:561`) and for `mulx`
  (`Core.lean:514`).
- New code (`KR/Encoder/Vex.lean`, §2.4):
  - a 2-byte and 3-byte VEX prefix builder (R̄ X̄ B̄, m-mmmm, W, v̄vvv, L, pp);
  - legacy-SSE mandatory prefixes (66, F3) before REX;
  - the ModRM/SIB reuse of `memMod`;
  - a `vex2`/`vex3` choice hint, because assemblers pick C5 when they can.
- Size: 200-350 lines (estimated).
- It is checked by G-enc rows against GNU as and LLVM (§6), not trusted. The encoder is not in
  the TCB (DESIGN §4.3).

## 5. Implementation plan

### 5.1 Stages

Each stage runs the implement / adversarial-review / fix lifecycle and merges only when its last
review is clean, as in DESIGN §6.6.

**Rules for every stage:**
- Each file elaborates in under 60 CPU-s (`doc/evidence/stageC-plan.md`).
- Each stage adds its `S_<batch>` to `S_A`, `S_B` or `S_C` and re-proves `headline_ext`, so that
  the headline is always the strongest proved statement.
- The check command for stage X is:

  ```
  timeout 3600 lake build KrakenRefinement.Sim.Forms.<X> KrakenRefinement.HeadlineExt \
    && timeout 600 lake env lean test/headline/Axioms.lean
  ```

  plus the byte-identity check of §2.4 and the batch's census or classifier `decide +kernel`
  test.

| # | stage | files owned (new unless marked) | forms | cost (lines; CPU) |
|---|---|---|---|---|
| E0 | scaffolding: `refinementFor_mono`, `refinementSigFor_mono`, `S_ext := S_xmss3a20` (no new forms yet), `headline_ext`, `headline_of_ext`, `headline_990_of_ext`, guard theorem | `KR/Ext/Mono.lean`, `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, root imports (edit) | 0 | ~120; < 10 s (extrapolated from `Programs3a20/Set.lean`) |
| E1 | A-1 `S_aluCarry` | `Sim/Forms/AluCarry/`, `Model/Forms/AluCarry/` | 10 | 1,000-1,500 |
| E2 | A-2, A-3 `S_unary2` (incl. the pilot's `neg64`) | `Sim/Forms/Unary2/`, `Model/Forms/Unary2/` | 8 | 900-1,300 |
| E3 | A-4, A-5 `S_shift2` | `Sim/Forms/Shift2/`, `Model/Forms/Shift2/` | 27 | 2,700-4,000 |
| E4 | A-6 … A-11 `S_extMisc` | `Sim/Forms/ExtMisc/`, `Model/Forms/ExtMisc/` | 24 | 2,400-3,600 |
| E5 | B-3 `S_addr32` (D-H re-opened) plus the `…AW` register variants | `Sim/Forms/Addr32/`, `Model/Lib/Addr32.lean` | 22 | 1,600-2,200 |
| E6 | B-1 `S_string` | `Sim/Forms/String/`, `Model/Lib/String.lean`, `Sim/Lib/String.lean` | 32 | 3,500-5,000 |
| E7 | B-2 `S_rot816` (I-6 option (i)) | `Sim/Forms/Rot816/`, `Model/Forms/Rot816/` | 8 | 900-1,300 |
| E8 | tier 2, A-12/A-13 `S_narrow` | `Sim/Forms/Narrow/`, `Model/Forms/Narrow/` | 36 | 2,900-4,300 |
| E9 | encoder `Enc.encX`, `encX_regular`, `instrSim_transfer`, `refinementFor_enc_transfer` (D-N), G-enc rows | `KR/Encoder/Vex.lean`, `KR/Glue/EncTransfer.lean`, `test/genc/` rows | 0 | 600-1,000 |
| E10 | A-SSE `S_sse` and C `S_vex` (zmm library) | `Sim/Forms/Sse/`, `Sim/Forms/Vex/`, `Model/Lib/Zmm.lean` | 37 | 4,500-6,500 |
| — | optional D-K (b), a statement change | `Statement/Defs.lean` (edit), `Model/Mode.lean` (edit) | 0 | not estimated |

Total: 204 forms, about 21,000-31,000 lines (the sum of the per-stage ranges: 21,120-30,820). The order puts the cheapest and most-used forms
first, and puts the stages that touch the encoder (E9, E10) last, so that A and B land on the
untouched `Enc.enc`. E5 must precede E6, because the W32 string forms use its library.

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

**Extrapolation (labelled).**

| family kind | per form (lines; CPU-s) | basis |
|---|---|---|
| register ALU/unary with a library already present | 100-155; 1.5-3 | measured pilot 155 / 1.6; existing forms 67-138 lines, 0.8-3 CPU-s (`doc/evidence/pilot-bridge.md:177-188`, `c2-aluReg.md:151-153`) |
| new flag shapes (adc carry-in, mul two writes, bt undefined) | 120-180 + a library of 150-300 per family | extrapolated from `AluRI64` and `Unary64` |
| memory and addr-32 variants | 60-100 | extrapolated from `XorRM`/`MovIdx` (`c2-memAlu.md:112-129`) |
| string (rep) | 40-80 per form + a library of 600-1,000 | not measured; a new loop proof |
| SSE/VEX | 100-150 per form + a zmm library of 400-800 + an encoder of 200-350 | not measured; 512-bit `zmmVec` updates are the main unknown |

The total of about 21,000-31,000 lines comes from §5.1's per-stage ranges. CPU: 204 forms ×
1.5-4 s plus libraries gives 10-20 CPU-min of elaboration, well under DESIGN's per-form
thresholds (D-G: ≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines per form).

## 6. Testing plan

**G-enc** (`test/genc/`, `doc/evidence/genc.md`): add one row per new form to `Gen.lean`, with
the operand sweeps the existing rows use:
- every register, including r8-r15, and for SSE and VEX xmm8-15/ymm8-15;
- every disp class, SIB with every scale, aw W32 with 0x67;
- rep with and without `repFirst`;
- VEX2 and VEX3.

Each row is checked byte-equal against GNU as and LLVM by `drive.py`. Gate: 0 mismatches, or
each mismatch explained as a `causes.txt` class.

**Hardware vectors** (`test/hw/`, `HwVec/Emit.lean`, `hw.py`), undefined-aware:
- `hw.py compare` already masks the model's undefined bits (`test/hw/README.md:10,18`). New
  per-form generators must record Kraken's undefined set per form, so that a flag both sides
  leave undefined is not compared. The sets are:
  - mul/imul1: SF ZF AF PF;
  - bt/bts: PF AF SF OF;
  - rcl/rcr, ror/rol: OF when count ≠ 1;
  - sar/shl/shr: AF, and OF when count ≠ 1;
  - shld/shrd: AF, and OF when count ≠ 1.
- Mandatory cells:
  - every narrow rotate at m ∈ {0, 1, width−1, width, width+1, 31};
  - rcl/rcr at 8/16, never hardware-tested before;
  - rep movs/stos at count {0, 1, 2, 17} × DF {0, 1} × aw {64, 32}, including aw-32 pointer
    wrap at 2^32 − 1;
  - adc/sbb with CF in {0, 1};
  - movsx at the sign boundary;
  - the SSE/VEX forms with upper-lane garbage in the destination.
- Run on this host's CPU (AMD EPYC 9254, which has AVX2; `doc/evidence/hw-model.md`).

**lockstep3** (`test/lockstep3/RunForms.lean`, `RunDirected.lean`): add directed cells per new
form, through the proved-sound Bool checkers (`KrakenRefinement/Check`, `stepSim_at_of_checks`).
- Kraken `step1` leaves, the runner, and x86isa under the three choice sources.
- The rep cells check that the n = c+1 model steps are found (the runner iterates `runN` until
  `R` holds).
- The mutation self-test is extended with one Kraken-side and one model-side mutation per new
  family.

**Axiom audit** (`test/headline/Axioms.lean`):
- Add `headline_ext`, `headline_ext_sig`, `headline_of_ext`, `headline_990_of_ext`,
  `refinementFor_mono` and every `instrSim_<batch>`.
- Expected footprint: `[propext, Classical.choice, Quot.sound]` or a subset.
- The lexical ban (`sorry admit axiom native_decide bv_decide implemented_by extern`) is checked
  by grep over the new files as a second gate, not as the gate.

## 7. Risks, open decisions, scope

### Risks

| risk | trigger | mitigation |
|---|---|---|
| a model I-6-like bug in a path never hardware-tested (rcl/rcr 8/16, shld/shrd, sar 8/16, the movs W32 pointer path) | a proof gets stuck on a goal that is false | hw vectors before the proof stage (§6). A false refinement becomes a finding, and the form is excluded statically, as with I-6 |
| a vacuous form through Kraken `False` (`gp_unaligned`, `unimplemented`) | a form proved "too easily" | the non-vacuity witness (§2.3 (4)) runs a non-False form per family, and the review checks each `instrSim_*` for `False.elim` of `hstep` |
| the cost of the rep-string induction | E6 over 2× its estimate | split E6: no-rep first (one step on both sides), then rep |
| the cost of 512-bit `zmmVec` terms (simp or decide blowup) | E10 file over 60 CPU-s | prove at abstract `BitVec 512` with `setWidth` lemmas, with no concrete vectors |
| encoder transfer (D-N) harder than expected | `instrSim_transfer` fails on `CodeAt` | fall back to the in-place `Enc.encodeAt` edit (D-N option (b)) |
| imul1 or count-0 r32 write-back differs | §1.1 A-3 and §3.2 stage obligations | read before proving; if the refinement is false, it becomes a finding plus an exclusion |
| byte-identity broken by the root import edits | `.olean.hash` of old modules changes | imports only in the root file; old modules do not import new ones |

### Open decisions (next free ID D-K; recommended defaults in bold)

| ID | question | options | default |
|---|---|---|---|
| D-K | R's CR4 pin for VEX | **(a) keep and document**; (b) a parametric pin in a separate statement stage; (c) pin OSXSAVE = 1 (rejected) | **(a)** |
| D-L | I-6 policy | **(i) static exclusion**; (ii) a guarded `RefinementForG`; (iii) a postprocess patch | **(i)** |
| D-H (re-open) | address size 32 | **include (B-3)**; keep narrowed | **include** |
| D-M | tier-2 widths (A-12/13) in this campaign | **yes, as E8, after B**; defer | **yes** |
| D-N | how SSE/VEX enter the encoder | **(a) a separate `Enc.encX` plus a transfer lemma**; (b) edit `Enc.encodeAt` in place (old proofs recompile, statements unchanged) | **(a)** |
| D-O | literal-only counts for narrow rotates | **literal only**; also label-valued counts with a kernel-decided value at the layout | **literal only** |

### Out of scope

- D (§1.6): impossible against this model. `x86_model_error` or the three-byte stub means there
  is no model successor.
- E: not Kraken operations, so there is no Kraken program to refine.
- D-K (b) unless chosen.
- 8/16-bit `%cl` rotates (I-6) unless D-L (iii).
- `bswap r16`, which is `undefined` in Kraken and not encodable.
- `shld`/`shrd` at W16, whose SDM result is undefined for count > 16. Kraken `Sem:843-869` would
  need checking.
- Whole-program `Eventually` proofs for programs that use the new forms. Those are leanVM's.
