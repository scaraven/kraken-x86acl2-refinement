# Extending the refinement to groups A, B and C: design brief

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 1.** The design decisions this brief made that still hold
are stated in [DESIGN.md](../DESIGN.md) §10, and its open decisions (§7) are resolved in DESIGN
§8; the results of every round are in [RESULTS.md](../RESULTS.md). §5.1 ("Shared files") still
governs how stages edit the shared Lean files.

Status: **implemented** (2026-12-09, main `047a615`). Stages E0-E15 and EL have landed: 208 of
the 216 planned forms are proved, and every one of the other 8, and every exclusion, has its
reason in §5.1 ("Final coverage"). §1-§4 and §6-§7 are the design as written before the stages
ran (2026-12-08, base `5c984b0`; the pilot `neg r64`, §5.2, and the compile checks, §2.5, were
run outside the repository); where a stage departed from it, its section in §5.3 ("Stages as
landed") says so.

**Round 2** (2026-12-09) is recorded in [EXTEND-2.md](EXTEND-2.md), not here. It proved the 8
planned forms this round left (the 4 `bts` forms, after lean-sail's fix for I-8, and
`vpaddd`/`mulx` with a memory source), 210 of the 269 residue cells and all 94 addressing-mode
variants of §1.7, and forms of operations that only upstream Kraken has (§1.6, group E). Its last
section, "Round 2 summary", has the totals and what is still not done. This file is unchanged
apart from such pointers, the header above, a few status corrections, and the E1 witness
paragraph of "Stage E1 as landed" (moved here from DESIGN §6.8).

Paths: `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`, `Syn` = `.../X64/Syntax.lean`
(Kraken fork `6930e39c`); `Out/` = `vendor/x86isa/Out/`; `KR/` = `KrakenRefinement/`. "By reading"
means that we compared the source text by hand and have no proof or test yet. Every such claim
becomes a proof obligation in the stage that owns the form (§5).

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

1. **The forms.** The plan covers **216 planned forms**. A form is one `InstrSimFor` predicate,
   as in `KR/Sim/Forms/*`. Of these, 135 are in A, 62 in B and 19 in C (§1.5).
   - A splits into 86 tier-1 scalar forms (69 for new operations, A-1..A-11, and 17 for the
     32/64-bit register forms of already-covered operations, A-16), 33 tier-2 forms (8- and
     16-bit register widths, A-12/A-13) and 16 SSE-integer forms.
   - **The 216 are a chosen subset, not all of A+B+C.** Selection rule: every register form
     at W32 and W64 of every A/B/C operation, except `movzx r64←r8` and `movzx r64←r16`
     (compilers write the r32 form `movzbl`/`movzwl`, which zero-extends to 64 bits; §1.7); the forms that leanXMSS-style compiler output
     uses (memory source for adc/sbb, movsx loads, `jmp`/`call` through memory); W8/W16 register
     forms of the seven common ALU operations and four unary operations; rep strings at every
     width; address size 32 for the existing memory predicates; and VEX/SSE at xmm and ymm.
     The form space of the same operations has **269 further cells** (at address size 64),
     mostly memory destinations and narrow widths. A second axis, the **addressing mode**
     (base+disp, base+index·scale+disp, rip-relative, base-less), adds **94 mode variants** of
     proved or planned memory cells that no predicate admits, among them
     `mov (%rdi,%rcx,4), %eax` (§1.7, "Addressing modes"). §1.7 lists both residues per
     operation with a reason and a count; open decision D-P (§7) asks whether to plan any of
     them now.
   - The vendored model dispatches every one of the 216 forms to a real semantic function. None
     of them reaches `x86_model_error` or the three-byte stub.
   - By reading, every one has the same results and flags as Kraken, or Kraken's undefined set
     contains the model's. There are two exceptions, both model defects, and both are excluded
     statically: the 8- and 16-bit rotates, where I-6 makes the refinement false for some counts
     (§3.3), and the two **ymm stores** `vmovups`/`vmovdqu [m256], ymm`, where the model stores
     only the low 128 bits and zeroes the upper 16 bytes (new issue **I-7**, §3.5). The
     ymm stores are not counted in the 216.
2. **Corrections to the provisional grouping** (`CONTEXT.md`):
   - (a) **C needs no change to R.** The model's VEX path never reads CR4.OSXSAVE or XCR0
     (§4.1; the state holds XCR0 as `ctrs[16]`, correction of round 3). C is "needs VEX encoder
     code", not "needs a new pin".
   - (b) `rcl`/`rcr` at 32 and 64 bits move from B to A. The undefined OF uses the existing
     ∀-instantiation pattern, and these widths are outside I-6 (§1.1 A-5).
   - (c) `rcl`/`rcr` at 8 and 16 bits join I-6 in B (`Out/RotatesSpec.lean:36-62, 64-91,
     296-323`).
   - (d) `mulx` is a scalar `Operation` (`Syn:218`), but it is VEX-encoded, so it goes with C for
     the encoder work.
   - (e) The SSE-integer forms are A in semantics. They need the same new encoder branch as C,
     because the encoder rejects every `.avx` instruction (`KR/Encoder/Core.lean:561`).
   - (f) `vpaddd` at xmm and ymm is C; at zmm it is D, because EVEX dispatch has no instructions.
     `vmovups` and `vmovdqu` at zmm are D for the same reason.
   - (g) `nop n`, `dec`, `jmp r/m64` and `call [mem]` are A.
   - (h) `vmovups`/`vmovdqu [m256], ymm` leave C: the model's ymm store is wrong (I-7, §3.5).
3. **Statement.**
   - Add `S_A`, `S_B` and `S_ext := S_xmss3a20 ∨ S_A ∨ S_B` under the unchanged `Enc.enc`.
   - Add `S_C` and `S_extX := S_ext ∨ S_sse ∨ S_C` under a separate encoder `Enc.encX`, which
     adds VEX and SSE. The encoder decision is D-N (§2.4).
   - Add `refinementFor_mono` and `refinementSigFor_mono`.
   - Add `headline_ext : RefinementFor Enc.enc S_ext` and, in the last stage,
     `headline_extX : RefinementFor Enc.encX S_extX`. Also add derivations of the existing
     headlines from them.
   - The step from the `Enc.enc` results to `Enc.encX` must cover **mixed programs** (scalar
     and VEX instructions in one `Host.prog`), where `Encodable Enc.enc` is false. §2.4 gives
     the two transfer lemmas with exact statements: `refinementFor_enc_restrict` (proved in a
     scratch file, 39 lines with its statement) and `instrSim_transfer` (stated and compiled; its proof is a Host
     substitution, unproved, the first deliverable of stage E9).
   - **The step1 route** (`RefinementStep1For`, the form leanVM's `Spec` and `compose/` use,
     `KR/Headline/Step1.lean:45`). `headline_ext_step1 : RefinementStep1For Enc.enc S_ext` is a
     one-liner from E0, but its `StackDiscipline` premise requires `rspKind i ≠ .other`
     (`KR/Lift/Step1.lean:58-61`), and `rspKind` (`KR/Lift/Kinds.lean:60-82`) says `other` for
     `mul`, `imul1`, `mulx`, `rcl`, `rcr`, `movs`, `stos`, `jmp` through a register or memory and
     every `.avx` instruction: **85 of the 216 forms**. A program containing one of them gets no
     step1 or `ret` result from that one-liner. Stage **EL** (§2.6, §5.1) adds a parallel
     classifier `rspKindX` and discipline `StackDisciplineX` in new files, with
     `stackDisciplineX_of : StackDiscipline p → StackDisciplineX p` (proved in scratch) and
     `headline_ext_step1X`/`headline_ext_retX`; the old step1 headlines stay derivable. An
     indirect `jmp` is admitted only directly after a push, pop or small `rsp` access (the
     `pop; jmp *%reg` tail-call shape), the cheapest sound rule; jump-table `jmp`s and the
     `add $n, %rsp; jmp *%reg` tail call stay outside the step1 route. Open decision **D-R**.
   - Add no new hypothesis to `RefinementFor`. The I-6 and I-7 restrictions are part of
     `S_B`/`S_C`, not hypotheses (§2, §3.3, §3.5). `StackDisciplineX` replaces, and is implied
     by, the existing `StackDiscipline` premise (§2.6).
   - Existing files stay byte-identical. The only exception is the root import list
     `KrakenRefinement.lean` (§2.4). This holds under D-N (a) only if `instrSim_transfer` is
     proved; if it is not, the fallback D-N (b) edits `Enc.encodeAt` in place, which changes a
     constituent of every existing statement (§2.4).
   - The §2 statements, the mono lemmas, `headline_ext`, `headline_ext_sig`, the derivations and
     both transfer statements were compile-checked in a scratch file (§2.5); the E0 shape of
     `S_ext` and the step1 statements of §2.6 in a second one.
4. **I-6 default:** option (i), static exclusion. It admits 8- and 16-bit rotates only with a
   literal immediate whose masked count is at most the rotation width, and admits no `%cl` form.
   Option (ii) changes the shape of `RefinementFor`. Option (iii) adds a trusted edit and
   re-opens proved 32- and 64-bit rotate proofs (§3.3).
5. **D-H:** re-open it and include address size 32 (B-3). The encoder already has the 0x67 path
   (`memMod`, `KR/Encoder/Core.lean:185-215`; 0x67 at `:188`), and Kraken's count-0
   `undefined` is harmless under ∀ (§3.1, §3.4).
6. **Cost.** The measured pilot `neg r64` (model run plus `InstrSimFor`) took 1.6 CPU-s, 1.75 GB
   peak RSS and 155 counted lines (§5.2). By extrapolation, the 216 planned forms would take
   about 23,600-34,600 lines and 4-21 CPU-min of elaboration, in twelve stages E0-E10 and EL
   (§5). (As run: eighteen stages, E11-E15 added after E8 and E10 landed partially, §5.1.)
   This is the cost of the planned subset, not of all of A+B+C (§1.7).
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
  **The tool records only the first call site of each function per opcode.** It does not show
  that a form's prefix, VEX.pp, VEX.L or VEX.W variant reaches that function. For the C forms
  the per-variant branches were read by hand and are cited per form (§1.5). For the legacy
  forms the cited line is the first call site; checking the mandatory-prefix / REX.W / 0x66
  condition of each form's branch is a **stage obligation** of the stage that owns the form.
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

**A-16: the 32/64-bit register forms of already-covered operations (17 forms, added in round
1).** These are the register cells at W32 and W64 that the existing predicates leave out. A
compiler emits them for `int`/`long` arithmetic, so leaving them out would defeat the motivation
(a `sub %ecx, %eax` would be outside `S_ext`). The existing predicates were listed with
`grep -rhoE "^def [A-Z][A-Za-z0-9]+ \(i : Instr\) : Prop" KrakenRefinement/Sim KrakenRefinement/Programs3a20`;
none of `SubRR32 AndRR32 CmpRR32 AddRI32 SubRI32 AndRI32 XorRI32 TestRI32 OrRI64 XorRI64 TestRI64
Inc32 Not32 Cmov32 Imul32` exists.

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| A-16 | `add r32,imm`; `sub` r32,r32 · r32,imm; `and` r32,r32 · r32,imm; `or r64,imm`; `xor` r64,imm · r32,imm; `cmp r32,r32`; `test` r64,imm · r32,imm (11); `inc r32`, `not r32` (2); `cmovcc r32,r32` (1); `imul r32,r32` (1); `imul` r64,r64,imm · r32,r32,imm (2) (17) | `Sem:670-811` (ALU, inc, not), `663-666` (cmovcc), `787-796` (imul) | the dispatch paths of the existing forms, with REX.W set for W64 and clear for W32 (01/29/21/39/85, 81/83 /0,/1,/4,/5,/6,/7, F7 /0, FF /0, F7 /2, 0F 4x, 0F AF); imul with imm: 6B/69 → `x86_imul_op_en_rmi` `Out/Multiply.lean:240` (`Step:2657/2703`); 0F AF → `x86_imul_op_en_rm` `Multiply.lean:187` (`TwoByte:9129`) | as the proved W64/W32 forms (`AluRR32`, `AluRI32`, `Imul64`, `Unary64`). imul: CF = OF = (result ≠ sign-extension), SF ZF AF PF undefined in K (`Sem:792-795`); the model's rmi body is a **stage obligation** like imul1. `cmovcc r32` with a false condition: K writes `s.regs.get dst` back at W32, which zero-extends; the model writes the register truncated when `operand_size = 4` in 64-bit mode (`x86_cmovcc` `Out/Conditional.lean:282`, branches `:306-319`). Equal by reading | `aluOp`, `testOp` (`Core.lean:315`), `unaryOp`, `imulOp` (`Core.lean:409-423`: both the `none, .imm` and `some (.reg r), .imm` shapes go to 6B/69) | the same recipe as `AluRR32` (`KR/Sim/Forms/AluReg/Alu32.lean`), `AluRI32` (`KR/Sim/Forms/AluImm/AluRI32.lean`), `Imul64`, `Cmov64` |

Tier 1 with A-16: 69 + 17 = **86**.

### 1.2 Group A, tier 2: 8- and 16-bit register forms (33 new forms)

| id | forms (n) | K | M | Flags | Enc | reason |
|---|---|---|---|---|---|---|
| A-12 | `add sub and or xor cmp test` × {r,r; r,imm} × {W8, W16}: 28 cells, of which `test r8,imm` (`TestRI8`) and `and r8,imm` (`AndRI8`) are already proved (`KR/Sim/Forms/AluImm/AluRI8.lean:23, :27`) (26) | `Sem:670-811` | the byte opcodes 00-3D/84/85 and 80/81/83/F6 /0 at size 1; 0x66 for size 2 (`select_operand_size`) | as for 64 and 32 bits; the 8-bit flag lemmas exist (`cmp_status8`, `KR/Sim/Forms/NarrowMem/AluMI8.lean:83`) | `aluOp` with `opsz` (0x66), byte opcodes | 8/16-bit register writes merge (`set8`/`set16`); a library for this exists (`NarrowMem`) |
| A-13 | `inc not neg dec` × {W8, W16}: 8 cells, of which `inc r8` (`Inc8`, `KR/Sim/Forms/AluImm/Inc8.lean:20`) is already proved (7) | `Sem:701-724, 811` | FE/FF, F6/F7 groups (`KR/Model/Forms/AluImm/Unary.lean:23-159`) | as tier 1 | `unaryOp` | the same |

Tier 2: 26 + 7 = **33**. It is lower priority. Compilers emit these widths mainly for byte and word data. The
leanXMSS census uses none of them (`doc/evidence/census.md`).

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

The table counts, per operation, the cells of the form space at address size 64 (width ×
operand kind), the cells already proved (existing predicates), the cells planned above, and the
residue. Operand kinds: binary ALU `r,r · r,imm · r,[m] · [m],r · [m],imm` (5; for `test` 4, because its `r,[m]` and `[m],r` shapes both encode as `85 /r`
and are counted once); unary `r · [m]`; shifts and rotates
`{r, [m]} × {imm, cl}`; widths W8 W16 W32 W64 unless the syntax restricts them (`Syn:193-253`).
Address size 32 is a separate axis: only the 22 B-3 predicates and the 16 B-1 `aw = W32` string
forms are planned at W32; **every other memory cell below, and every planned memory form outside
B-3, is residue at address size 32.** The addressing mode is a third axis: a memory cell counts
as "proved" or "planned" below when **at least one** mode of it is; the modes that are not are
counted separately under "Addressing modes" after the table.

| operations | cells | proved | planned | residue | what the residue is | reason it is not planned |
|---|---|---|---|---|---|---|
| `add adc sub sbb and or xor cmp` (8 × 5 × 4) + `test` (4 × 4) | 176 | 23 | 47 (A-1 10, A-12 26, A-16 11) | 106 | memory kinds at every width except xor RM64/MR64/MI8, cmp MI8 (proved) and adc/sbb RM64 (planned): 98; adc/sbb at W8/W16 r,r and r,imm: 8 | memory destinations: a read-modify-write library (load, op, store with one address) is new work; not in the leanXMSS census. Narrow adc/sbb: rare |
| `inc dec neg not` (4 × 2 × 4) | 32 | 3 (`Inc64`, `Inc8`, `Not64`) | 13 (A-2 4, A-13 7, A-16 2) | 16 | every memory form | read-modify-write, as above |
| `mul imul1` (2 × 2 × 4) | 16 | 0 | 4 (A-3) | 12 | W8/W16 register (4; W8 writes ax, W16 writes dx:ax); memory at every width (8) | narrow multiplies are rare in compiler output; the two-register write library comes first at W32/W64 |
| `imul` 2/3-operand (`r,r · r,[m] · r,r,imm · r,[m],imm` × W16/W32/W64; no W8) | 12 | 1 (`Imul64`) | 3 (A-16) | 8 | W16 (4); memory source at W32/W64 (4) | memory-source multiply: deferred with the memory-source family |
| `shl shr sar rol ror rcl rcr` (7 × 2 × 2 × 4) | 112 | 10 | 28 (A-4 12, A-5 8, B-2 8) | 74 | memory at every width (56); `sar` W8/W16 imm/cl (4); `shl`/`shr` W16 imm (2); `shl`/`shr` W8/W16 cl (4); narrow rotates by `cl` (8) | memory: read-modify-write. Narrow `cl` rotates: I-6 (§3.3). Narrow `sar`/`shl`/`shr` (14): **untested model paths of the same family as I-6** (`sar_spec_8`, `shl_spec_8/16`, `Out/ShiftsSpec.lean`); plan them only after hw vectors (§6) |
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

Residue total: 106 + 16 + 12 + 8 + 74 + 16 + 4 + 6 + 6 + 4 + 1 + 8 + 1 + 4 + 1 + 2 = **269
cells** at address size 64, plus the address-size-32 variants of every memory cell outside B-3.
(Pointer: round 2 proved 210 of the 269 and all 94 mode variants below; [EXTEND-2.md](EXTEND-2.md),
"Round 2 summary", lists the 59 cells that remain. Round 3 brought them to 25 and round 4 to 1:
stage P4 fixed I-6 and I-7 in the pinned translator and proved the narrow rotates by `cl` (8
register, 8 memory) and the two `[m256], ymm` stores of the rows below, and stage P1 the six
`push`/`pop` cells; only `bswap r16` remains, which Kraken leaves `undefined`.
[EXTEND-3.md](EXTEND-3.md), [EXTEND-4.md](EXTEND-4.md), "Round 4 as integrated".)
The largest single block is the **memory-operand family**: 98 + 16 + 56 + 8 = 178 cells of the
binary ALU, unary, shift and shld/shrd operations, mostly read-modify-write destinations
(`cmp`/`test` memory forms and `r,[m]` sources only read). It needs one new library lemma
(load at an address, operate, store at the same address, `MemAgree` preserved; the existing
`XorMR64`/`XorMI8` proofs are its pattern), after which each cell is thin. Open decision **D-P** (§7) asks whether to add it as a stage.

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

These definitions go in new files only (§5.1). Each `S_<batch>` is a disjunction of the batch's
form predicates, as `S_xmss` is (`KR/Sim/Xmss.lean:24`). Each has a Boolean classifier and a
soundness lemma (`<batch>B`, `<batch>B_sound`), as `KR/Sim/Forms/*/Classify.lean` has.

```lean
-- KR/Ext/Set.lean
/-- Group A, scalar forms (EXTEND-ABC §1.1–1.2). The 16 SSE forms of A (§1.3) are not here:
they need `Enc.encX` and are in `S_sse`. -/
def S_A (i : Instr) : Prop :=
  S_aluCarry i ∨ S_reg32 i ∨ S_unary2 i ∨ S_shift2 i ∨ S_extMisc i ∨ S_narrow i
/-- Group B: string operations, narrow rotates at safe literal counts, address size 32. -/
def S_B (i : Instr) : Prop := S_string i ∨ S_rot816 i ∨ S_addr32 i
/-- Every proved scalar form, under the unchanged encoder `Enc.enc`. -/
def S_ext (i : Instr) : Prop := S_xmss3a20 i ∨ S_A i ∨ S_B i

theorem instrSim_ext : InstrSimFor Enc.enc S_ext :=
  instrSim_or instrSim_xmss3a20 (instrSim_or instrSim_A instrSim_B)

-- KR/Ext/SetX.lean (stage E10; encoder `Enc.encX`, §2.4)
/-- Group C: VEX-encoded forms, including `mulx`; no ymm store (I-7); no change to `R`. -/
def S_C (i : Instr) : Prop := S_vexMove i ∨ S_vzero i ∨ S_vpadd i ∨ S_mulx i
/-- Every proved form, including legacy SSE (A-14/15, `S_sse`) and VEX (C). -/
def S_extX (i : Instr) : Prop := S_ext i ∨ S_sse i ∨ S_C i
```

`∨` associates to the right, so `S_ext i` unfolds to `S_xmss3a20 i ∨ (S_A i ∨ S_B i)`, and the
`instrSim_or` nesting above follows that. `instrSim_or : InstrSimFor E S → InstrSimFor E T →
InstrSimFor E (fun i => S i ∨ T i)` (`KR/Glue/Reduction.lean:152`).

A batch may land before all of its forms are proved. Until then its predicate is the disjunction
of the forms proved so far; a batch predicate never contains a `False` placeholder for an unproved
form.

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

```lean
-- KR/Ext/Mono.lean
/-- `RefinementFor` is antitone in the instruction set. -/
theorem refinementFor_mono {E : Encoder} {S T : Instr → Prop} (hST : ∀ i, S i → T i)
    (h : RefinementFor E T) : RefinementFor E S :=
  fun hints s σ post hp he hR hev => h hints s σ post (progIn_mono hST hp) he hR hev

/-- `RefinementSigFor` is antitone in the instruction set. -/
theorem refinementSigFor_mono {W : Nat} {E : Encoder} {S T : Instr → Prop}
    (hST : ∀ i, S i → T i) (h : RefinementSigFor W E T) : RefinementSigFor W E S :=
  fun hints s σ post env hp he hR henv hev =>
    h hints s σ post env (progIn_mono hST hp) he hR henv hev
```

Both proofs only reorder binders, and both elaborate as written (§2.5); the instance binders
`[Host] [SailChoice]` are introduced automatically. `RefinementFor`'s only use of S is
`ProgIn S Host.prog` (`KR/Statement/Main.lean:33-37`), and `progIn_mono` already exists
(`KR/Programs3a20/Set.lean:29-30`). `RefinementSigFor` (`KR/Statement/RedZone.lean:124-129`) also
uses S only through `ProgIn`.

```lean
-- KR/HeadlineExt.lean
theorem headline_ext : RefinementFor Enc.enc S_ext :=
  refinement_of_stepSim Enc.enc S_ext (stepSim_of_instrSim instrSim_ext)
theorem headline_ext_sig (W : Nat) : RefinementSigFor W Enc.enc S_ext :=
  refinementSig_of_stepSim W Enc.enc S_ext (stepSim_of_instrSim instrSim_ext)
/-- The campaign headline follows from the extended one. -/
theorem headline_of_ext : RefinementFor Enc.enc S_xmss :=
  refinementFor_mono (fun i h => xmss3a20_le_ext i (Or.inl h)) headline_ext
theorem headline_990_of_ext : RefinementFor Enc.enc S_xmss3a20 :=
  refinementFor_mono xmss3a20_le_ext headline_ext
theorem headline_sig_of_ext (W : Nat) : RefinementSigFor W Enc.enc S_xmss :=
  refinementSigFor_mono (fun i h => xmss3a20_le_ext i (Or.inl h)) (headline_ext_sig W)
```

These terms go through `xmss3a20_le_ext`, so they compile unchanged from E0 on. (The round-1
compile check, §2.5, used the inline terms `Or.inl (Or.inl h)` against the post-E5 shape; those
would change text between E0 and E1.)

`refinement_of_stepSim` and `refinementSig_of_stepSim` take the encoder and the set explicitly
(`KR/Statement/Main.lean:160`, `KR/Statement/RedZone.lean:352`), as in
`KR/Programs3a20/Set.lean:39`.

These are the proved relations between the old statements and the new one. The old `headline`
(`KR/Headline.lean:74`) and `headline_990` (`KR/Headline990.lean`) are **not** re-proved through
`headline_ext`. They stay as they are, and `headline_of_ext` and `headline_990_of_ext` sit beside
them. A reviewer can therefore check that the extension strengthens the old result without any
old proof changing. The same applies to the per-program corollaries (`headline_six`,
`headline_<p>Host`, `headline_step1`, `headline_ret`, `headline_990_*`). Their `ProgIn S_xmss`
discharges do not change. A program that uses new forms gets its own `ProgIn S_ext` theorem, by
`decide +kernel` on the classifier as now. For the step1 forms (`headline_step1`,
`headline_ret` and their 990 versions) the new headlines and the derivation are in §2.6; a
program with new forms needs more than `ProgIn S_ext` there, because the stack discipline
classifies instructions too.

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

The rule is that every new definition and theorem goes in **new files**: `KR/Ext/` (including
`KR/Ext/Lift/` for stage EL), `KR/Sim/Forms/<NewBatch>/`, `KR/Model/Forms/<NewBatch>/`, the new
library files `KR/Model/Lib/Addr32.lean` (E5), `KR/Model/Lib/String.lean` and
`KR/Sim/Lib/String.lean` (E6), `KR/Model/Lib/Zmm.lean` (E10), `KR/Glue/EncTransfer.lean` (E9),
`KR/Encoder/Vex.lean` and `KR/HeadlineExt.lean`. New files may sit in existing directories; what
is forbidden is modifying, deleting or renaming an existing file. The only exception is the root `KrakenRefinement.lean`, which gains
import lines. A second exception, an edit to `KR/Encoder/Core.lean`, arises only under D-N's
alternative (b) below.

The encoder is the one place where an existing file might have to change. `Enc.enc` is used by
every existing `InstrSimFor` proof, through `enc_*` lemmas that unfold `Enc.encodeAt` on scalar
instructions, and `Enc.encodeAt` returns `none` on every `.avx` instruction
(`KR/Encoder/Core.lean:561`) and on `mulx` (`:514`).

**The mixed-program problem (round 1).** `InstrSimFor E S` quantifies over every `Host` and
takes `Encodable E hints` for the whole program (`KR/Glue/Reduction.lean:72-77`;
`Encodable`: every instruction of `Host.prog` encodes, `KR/Statement/Defs.lean:133-137`). For a
program that mixes a scalar instruction with one VEX instruction, for example
`Host.prog = [add rax, rbx; vmovdqu ymm0, [rdi]]`, `Encodable Enc.enc hints'` is false for every
`hints'`. So the existing `InstrSimFor Enc.enc S_ext` cannot be applied at the `add` of that
program, and it does not by itself give `InstrSimFor Enc.encX S_ext`. Mixed programs are exactly
the programs `headline_extX` adds, so the transfer must handle them.

**Option (a), the default: a separate encoder plus two transfer lemmas.**
- Keep `Enc.enc` as it is, byte-identical.
- Define `Enc.encX` in `KR/Encoder/Vex.lean` with `Hint := Enc.Hint × VexHint` (`VexHint`
  holds the `vex2`/`vex3` choice, §4.4). On `.regular` instructions other than `mulx` it calls
  `Enc.encode` with the first component; it adds `.avx` and `mulx`.
- Prove `encExtX : EncExt Enc.enc Enc.encX IsVex` (below) with `down := Prod.fst`,
  `up h := (h, default)`; `down_up` is `rfl`, and `agree` unfolds `Enc.encX` on non-VEX
  instructions. `IsVex i` holds for `.avx` and for `mulx`.
- Prove the two transfer lemmas, and derive
  `instrSim_extX_scalar : InstrSimFor Enc.encX S_ext := instrSim_transfer encExtX hScalar instrSim_ext`,
  where `hScalar : ∀ i, S_ext i → ¬ IsVex i` is a lemma proved per batch predicate: it ranges
  over all `Instr`, so it is not a `decide`; each disjunct of `S_ext` fixes the constructor
  (`.regular` with a non-`mulx` operation), and the proof is `rintro` plus `cases` per batch,
  as `progIn` soundness lemmas are proved today.

```lean
-- KR/Glue/EncTransfer.lean
/-- `E'` extends `E`: outside the instructions `V`, `E'` emits what `E` emits, up to a hint map
with a section. -/
structure EncExt (E E' : Encoder) (V : Instr → Prop) where
  down : E'.Hint → E.Hint
  up : E.Hint → E'.Hint
  down_up : ∀ h, down (up h) = h
  agree : ∀ (L : Labels) (c : EncCtx E'.Hint) (i : Instr), ¬ V i →
    E'.encode L c i = E.encode L ⟨c.addr, c.size, down c.hint⟩ i

/-- Lift a per-instruction result from `E` to `E'` for instructions outside `V`, in every
program, including programs that contain `V` instructions. -/
theorem instrSim_transfer {E E' : Encoder} {V S : Instr → Prop} (X : EncExt E E' V)
    (hSV : ∀ i, S i → ¬ V i) (h : InstrSimFor E S) : InstrSimFor E' S

/-- Restrict a refinement over `E'` to `V`-free programs over `E`. -/
theorem refinementFor_enc_restrict {E E' : Encoder} {V S T : Instr → Prop} (X : EncExt E E' V)
    (hSV : ∀ i, S i → ¬ V i) (hST : ∀ i, S i → T i) (h : RefinementFor E' T) :
    RefinementFor E S
```

*`refinementFor_enc_restrict` is proved* (scratch, 39 non-blank lines with its statement, §2.5). On a `V`-free program,
`codeBytes E' (X.up ∘ hints) k = codeBytes E hints k` for every `k`, so `Encodable` and `R` are
the same for the two encoders, and `h` applies. It gives the old headlines from `headline_extX`:
`refinementFor_enc_restrict encExtX hXmss (fun i h => Or.inl (xmss3a20_le_ext i (Or.inl h))) headline_extX
: RefinementFor Enc.enc S_xmss`.

*`instrSim_transfer` is stated and compiled, not proved.* Proof plan (Host substitution):
1. Given `[Host]`, `hints : Nat → E'.Hint` with `Encodable E' hints`, build `Host'` with the same
   `layout` and `gotSlot` and `prog' := Host.prog` with each `V`-instruction directive `j`
   replaced by `.byteArray ⟨(codeBytes E' hints j).toArray⟩`. By `Encodable E'`, its length is
   `Host.layout.instrSize j`, and `Layout.size (.byteArray a) _ = a.size`
   (`Kraken/Layout.lean:47-51`), so every directive keeps its size: `Host'.addrOf = Host.addrOf`,
   and `addr_determines_offset` carries over.
2. `Labels` agree: `Executable.labels` reads only `.label` directives and addresses
   (`Kraken/X64/Semantics.lean:1078-1081`), both unchanged. So `instrEffect k i` (which reads
   `Host.addrOf`, `Host.layout.instrSize` and the `Labels` instance, `KR/Glue/Reduction.lean:31-34`)
   is the same under `Host'` for the scalar `i` at `k`, and `Host'.prog[k]? = Host.prog[k]?`.
3. With `hints' := X.down ∘ hints`: `Encodable E hints'` under `Host'` (every instruction of
   `prog'` is outside `V`; `agree`); `R E hints' s σ` under `Host'` from `R E' hints s σ` under
   `Host` (`codeBytes` agree on non-`V` directives and are `[]` on the replaced ones, so `CodeAt`
   and `CodeDisjoint` only lose conjuncts).
4. Apply `h` under `Host'`. Its conclusion gives `R E hints' s' σ'` under `Host'`, `Frame s σ σ'`
   and `SameDom s s'`. Recover `R E' hints s' σ'` under `Host`: `CodeAt` for the replaced
   directives holds in `σ` (input `R`), and `Frame` keeps every memory key outside `memKey` of
   `s.data.dmem`; the code bytes are outside `dmem` (`CodeDisjoint`) and both are canonical
   (`CodeFits`, `MemAgree`), so their keys differ (`memKey` is injective on canonical addresses).
   `CodeDisjoint` for `s'.data.dmem` follows from `SameDom`.

The risk is in steps 1-2 (building a `Host` instance and the `Layout.apply` lemmas), not in the
idea. The first deliverable of stage E9 is this proof; it is preceded by the statement probe,
which already compiles (§2.5). (Proved in E9, `KR/Glue/EncTransfer.lean`; "Stage E9 as landed".)

**Option (b), the fallback: edit `Enc.encodeAt` in place.** Add the `.avx` and `mulx` cases to
`Enc.encodeAt` and, if needed, a field to `Enc.Hint`. This is **a change to a constituent of
every existing statement**: `Enc.enc` occurs in `Encodable Enc.enc hints` and in `R Enc.enc hints`
(`CodeAt`, `CodeDisjoint`) of `headline`, `headline_990`, `headline_sig` and their corollaries
(`KR/Statement/Main.lean:33-37`). The text of those theorems stays the same, but what they say
changes: programs with `.avx` or `mulx` instructions, not `Encodable` today, become `Encodable`.
On VEX-free programs the bytes are unchanged, so the old meaning is recovered by the same
`refinementFor_enc_restrict` argument applied to the old and the new `Enc.enc`. Under (b) the
change therefore needs the statement-change profile (two independent reviewers,
lean-spec-authoring), a proved old-vs-new relation (the old encoder kept as `Enc.encOld` and
`refinementFor_enc_restrict` between the two), every proof file that unfolds `encodeAt`
recompiled and re-checked, and the `.olean` byte-identity of §0.3 dropped. A new `Enc.Hint` field
also changes `Enc.enc.Hint`, the type the existing statements quantify `hints` over; a default
field value keeps the existing proofs' hint terms well-typed.

**Recommended default: (a).** The A and B stages (E0-E8) land on `Enc.enc` untouched under both
options; the choice matters only from E9. Under (a), stages E0-E8 state
`headline_ext : RefinementFor Enc.enc S_ext`, with `S_ext` containing no SSE or VEX form, and
E10 adds `headline_extX : RefinementFor Enc.encX S_extX`, where `S_extX := S_ext ∨ S_sse ∨ S_C`.
If `instrSim_transfer` is not proved within E9's budget (§5.1), switch to (b) (open decision
**D-N**, §7).

**Check, per stage:**

```
git diff --diff-filter=MDR --stat <stage-base> -- KrakenRefinement compose \
  ':!KrakenRefinement.lean' ':!KrakenRefinement/Ext' ':!KrakenRefinement/HeadlineExt.lean'
```

The output must be empty. `--diff-filter=MDR` lists only modified, deleted and renamed files, so
new files are allowed anywhere; the three exclusions are the root import file and the two
locations that the shared-file rule of §5.1 lets every stage edit. (Round 1 listed new
directories as exclusions instead, which made the check fail in E5, E6, E9 and E10, whose library
files are new files in existing directories.) Then compare the `.olean.hash` files of
`Headline`, `Headline990` and `Programs3a20.Set` before and after:
`cat .lake/build/lib/lean/KrakenRefinement/Headline.olean.hash`. Take both snapshots in the same
worktree, the base build first: the hash of an unchanged module can differ between checkouts
(`Statement/Defs.olean.hash` is `6cacb1dd9f428912` in the main checkout and `0fef301f84f142c3`
in some worktrees, for the same source), so a comparison against the main checkout or a copied
`.lake` can show a false difference.

### 2.5 Compile check of §2

The Lean of §2.1-2.4 was compiled in a scratch file outside the repository,
`brief/round1/Stmt.lean` in the run directory (90 lines, sha256 `a957a31e…0af0be`). It imports
`KrakenRefinement.Headline990`, uses `S_A := False` and `S_B := False` as placeholders (with
`instrSim_empty`), and contains `refinementFor_mono`, `refinementSigFor_mono`, `S_ext`,
`instrSim_ext`, `headline_ext`, `headline_ext_sig`, `headline_of_ext`, `headline_990_of_ext`,
`headline_sig_of_ext`, `EncExt`, `instrSim_transfer` (statement, `sorry`) and
`refinementFor_enc_restrict` (proved).

```
cd wt-brief && /usr/bin/time -f "user %U s, sys %S s, wall %e s, maxrss %M KB" \
  timeout 600 lake env lean ../brief/round1/Stmt.lean
→ ../brief/round1/Stmt.lean:47:8: warning: declaration uses `sorry`     (instrSim_transfer only)
→ user 0.53 s, sys 0.35 s, wall 0.83 s, maxrss 1832012 KB; exit 0
```

`S_C`'s batch predicates and `Enc.encX` do not exist yet, so `S_extX` and `headline_extX` were
not compiled; their shape is the same as `S_ext`/`headline_ext` with `Enc.encX`.

(Round 2 text; superseded by the landed E0 shape of §2.1, which writes `S_A`/`S_B` as the empty
disjunction `False`.) The `False` placeholders for `S_A`/`S_B` were scratch-only here. The planned
E0 shape differed (`S_ext := S_xmss3a20` plus `xmss3a20_le_ext`), and was compiled in a second
scratch file in round 2, `brief/round2/Stmt2.lean` (150 lines, sha256 `d9b0a971…ea4e65`). It
imports `KrakenRefinement.Headline990` and `KrakenRefinement.Headline990.Step1` and contains the
E0 `S_ext`, `xmss3a20_le_ext`, `headline_ext`, `headline_of_ext`, `headline_990_of_ext` in their
§2.2 text, and every statement of §2.6: `RspKindX`, `avxKeep`, `extraKind`, `rspKindX`,
`StackDisciplineX`, `stackDisciplineX_of` (**proved**), `eventually_step1C_of_step1X` (statement,
`sorry`), `RefinementStep1XFor`, `refinementStep1X_of_refinement`, `refinementStep1_of_step1X`,
`refinementStep1For_mono`, `headline_ext_step1`, `headline_ext_step1X`, `headline_step1_of_ext`,
`headline_ext_retX`, and four `decide` probes (`rspKind (mul rbx) = .other`;
`rspKindX` gives `.old .keep` for `mul rbx` and `rep movsb`, `.jmpInd` for `jmp rax`).

```
cd wt-brief && /usr/bin/time -f "user %U s, sys %S s, wall %e s, maxrss %M KB" \
  timeout 900 lake env lean ../brief/round2/Stmt2.lean
→ ../brief/round2/Stmt2.lean:94:8: warning: declaration uses `sorry`   (eventually_step1C_of_step1X only)
→ user 0.60 s, sys 0.36 s, wall 0.81 s, maxrss 1846708 KB; exit 0
```

### 2.6 The step1 route: `RefinementStep1For` for programs with new forms (round 2)

**The problem.** `RefinementStep1For E S` (`KR/Headline/Step1.lean:45-51`) is `RefinementFor`
with Kraken's plain `Eventually (step1 Host.exe)` premise, under `StackDiscipline Host.prog` and
three start-state hypotheses. It is the form leanVM's `Spec` postcondition plugs into
(`headline_ret`, `:76-88`) and the form `compose/` uses (`compose/Compose/Programs.lean:101-107`
discharges `StackDiscipline` by `stackCheck`). `StackDiscipline` requires `rspKind i ≠ .other`
for every instruction (`KR/Lift/Step1.lean:58-61`; `instrOk` returns `false` on `.other`,
`KR/Lift/Check.lean:26-28`). `rspKind` (`KR/Lift/Kinds.lean:60-82`) falls back to `keepOp`
(`:46-54`), which already accepts `adc sbb neg dec sar rol ror shld shrd movsx bswap bt bts cld
std nop` and every `imul`, `cmovcc` and `lea` shape. It returns `other` for `mul`, `imul1`,
`mulx`, `rcl`, `rcr`, `movs`, `stos`, a `jmp` that is not to a label, and every `.avx`
instruction (`:82`). The planned forms in that set are A-3 (4), A-5 (8), A-11 `jmp r64` and
`jmp [m]` (2), B-1 (32), B-2 `rcl`/`rcr` (4), A-14/A-15 (16) and C (19): **85 of 216**. The
other 131 are classified by `keepOp` or the existing patterns of `rspKind`, rsp destinations
excepted: an instance such as `neg %rsp`, `adc $1, %rsp` or `bswap %rsp` is `other` (`keepOp`'s
`NoRsp` condition, `KR/Lift/Kinds.lean:46-54`), as for the existing `S_xmss` forms, and the
program-level clauses of `StackDiscipline` still apply (the B-3 address-size-32 forms included:
the `mov` patterns of `rspKind` that require `.W64` fall through to `keepOp`).

**Tier 1 (E0, one line, no new premise).**

```lean
-- KR/HeadlineExt.lean
theorem headline_ext_step1 : RefinementStep1For Enc.enc S_ext :=
  refinementStep1_of_refinement headline_ext
```

It covers every `S_ext` program that passes the existing `stackCheck`; such a program uses only
instances of the 131 forms that `keepOp` classifies (no rsp destination).

**Tier 2 (stage EL): a parallel classifier.** In new files `KR/Ext/Lift/{Kinds,Step1,Check}.lean`:

```lean
/-- The kinds of `rspKind`, plus an indirect `jmp` (pc unconstrained, `rsp` and domain kept). -/
inductive RspKindX
  | old (κ : RspKind)
  | jmpInd
  deriving DecidableEq

/-- The AVX operations of `S_sse` and `S_C`: they write only vector registers or memory. -/
def avxKeep {w : AvxWidth} : AvxOperation w → Bool
  | .movups .. | .movaps .. | .movdqu .. | .movdqa .. | .paddd .. | .pshufd ..
  | .vmovups .. | .vmovdqu .. | .vpaddd .. | .vzeroupper => true
  | _ => false

/-- The new operations that `rspKind` sends to `other`. -/
def extraKind : Instr → RspKindX
  | .regular _ _ (.mul _) | .regular _ _ (.imul1 _) => .old .keep
  | .regular _ _ (.mulx hi lo _) =>
    if hi.base != .rsp && lo.base != .rsp then .old .keep else .old .other
  | .regular _ _ (.rcl d _) | .regular _ _ (.rcr d _) => if NoRsp d then .old .keep else .old .other
  | .regular _ _ (.movs _) | .regular _ _ (.stos _) => .old .keep
  | .regular _ .W64 (.jmp (.reg _)) | .regular _ .W64 (.jmp (.mem _)) => .jmpInd
  | .avx _ _ op => if avxKeep op then .old .keep else .old .other
  | _ => .old .other

/-- `rspKind` where it classifies; `extraKind` where it says `other`. -/
def rspKindX (i : Instr) : RspKindX :=
  match rspKind i with
  | .other => extraKind i
  | κ => .old κ

/-- `StackDiscipline` over `rspKindX`, plus: an indirect `jmp` directly follows an instruction
that establishes `rsp` near mapped memory, as a `sub $n, %rsp` must. -/
def StackDisciplineX (p : Program) : Prop :=
  ∀ k i, p[k]? = some (.instr i : Directive) →
    rspKindX i ≠ .old .other ∧
    (∀ n, rspKindX i = .old (.subRsp n) → n.toBitVec.toNat ≤ 2 ^ 12 ∧
      ∃ k' i', k = k' + 1 ∧ p[k']? = some (.instr i' : Directive) ∧ Establishes i') ∧
    (∀ n, rspKindX i = .old (.addRsp n) → ∃ i', p[k + 1]? = some (.instr i' : Directive) ∧
      (Establishes i' ∨ rspKind i' = .ret)) ∧
    (∀ l, (rspKindX i = .old (.branch l) ∨ rspKindX i = .old (.jmp l)) →
      ∃ j : Nat, p[j]? = some (.label l : Directive)) ∧
    (rspKindX i = .jmpInd →
      ∃ k' i', k = k' + 1 ∧ p[k']? = some (.instr i' : Directive) ∧ Establishes i')

/-- The old discipline implies the new one (proved in `Stmt2.lean`). -/
theorem stackDisciplineX_of {p : Program} (h : StackDiscipline p) : StackDisciplineX p

/-- The lift over the extended discipline. -/
theorem eventually_step1C_of_step1X [Host] (hc : CodeFits) (hp : StackDisciplineX Host.prog)
    {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState}
    (hm : DomMargin s.data.dmem) (hnear : StackNear s.data)
    (hev : Eventually (step1 Host.exe) post s) : Eventually step1C post s

/-- `RefinementStep1For` with `StackDisciplineX` in place of `StackDiscipline`; otherwise the
same text as `KR/Headline/Step1.lean:45-51`. -/
def RefinementStep1XFor (E : Encoder) (S : Instr → Prop) : Prop := …

theorem refinementStep1X_of_refinement (h : RefinementFor E S) : RefinementStep1XFor E S
theorem refinementStep1_of_step1X (h : RefinementStep1XFor E S) : RefinementStep1For E S :=
  fun hints s σ post hp he hst => h hints s σ post hp he (stackDisciplineX_of hst)
theorem headline_ext_step1X : RefinementStep1XFor Enc.enc S_ext :=
  refinementStep1X_of_refinement headline_ext
theorem headline_step1_of_ext : RefinementStep1For Enc.enc S_xmss :=
  refinementStep1For_mono (fun i h => xmss3a20_le_ext i (Or.inl h))
    (refinementStep1_of_step1X headline_ext_step1X)
theorem headline_990_step1_of_ext : RefinementStep1For Enc.enc S_xmss3a20 :=
  refinementStep1For_mono xmss3a20_le_ext (refinementStep1_of_step1X headline_ext_step1X)
/-- `headline_ret`'s text with `S_ext` and `StackDisciplineX`. -/
theorem headline_ext_retX … (hst : StackDisciplineX Host.prog) … := …
/-- `headline_ret`'s and `headline_990_ret`'s texts (`KR/Headline/Step1.lean:76-88`,
`KR/Headline990/Step1.lean:34-46`), proved by their own proof terms with
`headline_step1_of_ext` / `headline_990_step1_of_ext` in place of the old step1 headline. -/
theorem headline_ret_of_ext … (hst : StackDiscipline Host.prog) … := …
theorem headline_990_ret_of_ext … (hst : StackDiscipline Host.prog) … := …
```

All of these live in `KR/Ext/Lift/Headline.lean`, a file EL owns (§5.1). The three round-3
derivations (`headline_990_step1_of_ext`, `headline_ret_of_ext`, `headline_990_ret_of_ext`) were
compiled in `brief/round3/Stmt3.lean` (185 lines, sha256 `ca4a37b1…cdc7d08`, `Stmt2.lean` plus
the three theorems in full text):

```
cd wt-brief && /usr/bin/time -f "user %U s, sys %S s, wall %e s, maxrss %M KB" \
  timeout 900 lake env lean ../brief/round3/Stmt3.lean
→ ../brief/round3/Stmt3.lean:94:8: warning: declaration uses `sorry`   (eventually_step1C_of_step1X only)
→ user 0.66 s, sys 0.36 s, wall 0.84 s, maxrss 1843504 KB; exit 0
```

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
  `ret`, `:105-106`). The pc half of `CanonSucc` needs nothing: it comes from `CodeFits` at the
  next instruction (`pc_of_eventually`, `KR/Lift/Step1.lean:115`). The rsp half needs the invariant to extend to
  `(AtSub ∨ AtJmpInd) → StackNear`. At an indirect `jmp`, `StackNear` holds (the invariant), and
  the jump keeps `rsp` and the domain, so `StackNear` holds at the target, whatever it is,
  including a `sub` or another indirect `jmp`. An `AtJmpInd` state reached by falling through
  has an `Establishes` predecessor by the new clause (as `establishes_of_atSub`, `KR/Lift/Step1.lean:229-240`);
  reached through a label it is impossible, because the predecessor directive is an instruction
  (as `not_atSub_label`, `:242-250`); reached by `call`, `ret`, `push`, `pop` or another
  indirect `jmp`, `StackNear` holds already.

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
   an iterated form with one load and one store per iteration. `Effects.All` skips the
   `require_read_access`/`require_write_access` nodes (`OmniSemantics.lean:20-21`), so they
   carry no information. Membership in dmem comes from the loads and stores themselves:
   `MachineData.load`/`store` take the `Mem.loadInt s.dmem addr w.bytes = some _` branch or fall
   to `nonmem_load`/`nonmem_store` (`Sem:422-428`, `450-455`), and `Effects.All` maps those to
   `False` (`OmniSemantics.lean:17-18`). So under `All`, every accessed byte is in dmem, and
   `MemAgree` then gives canonical, present model bytes (`KR/Statement/Defs.lean:268-270`). This
   rules out the model's `model_error` on non-canonical pointers.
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
| (iii) translation patch | `scripts/postprocess_model.py` rewrites `rotate_*_bits` to use `places % width`. Then all 16 narrow forms incl. `%cl` are provable | **new trusted edit** to the model (DESIGN §4.4 lists the existing ones); it diverges from upstream Sail | re-vendoring, and the proved `RolI64`/`RolI32` model runs use `rotate_left_bits_eq` (`KR/Model/Forms/AluImm/ShiftSpec.lean:27-30`, and `ShiftSpec32.lean`), which unfolds `rotate_left_bits`; these are the only files that mention it (`grep -rln rotate_left_bits KrakenRefinement`). They need a `places % width = places` step and re-checking. That breaks byte-identity of existing files |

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

**Options** (as for I-6, §3.3):
- (i) **static exclusion (default)**: no C predicate admits a ymm store. No statement change,
  no trust change. A program with a ymm store is not in `S_extX`.
- (ii) a state-dependent side condition (ymm[255:128] = 0 at the store) has the same cost as
  I-6 option (ii): a guarded statement, and an obligation leanVM cannot discharge in general.
- (iii) a `postprocess_model.py` edit that widens `x86_operand_to_zmm_mem`'s memory path to 256
  bits (it would have to change `wme_size`'s `BitVec 128` parameter or add a 256-bit path): a
  new trusted edit to the model.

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

**D-K options.**
- **(a) Keep the pin and document the gap.** Default. No cost.
- **(b) Generalise the pin.** Make `userInitVal`'s CR4 a parameter `cr4 ∈ {0x620, 0x40620}`
  (only OSXSAVE added; XCR0, `ctrs[16]`, stays 0 because no handler on these paths reads it). This changes `UserMode64`, which every
  proof uses through `R.mode`. The ctrs literal is used in proofs only in
  `KR/Model/Mode.lean:45-47` (`UserMode64.ctrs`) and `:64-76`
  (`alignment_checking_enabled_p_run`). `userInitVal` is also used in `Model/Witness`,
  `Statement/RTotal`, `Check/Clauses` and `UserInit`. With the parameter, the old `R` is
  `R_cfg 0x620`, and old headlines follow by instantiation. This would be a separate
  statement-change lifecycle (two independent reviewers, lean-spec-authoring), after C.
- **(c) Pin OSXSAVE = 1 outright.** This changes R itself. `RefinementFor` under the new R neither
  implies nor is implied by the old one. Old headlines are no longer derivable. Rejected.

**Recommendation:** (a) now, and (b) as a separate later stage if hardware-faithful configuration
for VEX programs is wanted. C itself is not a statement-change stage. (Round 4 stage S: by user
decision option (c) was taken. `userInitVal` now pins CR4 = `0x40620` and XCR0 = `0x2E7`, Linux's
values on the reference host. The headline statements keep their text and their meaning changes
through `R` ([EXTEND-4.md](EXTEND-4.md), "Stage S as landed"; DESIGN §3.3, decision D-K).)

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
- **Shared files.** Every stage E1-E8 (and E11) also appends to files that E0 creates:
  `KR/Ext/Set.lean` (adds its batch predicate to `S_A` or `S_B`), `KR/HeadlineExt.lean`
  (appends to the proof of `instrSim_A` or `instrSim_B`; the text of `headline_ext` never
  changes), `test/headline/Axioms.lean` (appends an import of each of its modules that
  `KR/HeadlineExt.lean` does not import, at least its embedding module, which imports
  `KR/Ext/Set.lean`, and its §2.3 (4) witness module, which imports `KR/HeadlineExt.lean`, and
  `#check_std_axioms` lines for its theorems) and the root
  `KrakenRefinement.lean` (appends its imports). E10 and E12-E15 do the same with `KR/Ext/SetX.lean`. So
  the text `RefinementFor Enc.enc S_ext` stays, but `S_ext` grows at every stage. Each change
  must be a **strengthening**: the stage proves, in its defence's scratch file,
  `∀ i, S_ext_prev i → S_ext i` (one line: the new disjunction contains the old one). Under the
  landed E0 shape (§2.1) `xmss3a20_le_ext` and its proof `Or.inl h` are fixed from E0 and no
  stage edits them; a stage appends one disjunct line and one `| exact instrSim_<b>` line per
  batch (protocol in the header of `KR/Ext/Set.lean`). A stage proves the embedding of its
  batch, `∀ i, S_<b> i → S_ext i` (for `progIn_mono` in §2.3 (1), (4)), with the tactic
  `ext_embed` of `KR/Ext/Set.lean`, never with an `Or.inl`/`Or.inr` chain: the position of its
  disjunct changes when another stage's line is merged, and a positional proof in the stage's
  own file would then fail. `headline_of_ext`, `headline_990_of_ext`, `headline_sig_of_ext` and
  (from EL) `headline_step1_of_ext`, `headline_990_step1_of_ext` go through `xmss3a20_le_ext`,
  so their text compiles unchanged from E0 on. No stage removes or narrows a disjunct.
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
- Check commands (every lake/lean call under `timeout`; `Axioms.lean` under the 1200 s its
  header documents, `test/headline/Axioms.lean:12`):
  - **E0:** `timeout 1800 lake build KrakenRefinement.Ext.Mono KrakenRefinement.Ext.Set
    KrakenRefinement.HeadlineExt && timeout 1200 lake env lean test/headline/Axioms.lean`, plus
    the `.olean.hash` comparison of §2.4.
  - **E1-E8, E10:** `timeout 3600 lake build KrakenRefinement.Sim.Forms.<X>
    KrakenRefinement.HeadlineExt && timeout 1200 lake env lean test/headline/Axioms.lean`, plus
    the byte-identity check of §2.4 and the batch's classifier `decide +kernel` test. The build
    also names the stage's embedding and witness modules under `KR/Ext/`, which `Axioms.lean`
    imports and neither target builds (E4: `KrakenRefinement.Ext.ExtMisc
    KrakenRefinement.Ext.ExtMiscWitness`).
  - **E9:** `timeout 1800 lake build KrakenRefinement.Encoder.Vex KrakenRefinement.Glue.EncTransfer
    KrakenRefinement.Ext.EncXScalar && timeout 1200 lake env lean test/headline/Axioms.lean`
    (`Ext.EncXScalar` is imported by `Axioms.lean` and built by neither other target), then G-enc
    as documented (`test/genc/README.md:9-10`): `(cd WORK && timeout 2400 lake build genc)` and
    `timeout 1800 python3 -I test/genc/drive.py WORK 1 3000`, with the VEX/SSE rows added (as
    landed: mode `x`, `drive.py WORK 1 3000 x` and seed 2, and the fixed rows
    `python3 -I test/genc/x/vex3_check.py WORK2`; README "Mode x").
  - **EL:** `timeout 1800 lake build KrakenRefinement.Ext.Lift.Check
    KrakenRefinement.Ext.Lift.Headline && timeout 1200 lake env lean test/headline/Axioms.lean`, plus the byte-identity check of
    §2.4 (it covers `compose/`) and the witness `stackCheckX … = true` of §2.3 (6).

| # | stage | files owned (new unless marked; shared files above not repeated) | forms | lines (extrapolated) | CPU (extrapolated) | peak RSS per file (extrapolated) |
|---|---|---|---|---|---|---|
| E0 | scaffolding: `refinementFor_mono`, `refinementSigFor_mono`, `refinementStep1For_mono`, `S_A`, `S_B` (empty), `S_ext := S_xmss3a20 ∨ S_A ∨ S_B` (no new forms yet, §2.1 as landed), `xmss3a20_le_ext`, `instrSim_A`/`instrSim_B` (the extension point), `headline_ext`, `headline_ext_sig`, `headline_ext_step1` (tier 1, §2.6), `headline_of_ext`, `headline_990_of_ext`, `headline_sig_of_ext`, guard theorems `headline_ext_memcpy_witness`, `headline_ext_step1_hyps` | `KR/Ext/Mono.lean`, `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, root imports (edit), `test/headline/Axioms.lean` (edit) | 0 | ~120 | < 10 s (§2.5 measured 0.9 CPU-s for the same content) | 1.8 GB (§2.5, measured) |
| E1 | A-1 `S_aluCarry`, A-16 `S_reg32` | `Sim/Forms/AluCarry/`, `Model/Forms/AluCarry/`, `Sim/Forms/Reg32/`, `Model/Forms/Reg32/` | 27 | 2,700-4,000 | 27-140 s | 1.8-2.5 GB |
| E2 | A-2, A-3 `S_unary2` (incl. the pilot's `neg64`) | `Sim/Forms/Unary2/`, `Model/Forms/Unary2/` | 8 | 900-1,300 | 9-46 s | 1.8-2.5 GB |
| E3 | A-4, A-5 `S_shift2` | `Sim/Forms/Shift2/`, `Model/Forms/Shift2/` | 27 | 2,700-4,000 | 27-140 s | 1.8-2.5 GB |
| E4 | A-6 … A-11 `S_extMisc` | `Sim/Forms/ExtMisc/`, `Model/Forms/ExtMisc/` | 24 planned; 16 landed (`bt` 4 left out, `bts` 4 excluded, I-8; "Stage E4 as landed"); E11 landed the 4 `bt` cells as `S_bt` | 2,400-3,600 | 24-126 s | 1.8-2.5 GB |
| E5 | B-3 `S_addr32` (D-H re-opened) plus the `…AW` register variants | `Sim/Forms/Addr32/`, `Model/Lib/Addr32.lean` | 22 | 1,600-2,200 | 16-77 s | 1.8-2.5 GB |
| E6 | B-1 `S_string` | `Sim/Forms/String/`, `Model/Lib/String.lean`, `Sim/Lib/String.lean` | 32 | 3,500-5,000 | 35-175 s | 1.8-4 GB (the loop induction is unmeasured) |
| E7 | B-2 `S_rot816` (I-6 option (i)) | `Sim/Forms/Rot816/`, `Model/Forms/Rot816/` | 8 | 900-1,300 | 9-46 s | 1.8-2.5 GB |
| E8 | tier 2, A-12/A-13 `S_narrow` | `Sim/Forms/Narrow/`, `Model/Forms/Narrow/` | 33 planned; 21 landed (the A-12 r,r cells and A-13; the 12 r,imm cells moved to E11, which landed them, "Stage E8 as landed") | 2,650-3,950 | 27-138 s | 1.8-2.5 GB |
| E9 | encoder `Enc.encX`, `encExtX`, `instrSim_transfer` (first: its proof, §2.4), `refinementFor_enc_restrict`, G-enc rows (D-N) | `KR/Encoder/Vex.lean`, `KR/Glue/EncTransfer.lean`, `test/genc/` rows | 0 | 800-1,400 | 8-49 s | 1.8-2.5 GB |
| E10 | A-SSE `S_sse` and C `S_C` (zmm library) | `KR/Ext/SetX.lean`, `Sim/Forms/Sse/`, `Sim/Forms/Vex/`, `Model/Lib/Zmm.lean` | 35 | 4,300-6,200 | 43-217 s | 1.8-8 GB (512-bit terms unmeasured; 8 GB is D-G's limit) |
| E11 | mop-up (added after E8): A-12 r,imm `S_narrowRI`; A-8 `bt` `S_bt` | `Sim/Forms/NarrowRI/`, `Model/Forms/NarrowRI/`, `Sim/Forms/Bt/`, `Model/Forms/Bt/`, `KR/Ext/NarrowRI*.lean`, `KR/Ext/Bt*.lean`, `test/hw/narrowri/`, `test/hw/bt/` | 16 planned (12 r,imm cells, 4 `bt`); 16 landed (all 14 r,imm cells, 2 of them overlapping `TestRI8`/`AndRI8`, and the 4 `bt` cells; "Stage E11 as landed") | 1,896 (measured) | under 4 CPU-s per file (measured) | not measured |
| E12 | added after E10: model-side VEX decode, C-1 register moves and C-2, `S_vex` (5 forms); I-7 checked against `S_extX` | `KR/Model/Lib/Vex.lean`, `Sim/Forms/Vex/`, `Model/Forms/Vex/`, `KR/Ext/Vex*.lean`, `test/hw/vex/` | 5 | not estimated | — | — |
| E13a | added after E10: C-3 and C-4 register forms, `S_vexPadd`, `S_mulx` (4 forms); `KR/Model/Lib/Simd.lean` | `Sim/Forms/Vex/{Padd,Mulx}.lean`, `KR/Ext/VexCWitness.lean` | 4 | not estimated | — | — |
| E13b | added after E10: A-14 memory forms in `S_sse` (8 forms); I-9 | `Sim/Forms/Sse/MoveMem.lean`, `Model/Forms/Sse/Mem*.lean`, `KR/Ext/SseMemWitness.lean`, `test/hw/sse/mem/` | 8 | not estimated | — | — |
| E14 | added after E10: A-15 `paddd`/`pshufd` in `S_sse` (4 forms) | `Sim/Forms/Sse/Arith*.lean`, `Model/Forms/Sse/Arith*.lean`, `KR/Ext/SseArithWitness.lean`, `test/hw/sse/arith/` | 4 | not estimated | — | — |
| E15 | added after E10: C-1 memory forms, `S_vexMem` (6 forms); I-7 on hardware | `Sim/Forms/Vex/MoveMem.lean`, `Model/Forms/Vex/{Mem,DecodeMem,MoveMem}.lean`, `KR/Ext/VexMemWitness.lean`, `test/hw/vex/mem/` | 6 | not estimated | — | — |
| EL | the step1 route, tier 2 (§2.6, D-R (a)): `RspKindX`, `rspKindX`, `StackDisciplineX`, `stackDisciplineX_of`, the `safe_*` lemmas of the new kinds (incl. the `rep` induction and `safe_avx`), `eventually_step1C_of_step1X` (a copy of `KR/Lift/Step1.lean`'s proof with the `jmpInd` case), `stackCheckX` and its soundness, `RefinementStep1XFor`, `headline_ext_step1X`, `headline_ext_retX`, `headline_step1_of_ext`, `headline_990_step1_of_ext`, `headline_ret_of_ext`, `headline_990_ret_of_ext`, the `stackCheckX` witness of §2.3 (6) (the joint witness after E6); in E10 also `headline_extX_step1X`. Runs after E0, in parallel with any later stage (shared files: `test/headline/Axioms.lean`, root imports; see the rule above) | `KR/Ext/Lift/Kinds.lean`, `KR/Ext/Lift/Step1.lean`, `KR/Ext/Lift/Check.lean`, `KR/Ext/Lift/Headline.lean` | 0 | 1,000-1,500 | 10-53 s | 1.9-2.5 GB |
| — | optional D-K (b), a statement change | `Statement/Defs.lean` (edit), `Model/Mode.lean` (edit) | 0 | not estimated | — | — |


Total: 216 forms; lines 23,570-34,570 (the sum of the per-stage ranges); CPU 236-1,211 s, that
is 4-21 CPU-min. **How the CPU and RSS columns were extrapolated:** CPU = lines / 100 × 1.0 s
(the pilot: 155 lines, 1.6 CPU-s) to lines / 100 × 3.5 s (the existing library: 1,106 lines,
39 CPU-s, `doc/evidence/pilot-bridge.md:181-184`). RSS: the pilot's 1.75 GB and the §2.5 probe's
1.83 GB are almost all imports (`doc/evidence/c2-control.md:130`); the upper ends are guesses,
not measurements. **EL's basis (measured, round 2):** the existing lift, which EL copies and
extends, is 758 counted lines (`KR/Lift/Kinds.lean` 308, `Step1.lean` 355, `Check.lean` 95, by
`grep -cv '^\s*$\|^\s*--'`) and elaborates in 7.7 CPU-s with 1.91 GB peak RSS:
`for f in Kinds Step1 Check; do /usr/bin/time -f "$f user %U s, sys %S s, wall %e s, maxrss %M KB"
timeout 900 lake env lean KrakenRefinement/Lift/$f.lean; done` gave user 5.86 / 1.24 / 0.59 s,
maxrss 1906404 / 1751828 / 1726804 KB (load average 0.3). EL's range adds 250-750 lines for the
new `safe_*` lemmas and the `jmpInd` case (extrapolated) and applies the same 1.0-3.5 s per 100
lines.

The order puts the cheapest and most-used forms first, and puts the stages that touch the
encoder (E9, E10) last, so that A and B land on the untouched `Enc.enc`. E5 must precede E6,
because the W32 string forms use its library. **E9 budget:** if `instrSim_transfer` is not
proved within E9's upper line estimate, E9 stops and the user decides D-N (b) (§2.4).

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

**Extrapolation (labelled).**

| family kind | per form (lines; CPU-s) | basis |
|---|---|---|
| register ALU/unary with a library already present | 100-155; 1.5-3 | measured pilot 155 / 1.6; existing forms 67-138 lines and 0.8-2.3 CPU-s per form file, worst form `add` 3.4 s / 206 lines (`doc/evidence/pilot-bridge.md:177-188`, `c2-aluReg.md:151-153`) |
| new flag shapes (adc carry-in, mul two writes, bt undefined) | 120-180 + a library of 150-300 per family | extrapolated from `AluRI64` and `Unary64` |
| memory and addr-32 variants | 60-100 | extrapolated from `XorRM`/`MovIdx` (`c2-memAlu.md:112-129`) |
| string (rep) | 40-80 per form + a library of 600-1,000 | not measured; a new loop proof |
| SSE/VEX | 100-150 per form + a zmm library of 400-800 + an encoder of 200-350 | not measured; 512-bit `zmmVec` updates are the main unknown |

The total of about 23,600-34,600 lines and 4-21 CPU-min comes from §5.1's per-stage ranges.
Per form this is well under DESIGN's thresholds (D-G: ≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines per
form). These figures cover the 216 planned forms only, not the §1.7 residue.

### 5.3 Stages as landed (history)

One section per stage, in stage order (they landed in the order E0, EL, E2, E3, E4, E1, E7, E9,
E8, E5, E10, E11, E6, E12, E13a, E13b, E15, E14). Each records what the stage proved, tested and
left open at the time; "Not done" lists are kept as written and marked where a later stage did
the work. The present state is §5.1 ("Final coverage").

#### Stage E0 as landed (scaffolding)

`KR/Ext/Mono.lean` (`refinementFor_mono`, `refinementSigFor_mono`, `refinementStep1For_mono`),
`KR/Ext/Set.lean` (`S_A`, `S_B` as the empty disjunction `False`, `S_ext := S_xmss3a20 ∨ S_A ∨
S_B`, `xmss3a20_le_ext`, the tactic `ext_embed` and the extension protocol in its header) and
`KR/HeadlineExt.lean` (`instrSim_A`/`instrSim_B`, the extension points; `headline_ext`,
`headline_ext_sig`, `headline_ext_step1`; `headline_of_ext`, `headline_990_of_ext`,
`headline_sig_of_ext`; the guards `headline_ext_memcpy_witness`, `headline_ext_step1_hyps`). The
shape is the one of §2.1 ("The E0 shape as landed"). At E0 `S_ext` was equivalent to
`S_xmss3a20`; every existing module's `.olean.hash` was unchanged except the root import file's.

#### Stage E1 as landed (`S_aluCarry`, `S_reg32`)

`S_aluCarry` has all ten A-1 forms (`adc`/`sbb` r64,r64 · r64,imm ·
r32,r32 · r32,imm · r64,m64 with base+disp and base+index). `S_reg32` has all 17 A-16 forms:
`add`/`sub`/`and`/`xor` r32,imm, `sub`/`and`/`cmp` r32,r32, `or`/`xor` r64,imm, `test` r64,imm
and r32,imm (`F7 /0`, `A9`), `inc r32`, `not r32`, `cmovcc r32,r32` (the model zero-extends
the destination also when the condition fails, `Out/Conditional.lean:312`, as Kraken does),
`imul r32,r32` and `imul` r64/r32 with an immediate (`69`, `6B`, three- and two-operand
spellings). The model's `sbb` AF (`sbb_af_spec*`) is a Sail `while` loop (`logand_int`) that
the kernel does not reduce; `Model/Forms/AluCarry/Spec.lean` unfolds it with
`Lean.Loop.forIn_eq_of_monadTail`. Files: `Model/Forms/AluCarry/`, `Model/Forms/Reg32/` (the
size-4 runs of `not`, `inc`, `cmovcc`, `imul 0F AF` and `imul 69/6B`), `Sim/Forms/AluCarry/`,
`Sim/Forms/Reg32/`, `KR/Ext/E1/`; 26 files, 4,790 lines (4,347 non-blank); every file under 12 CPU-s
(`Model/Forms/AluCarry/Spec.lean` 11.8 s, `Sim/Forms/Reg32/Imul.lean` 11.7 s,
`Sim/Forms/Reg32/Test.lean` 6.9 s, the others under 3 s). Hardware: `test/hw/e1/` (151 vectors,
CF in {0, 1}, `cmov` r32 taken and skipped for nine condition codes, all agree); encoder bytes
against GNU as: `test/genc/e1/` (61 texts, all agree).
Witness: `KR/Ext/E1/` holds the embeddings, a 31-instruction test program with `ProgIn S_ext`
and `Encodable` by `decide +kernel`, and `headline_ext_e1_witness` (a two-step Kraken run through
`adc` and `sub r32` from an `rTotal` start).
Not tested in E1: no `test/lockstep3` directed cells were added (§6 lockstep3), no rows were
added to `test/genc/Gen.lean` or its LLVM comparison (only the GNU as check above), and only
the default hint's bytes were checked, so the register-register encodings chosen by the hint's
`swap` bit (`13`, `1B`, `2B`, `23`, `3B` /r in place of `11`, `19`, `29`, `21`, `39`) were not
compared with hardware or an assembler; the proofs cover them, through `Enc.enc` under every
hint.

#### Stage E2 as landed (`S_unary2`)

`KR/Sim/Forms/Unary2.lean` defines `S_unary2` (a `def`): `neg`, `dec`, `mul` and one-operand
`imul` on a 64-bit and on a 32-bit register (`Neg64` … `Imul1_32`, 8 forms), and proves
`instrSim_unary2 : InstrSimFor Enc.enc S_unary2`. The model runs are in `KR/Model/Forms/Unary2/`,
the per-form proofs and the classifier `unary2B` with `unary2B_sound` in `KR/Sim/Forms/Unary2/`.
`KR/Ext/Unary2.lean` proves `unary2_le_ext` (by `ext_embed`) and checks the classifier on an
eight-instruction program and against six neighbouring forms. `KR/Ext/Unary2Witness.lean` is the
§2.3 (4) witness: the program laid out at 0x401000 (`unary2Image.check` by `decide +kernel`),
`R` by `rTotal`, and `headline_ext` applied to one Kraken step of `neg rax` and one of `mul rcx`
(`headline_ext_neg_witness`, `headline_ext_mul_witness`). The encoder is unchanged: `unaryOp`
already emitted all eight forms, and G-enc's generator already draws `.neg/.dec/.mul/.imul1` on
register operands at every width.

- *The A-3 imul1 obligation.* Read line by line (`Out/Multiply.lean:128-186`) and then proved:
  the model writes the low half to rax and then the high half to rdx, with CF = OF =
  "sign-extended low half ≠ product". The Sim proof equates this with Kraken's `take`/`drop`
  of `ofInt (2w) (a.toInt * b.toInt)` and with CF = `product ≠ (ofInt w product).toInt`
  (`krImulLo64` … `krImulCf32`). No form was excluded.
- *Undefined flags.* For `mul`/`imul1` the simulated Kraken outcome takes the model's four
  `undef_flg` draws (PF AF ZF SF) as the values of Kraken's universally quantified `undefined`
  bits, as `instrSim_imul64` does.
- *New library.* `sim_gpr2_flags_rip` (`KR/Sim/Forms/Unary2/Common.lean`): the post for two GPR
  writes plus rflags and rip.
- *Measured.* 1,819 lines in 12 files; every file 0.4-2.8 CPU-s user and at most 1.86 GB peak
  RSS (`/usr/bin/time … lake env lean FILE`). That is below the §5.1 row's 900-1,300 lines ×
  9-46 s estimate in CPU, and above it in lines. The extra lines are the shared model lemmas for
  `mul`, about 445 lines.
- *Hardware.* `test/hw/unary2/` has 29 one-instruction vectors (edges: zero, the signed
  minimum, low-nibble borrows, CF kept by `dec`, 32-bit forms with nonzero upper bits, REX.B
  registers, overflow and no overflow). All 29 agree among the model, Kraken and this machine's
  CPU, with PF AF ZF SF masked as model-undefined for `mul`/`imul1` (`run.out`, `cmp.jsonl.gz`).

#### Stage E3 as landed (`S_shift2`)

`KR/Sim/Forms/Shift2.lean` defines `S_shift2` (a `def`) with the 27 register forms of A-4 and A-5
(`SarI64` … `RcrCL32`) and proves `instrSim_shift2 : InstrSimFor Enc.enc S_shift2`. The model
runs and the model-side specs per count class are in `KR/Model/Forms/Shift2/`. The Kraken effects,
the simulations and the per-form proofs are in `KR/Sim/Forms/Shift2/`, with the classifier
`shift2B` and `shift2B_sound`. `KR/Ext/Shift2.lean` proves `shift2_le_ext` (by `ext_embed`) and
checks the classifier on a 27-instruction program and against seven neighbouring forms.
`KR/Ext/Shift2Witness.lean` is the §2.3 (4) witness: the program laid out at 0x401000
(`shift2Image.check` by `decide +kernel`; the 87 bytes also equal GNU `as` output), `R` by
`rTotal`, and `headline_ext` applied to one Kraken step of `sar rax, 4` (A-4) and one of
`rcl rax, 1` (A-5) (`headline_ext_sar_witness`, `headline_ext_rcl_witness`). The encoder is
unchanged: `shiftOp` and `shxdOp` already emitted all 27 forms, and G-enc's generator already
draws these operations on register operands. Deviation from §6: E3 added no G-enc row and did
not run G-enc. The substitute evidence is the witness's 87 bytes (one register choice and one
count per form, default hint) equal to GNU `as`; it does not cover other registers or the
`D1 /k` against `C1 /k ib 1` choice under the other hint.

- *The §3.2 count-0 obligation (r32, and rcl/rcr).* Read and then proved. At count 0 the model's
  group-2 and `shld`/`shrd` runs write the 32-bit result through `write_rgfi_size` at size 4,
  which zero-extends (`write_rgfi_size4_eq8`), and keep every flag. Kraken's `s.set dst a` also
  zero-extends. The proofs cover count 0 for every form. The hardware vectors start the 32-bit
  forms with nonzero upper halves at count 0, and agree. No form was excluded.
- *Flag differences, proved equal.* For `sar` at count ≥ 2, Kraken's CF is bit 0 of
  `a.sshiftRight (n-1)` and the model's is bit n-1 of `a`. For `ror` at count 1, Kraken's OF is
  `r.msb != a.msb` and the model's is `r.msb != r[w-2]`. `rcl`/`rcr` use Kraken's CF and the
  model's `rflags` bit 0, which agree by `R`. For `shld`/`shrd` Kraken's `count > w` branch is
  unreachable at W64/W32 after masking.
- *Reuse.* `rol`/`shl`/`shr r32, cl` and `rol r64, cl` go through `rol32_sim`, `shl32_sim`,
  `shr32_sim` and `rol64_sim` of stage C2. The generic group-2 spec `shiftSpecX` is rewritten
  to C2's `shiftSpec` for digits 0, 4 and 5 (`shiftSpecX_eq`).
- *Measured.* 4,329 lines in 19 new files. Every file takes 0.4-4.9 CPU-s user and at most
  1.88 GB peak RSS (`/usr/bin/time … lake env lean FILE`). That is inside the §5.1 row in CPU and
  memory, and above its 2,700-4,000 lines.
- *Hardware.* `test/hw/shift2/` has 1110 one-instruction vectors. They cover every form at counts
  0, 1, 2, 7, 31, 32, 33, 63, 64 and 255, with two destination values (two source values for
  `shld`/`shrd`), CF 0 and 1 for `rcl`/`rcr`, and REX.B/REX.R registers; 172 of them start with
  ZF, SF and OF set (rotates at counts 0, 1, 2, 7 and 33, and every form at count 0). All 1110
  agree among the model, Kraken and this machine's CPU (`run.out`, `cmp.jsonl.gz`).

#### Stage E4 as landed (`S_extMisc`)

`KR/Sim/Forms/ExtMisc.lean` defines `S_extMisc` (a `def`) with 16 forms, and proves
`instrSim_extMisc : InstrSimFor Enc.enc S_extMisc`. The forms are:
- A-6, `movsx`/`movsxd`: `Movsx8R32`, `Movsx16R32`, `Movsx8R64`, `Movsx16R64`, `Movsxd64R`
  (register sources) and `Movsx8M64`, `Movsx16M64`, `Movsxd64M` (sources `[b + e]` and
  `[b + x*s + e]`, address size 64);
- A-7: `Bswap64`, `Bswap32`;
- A-9: `Cld`, `Std`;
- A-10: `NopN`;
- A-11: `JmpReg` (`jmp r64`), `JmpMem` and `CallMem` (`[b + ix + e]`, base a GPR).

The model runs are in `KR/Model/Forms/ExtMisc/`. The per-form proofs, and the classifier
`extMiscB` with `extMiscB_sound`, are in `KR/Sim/Forms/ExtMisc/`. `KR/Ext/ExtMisc.lean` proves
`extMisc_le_ext` (by `ext_embed`) and checks the classifier on a 16-instruction program and
against thirteen neighbouring forms (four of them `bts`). `KR/Ext/ExtMiscWitness.lean` is the §2.3 (4) witness. It lays
the program out at 0x401000 (`extMiscImage.check` by `decide +kernel`), gets `R` from `rTotal`,
and applies `headline_ext` to one Kraken step of `movsxd rax, ecx` (rcx = 0x8000_0000) and one
of `jmp rax` (`headline_ext_movsxd_witness`, `headline_ext_jmp_witness`). The encoder is
unchanged: `movxOp`, `branchOp`, `withOpReg … 0xc8` and `nops` already emitted every form.
G-enc's generator already draws `.movsx`, `.bswap`, `.cld/.std`, `.nop n` and `.jmp/.call` with
memory targets (`test/genc/Gen.lean:191-247`), so no rows were added.

- *Indirect targets.* `jmp`/`call` through a register or memory take the target's canonicity
  from Kraken's `CanonSucc` (`hC.1`, I-1a), as `ret` does in `S_xmss`. The model faults on a
  non-canonical target and Kraken steps, so that case has nothing to prove.
- *`bswap`.* The model rebuilds the value with `logapp`/`logtail_int` over `toNatInt`
  (`Out/Bit.lean:770`). `bswap64_val` and `bswap32_val` equate this with Kraken's byte
  concatenation. The 32-bit form writes the result zero-extended in both.
- *Not done (budget): `bt`* (4 forms: r64/r32 base × register/immediate offset). It agrees with
  the CPU and Kraken on all 5 hardware vectors. CF is the selected bit, ZF is kept, and PF AF SF
  OF are undefined in both. No later stage of §5.1 takes it: it is left out of this campaign and
  recorded in the §1.7 residue under D-P. Taking it up is a follow-up of E4 in
  `Sim/Forms/ExtMisc/` (four forms; the `bswap` register pattern plus CF and the undefined flags).
  *Update (E11).* Stage E11 proved the four `bt` forms as `S_bt`, in its own files
  (`Sim/Forms/Bt/`, `Model/Forms/Bt/`), after 19 hardware vectors (`test/hw/bt/`) agreed; `bt`
  is no longer in the residue ("Stage E11 as landed").
- *Excluded: `bts`* (4 forms), finding **I-8** (DESIGN §7). The model computes the new base with
  `changeSlice_int x off 1 1` = `set_slice_int 1 x off 1#1`. That cuts `x` to one bit, so the
  register gets 0 or −1. Three of the four hardware vectors are MODEL WRONG; the fourth agrees by
  coincidence (base all ones). `btr`/`btc` (not planned) use the same code.
- *Measured.* 2,070 lines in 14 new Lean files. Each file takes 0.4-2.8 CPU-s user and at most 1.87 GB
  peak RSS (`/usr/bin/time … lake env lean FILE`).
- *Hardware.* `test/hw/extmisc/` has 54 cases and 54 vectors. `RunCases.lean` takes an optional
  fifth column that writes memory bytes (`Needs.memVals`). The cases cover:
  - `movsx`/`movsxd` at the sign boundary, with nonzero upper bits, REX.B registers, and stack
    and heap sources with and without SIB, from random memory and with 0x7f/0x80,
    0x7fff/0x8000, 0x7fffffff/0x80000000 written into the slot;
  - `cld`/`std`, `nop N` (N = 1, 2, 3, 9, 12, 15), `jmp r64`, `bswap` (r64, r32, REX.B), `bt`
    and `bts`;
  - `jmp [m]` and `call [m]` with a canonical target written into the slot (`*_canon`; `call`
    also pushes the return address, which is compared), and with a target from random memory.

  The results: 47 agree. 4 are KRAKEN WRONG: `jmp [m]` and `call [m]` whose target comes from
  random memory and is non-canonical, so the model and the CPU fault while Kraken steps. This is
  the I-1 class, and the proofs take canonicity from `CanonSucc`. 3 are MODEL WRONG (`bts`,
  I-8). PF AF SF OF are masked for `bt`/`bts` as model-undefined (`run.out`, `cmp.jsonl.gz`).
  Kraken's syntax for `nop n` is `nop N`. An earlier case written `nopl (%rax)` did not parse and
  gave no vector (`run.sh` now shows `RunCases.lean`'s whole stderr, so such errors appear in
  `run.out`).

#### Stage E5 as landed (`S_addr32`)

`KR/Sim/Forms/Addr32.lean` defines `S_addr32` (a `def`) with 18 forms at address size 32 (the
`67` prefix, `Instr.regular .W32 ..`, a base register and an optional index register), followed
by the three `…AW` register variants of §1.4 (`Movzx8RAW`, `Movzx8HAW`, `Movzx16RAW`, see below),
and proves
`instrSim_addr32 : InstrSimFor Enc.enc S_addr32`. The forms are `Lea64A`, `Lea32A`,
`MovLoad64A`, `MovLoad32A`, `MovStore64A`, `MovStore32A`, `MovStore16A`, `MovStore8A`,
`MovMI64A` … `MovMI8A`, `Movzx8MA`, `Movzx16MA`, `XorMI8A`, `CmpMI8A`, `XorRM64A` and `XorMR64A`.
They cover the 22 B-3 predicates of §1.4: each base+disp/base+index pair (`MovLoad`/`MovLoadIdx`,
`MovStore`/`MovStoreIdx`, `XorRM64BD`/`XorRM64BI`, `Lea64BD`/`Lea64BI`) is one predicate with
`ix : Option AddrIndex`. Every form takes an optional index. The address-64 predicates
`MovLoad32`, `MovStore32`, `MovMI64` … `MovMI8` and `XorMR64` take none, so at address size 32
those forms admit more addressing modes than at 64. `S_addr32` is appended to `S_B` and
`instrSim_addr32` to `instrSim_B`. `KR/Ext/Addr32.lean` proves `addr32_le_ext` (by `ext_embed`)
and checks the classifier `addr32B` (`addr32B_sound`) on a 23-instruction program (the last
three are the `…AW` forms at address size 32) and against twelve neighbouring forms (address
size 64 and 16, a `rip` or absent base, a 16-bit `lea` destination, an `ah` store source, `movzx`
to a 64-bit register from memory or a register, `xor` at width 32, `add`).
`KR/Ext/Addr32Witness.lean` is the §2.3 (4) witness. It lays the program out at 0x401000
(`addr32Image_check` by `decide +kernel`), gets `R` by `rTotal`, and applies `headline_ext` to
one Kraken step of `lea rax, [ebx + 8]` from rbx = 2^32 − 4, which gives rax = 4
(`lea_first_step`, `headline_ext_lea_witness`). The encoder is unchanged: `memMod` already
emitted `67`.

- *The address (§3.4 `ea32_eq`).* Read and then proved, as two lemmas. Model side:
  `effaddr_p4_run` (`KR/Model/Lib/Addr32.lean`). At `p4 = true` the model's effective address is
  the 64-bit sum truncated to 32 bits and zero-extended, through `bits_of_int_32_eq`. Kraken side:
  `krAddrIx32_eq` (`KR/Sim/Forms/Addr32/Enc.lean`). Kraken's
  `(AddrExpr.interp ⟨.W32⟩ …).zeroExtend 64` is the address-64 `krAddrIx` truncated the same
  way. Both use the displacement `dispE` that the encoder emits (`dispVal .W32`: v mod 2^32,
  read as signed 32-bit). The substitution changes nothing mod 2^32 (`krAddrIx_dispE`). So the
  address-64 operand lemmas (`operand_ix`) are reused unchanged, followed by `opAt_p4`.
- *Shared library for stage E6.* `KR/Model/Lib/Addr32.lean` has the decode with `adr = 67`
  (`get_prefixes_67_run`, `pre67_run` …, `fde_pre67_modrm_run`, `twobyte67_modrm_run`),
  `select_address_size_67` and `select_segment_register_pf67`. `KR/Sim/Forms/Addr32/Decode.lean`
  has `decode_one32`, `decode_two32` and `opAt_p4`. E6's address-32 string forms have no ModRM.
  They need `select_address_size_67`, the prefix lemmas, and a `krAddrIx32`-style fact for
  `rsi`/`rdi`.
- *Model side reused.* The model runs in `KR/Model/Forms/Addr32/` are the address-64 runs with
  `adr = 67` and `p4 = true`. `alu67_ge_mem_run`/`alu67_eg_mem_run` generalise
  `alu_ge_mem_run`/`alu_eg_mem_run` from `pfOf op 1#4` to any prefix word with `adr = 67`,
  `seg = 0`, and take REX.W as `logbitp_bits 3 rex = true`.
- *The `…AW` register variants (§1.4), added in review round 1.* `KR/Sim/Forms/Addr32/RegAW.lean`
  defines `Movzx8RAW`, `Movzx8HAW` and `Movzx16RAW` (`∃ aw …, i = .regular aw .W32 (.movzx …)`,
  `aw` free) and proves their `InstrSimFor`. These are all of the register-only predicates that
  fixed `aw = .W64`: of the 106 predicates `def X (i : Instr) : Prop` under `KR/Sim/Forms/` at the
  base commit, 23 fix `.regular .W64`. Besides these three, 19 have a memory or address operand
  (the B-3 forms above, three of them `lea`) and one is `CallGot` (rip-relative, which stays at
  address size 64 by D-H); every other register-only predicate already has `aw` free (e.g.
  `AddRR`, `MovRR64`, `CmpRI32`, the `Shift2` forms). The proofs are the address-64 proofs of
  `KR/Sim/Forms/NarrowMem/Movzx.lean` with `aw` generalised; they elaborate unchanged, because
  `Enc.rmMod` ignores `aw` for a register operand and Kraken's effect of these forms does not read
  it. No host-transfer lemma is needed. (The defence of the first round claimed one was; that was
  wrong: E9's `instrSim_transfer` moves a proof across encoders for the same `S`, not across the
  `aw` of an instruction, and the copy cost one 1.2 CPU-s file.) `Movzx8R`, `Movzx8H` and `Movzx16R`
  are unchanged.
- *Measured.* 3,459 lines in 22 new files (round 0); round 1 adds `RegAW.lean` (192 lines,
  1.2 CPU-s, 1.76 GB). Every file takes 0.4-5.6 CPU-s user and at most
  1.90 GB peak RSS (`/usr/bin/time … lake env lean FILE`). That is inside the §5.1 row's
  16-77 s, and above its 1,600-2,200 lines.
- *Hardware.* `test/hw/addr32/` has 37 one-instruction vectors. They cover `lea` with the 32-bit
  sum wrapping at 2^32, nonzero upper base bits that address size 32 discards, and index
  registers with nonzero upper 32 bits or bit 31 set (`lea64_idx_hi`, `lea64_idx_hi2`,
  `lea32_idx_b31`, `load64_idx_hi`). The memory forms run at lockstep3's GOT slot (0x600000, the
  one mapped data region below 2^32; a fifth field `got` in `RunCases.lean`), reached directly,
  through an index, and through a 32-bit wrap (base 0xfffffff0 plus 0x600010). Three vectors
  run the bytes of the `…AW` forms; their AT&T text has no address size, so the instruction
  parsed is the `aw = .W64` one with the same bytes. All 37 agree among the model, Kraken and
  this machine's CPU, with AF masked for `xor` as model-undefined (`run.out`, `cmp.jsonl.gz`).
- *G-enc.* `Gen.lean` has a row set `addr32` (`drive.py WORK addr32 0`): the 18 forms × 16 base
  registers × 4 displacements (0, −8, 0x12345678, 0xfffffff0) × with and without an index (2304
  rows; scale and operand register rotate independently of the index toggle, so each scale
  1, 2, 4, 8 occurs in 288 indexed rows), then the `…AW` forms at address size 32 for every
  destination and source (576 rows). 2848 of the 2880 agree with GNU as and LLVM MC under the
  default hint in all six (assembler, printer) variants; the other 32 (`movzx r8d..r15d,
  ah..bh`) are rejected by the encoder and both assemblers (`test/genc/results-addr32.txt`).
  The "parser-image" count there is 2304: the AT&T text of an `…AW` row names no address size,
  so it parses to the `aw = .W64` instruction, and those 576 rows are outside the parser image
  (the same limit as the hardware vectors). The seeded sets are unchanged: the cases.json hashes
  of seeds 1 and 2 are those in `test/genc/README.md`.

#### Stage E6 as landed (`S_string`)

`KR/Sim/Forms/Rep.lean` defines `S_string := Movs ∨ Stos` (a `def`), where
`Movs i := ∃ aw w rep, (aw = .W64 ∨ aw = .W32) ∧ i = .regular aw w (.movs rep)` and `Stos` is the
same with `.stos`: `movs` and `stos`, with and without `rep`, at widths 8-64 and address sizes 64
and 32, the 32 B-1 forms of §1.4. It proves `instrSim_string : InstrSimFor Enc.enc S_string`
(`instrSim_or instrSim_movs instrSim_stos`). `S_string` is appended to `S_B` and
`instrSim_string` to `instrSim_B`. `KR/Ext/Rep.lean` proves `string_le_ext` (by `ext_embed`) and
checks the classifier `stringB` (`stringB_sound`) on a 32-instruction program with every form
(`stringProg`, `rep movsb` first) and against six neighbours (address size 16 and 8, `mov`).
`KR/Ext/RepWitness.lean` is the §2.3 (4) witness: it lays the program out at 0x401000
(`stringImage_check` by `decide +kernel`), gets `R` by `rTotal` from a start state with the
four data bytes `11 22 00 00` at 0x600000 (`repMem_codeDisjoint`), and applies `headline_ext` to
one Kraken step of `rep movsb` with rsi = 0x600000, rdi = 0x600002, rcx = 2
(`repMovsb_first_step`, `headline_ext_repMovsb_witness`): two bytes copied, rcx = 0, at
directive 1. The encoder is unchanged.

- *Files.* The design's directories (`Sim/Forms/String/`, `KR/Model/Lib/String.lean`,
  `KR/Sim/Lib/String.lean`) became `KR/Model/Forms/Rep/` (`Decode`, `Arith`, `Mem`, `Movs`) and
  `KR/Sim/Forms/Rep/` (`Enc`, `Kraken`, `Iter`, `Loop`, `Sim`, `Classify`, `Sound`); the
  string library is used only by this batch.
- *Model side* (`KR/Model/Forms/Rep/Movs.lean`). `movs_run` and `stos_run` are one
  `x86_movs`/`x86_stos` iteration for any width `n ∈ {1, 2, 4, 8}`, address size `a ∈ {4, 8}`,
  `rep` and DF: the store, the pointers stepped by `ptrStep a`, and under `rep` the count
  stepped down and rip unchanged, otherwise rip := next. `movs_rep0_run` and `stos_rep0_run` are
  the step at count zero: only rip moves. `KR/Model/Forms/Rep/Decode.lean` decodes any legacy
  prefix list of `66`, `67`, `F3` (in any order, up to three) followed by an optional REX.W and
  `A4`/`A5`/`AA`/`AB` (`str_fetch`).
- *Kraken side* (`KR/Sim/Forms/Rep/Kraken.lean`). `stringPtr_eq`, `stepString_eq` and
  `count_eq` restate Kraken's address-size reads and writes as `ptrOf`/`ptrStep`. `movsStep` and
  `stosStep` are one iteration of `Operation.interp`'s step.
- *One iteration* (`KR/Sim/Forms/Rep/Iter.lean`). `movs_iter`/`stos_iter`: from `R` at the
  instruction's pc and a nonzero count under `rep`, one iteration on both sides ends in `R` at
  the same pc with the count register stepped down (under `rep`), or at the next pc (without
  `rep`), with `Frame` and `SameDom`. Under `Effects.All` the load and store bytes are in `dmem`
  (`loadW_all`, `storeW_all`), and `MemAgree` gives the model canonical, present bytes (§3.1
  item 3). The decode (`str_decode`) quantifies over the hint's `repFirst`, so both prefix orders
  `66 F3` and `F3 66` are proved.
- *The loop* (`KR/Sim/Forms/Rep/Loop.lean`). `rep_loop` is the induction on the count of §3.1
  item 2: `count` iterations and the count-zero step make `count + 1` model steps
  (`runN_succ_of_one`, `frame_trans`, `sameDom_trans`); `ptr_dec` lowers the count at the
  address size. At address size 32 and count zero Kraken's `repString` is
  `undefined fun clear`; `repString_all` (`KR/Sim/Forms/Rep/Sim.lean`) takes `clear := false`,
  which is what the model does (§3.1 item 5).
- *Measured.* 2,110 lines in 15 new files (1,768 without the §2.3 (6) witness). Every file takes
  0.4-7.0 CPU-s user (`Enc.lean` the most) and at most 2.29 GB peak RSS (`/usr/bin/time … lake env lean FILE`). The §5.1 row
  estimated 3,500-5,000 lines and 35-175 s; one parametric iteration lemma per operation (§3.1,
  "Cost risk") covers all widths, address sizes and both values of `rep`.
- *Hardware.* `test/hw/rep/` has 181 vectors (counts 0, 1, 2 and 17, DF 0 and 1, overlapping
  source and destination, address size 32 with nonzero upper pointer bits and a 2^32 wrap).
  `test/hw/RunRep.lean` runs the model `count + 1` steps for a `rep` form, and the runner
  single-steps the CPU until rip leaves the instruction. All 181 agree among the model, Kraken
  and this machine's CPU (`run.out`, `cmp.jsonl.gz`). No model or Kraken defect was found.
- *G-enc.* `Gen.lean` has a row set `string` (`drive.py WORK string 0`): the 32 forms. All agree
  with GNU as under the default hint; with LLVM MC 28 agree under the default hint and 4 under
  another (`rep movsw`/`rep stosw` at both address sizes: LLVM MC emits `f3 66`)
  (`test/genc/results-string.txt`).
- *§2.3 (6), the joint witness* (`KR/Ext/RepJointWitness.lean`; EL, E2 and E4 have landed).
  `headline_ext_step1X_joint` gives every premise of `headline_ext_step1X` on EL's `witnessProg`
  (`push rbx; mul rbx; rep movsb; pop rbx; jmp rax`, laid out at 0x401000): `ProgIn S_ext` from
  the classifiers of the four batches (`jointB`), `Encodable` and the layout by `decide +kernel`,
  `StackDisciplineX` (`stackDisciplineX_witness`) and `stackCheck = false`, the canonical
  postcondition, `DomMargin` and `StackNear` (rsp = 0x600018 inside the 32 mapped bytes at
  0x600000), `R` by `rTotal`, and `joint_run`, an `Eventually (step1 Host.exe)` run through all
  five instructions (`rep movsb` with count 2) that jumps back to 0x401000 with rsp restored and
  `11 22` copied. It then applies `headline_ext_step1X` (a model run of at least one step).
  `headline_ext_retX_joint` gives the premises of `headline_ext_retX` on `mul rbx; ret` with the
  return address 0x401000 at rsp (`mulRet_run`) and applies it, again with a model run of at
  least one step. Its post is weak: with rax = 0x401000 and rbx = 1 the start state already has
  the post's pc and rax, so only the rsp conjunct (8 above) separates the post from the start.
- *Not tested.* As in E1-E5: no `test/lockstep3` directed cells for the new forms, no rep cells
  that check the `count + 1` model steps, and no lockstep3 Kraken-side or model-side mutation
  self-test for the family (§6 lockstep3; `test/lockstep3` is outside the stage's files). The
  hardware vectors run only the default-hint encoding (`66 F3`); the `F3 66` order is proved and
  checked against LLVM MC (G-enc) but not run on the CPU. The `test/hw` mutation self-test on the
  181 rep vectors catches every applicable mutation: `hw.py compare --mutate flag` 181/181,
  `store` 117/117 (64 vectors store nothing), `rip` 181/181.

#### Stage E7 as landed (`S_rot816`)

`KR/Sim/Forms/Rot816.lean` defines `S_rot816` (a `def`) with the 8 forms of B-2, option (i) of
§3.3: `RolI8`, `RorI8`, `RclI8`, `RcrI8`, `RolI16`, `RorI16`, `RclI16`, `RcrI16`, each
`∃ aw d c, i = .regular aw .Ww (.op (.reg (.low d .Ww)) (.imm8 (.int64 c))) ∧ rotCount c ≤ b`
with `rotCount c = (c.toBitVec.take 8).toNat &&& 0x1f` (Kraken's masked count, by
`interpMasked_int64`) and `b` = 8, 8, 9, 9, 16, 16, 17, 17. There is no `%cl` form. It proves
`instrSim_rot816 : InstrSimFor Enc.enc S_rot816`. The model runs (group 2 with opcodes
`C0`/`D0` and `66 C1`/`66 D1`, any digit) and the specs per count class (0, 1, 2..b) are in
`KR/Model/Forms/Rot816/`; the Kraken effects, the encoder's 16-bit bytes (`enc_shift16_imm`),
the decode, the simulations and the per-form proofs are in `KR/Sim/Forms/Rot816/`, with the
classifier `rot816B` (which checks the count bound) and `rot816B_sound`. `KR/Ext/Rot816.lean`
proves `rot816_le_ext` (by `ext_embed`), checks the classifier on an 8-instruction program (counts
1, 2, 3 and the bound of `rol`/`rcl`; `ror`/`rcr` only below theirs) and its rejection of 14
neighbours (each form's smallest excluded count, a literal 0x2a, `%cl`, memory, 32 bits).
`KR/Ext/Rot816Witness.lean` is the §2.3 (4) witness: the program at 0x401000 (`rot816Image.check` by
`decide +kernel`; the 29 bytes also equal GNU `as` output), `R` by `rTotal`, and `headline_ext`
applied to one Kraken step of `rcr bl, 2` (rbx's upper 56 bits kept) and one of `ror r10w, 3`
(`headline_ext_rcr8_witness`, `headline_ext_ror16_witness`). The encoder is unchanged (`shiftOp`
already emitted the forms; G-enc's generator already draws rotates at W8/W16). Deviation from §6, as
in E3: no G-enc row, G-enc not run; the substitute is the witness's 29 bytes against GNU `as`. Also
as in E2 and E3: no lockstep3 directed cells or mutation self-test for the family (§6), and the
count restriction is recorded in the docstrings of `S_rot816` and its forms but not in
`doc/evidence` (§2.3).

- *The bound is exact.* `KR/Sim/Forms/Rot816/Excluded.lean`: for each form,
  `*_exact_iff` states that the model's primitive (`rotate_left_bits`/`rotate_right_bits` at
  width 8, 16, or 9, 17 for the CF:x value of `rcl`/`rcr`) equals Kraken's `rotateLeft`/
  `rotateRight` on every operand if and only if `rotCount c ≤ b`; the all-ones operand is the
  counterexample at every excluded masked count (`*_allOnes_ne`, kernel evaluation over 0..31).
  `*_count_test` checks the classifier against `n &&& 31 ≤ b` for all 256 count bytes. Not stated
  in Lean: that the model's whole step at an excluded count reaches the primitive with the
  unreduced count (read in `Out/RotateAndShift.lean`; `test/c2-aluImm/RolI8Finding.lean` has it
  for `rol r8, 9`); the hardware vectors below show it for every form.
- *rcl/rcr, hardware.* I-6 holds for `rcl`/`rcr` as §3.3 predicted by reading: at masked counts
  above 9 (17) the model is wrong on the CPU, and Kraken equals the CPU. No new defect: every
  vector at an admitted count agrees, so no further exclusion was needed.
- *Flags.* OF at counts other than 1 is undefined on both sides (Kraken quantifies it, the model
  draws it). At count 1 the models' OF formulas differ in shape and are proved equal
  (`rotateLeft_one_lsbN`, `rotateRight_one_pen`, `rclK_one_msbN`, `rcrK_one_penN`). At count 0
  nothing changes; the register write is the merge of the low 8 or 16 bits (`mergeLow8`,
  `mergeLow16` = Kraken's `replaceLow`).
- *Measured.* 2,713 lines in 12 new Lean files (mostly generated per op and width; the §5.1 row's
  900-1,300 is exceeded). Every file takes 0.4-3.9 CPU-s user and at most 1.88 GB peak RSS
  (`/usr/bin/time … lake env lean FILE`).
- *Hardware.* `test/hw/rot816/` has 728 one-instruction vectors: the 8 forms at counts 0, 1, 2,
  w-1, w, w+1, w+2 and up to 255 (8 bits: 0, 1, 2, 7, 8, 9, 10, 16, 17, 18, 31, 33, 40, 41, 255;
  16 bits: 0, 1, 2, 15, 16, 17, 18, 19, 31, 33, 48, 49, 50, 255), two operand values (three at
  8 bits, the third with bit 7 set so that `rol r8, 9` differs from the model's `x << 1`), CF 0
  and 1,
  `sil`/`si` and `r9b`/`r9w`, and ZF/SF/OF set. The 448 vectors at admitted counts (`-in`) all
  agree among the model, Kraken and the CPU; of the 280 at excluded counts (`-out`), 247 are
  MODEL WRONG (for each of the 8 forms, each at its smallest excluded count) and 33 agree by
  coincidence of values (`run.out`).

#### Stage E8 as landed (`S_narrow`, partial: register-register and unary forms)

`KR/Sim/Forms/Narrow.lean` defines `S_narrow` (a `def`) as two families: `NarrowRR o w`
(`op r, r` for `o` in `add or and sub xor cmp test`) and `NarrowUn u w` (`inc dec not neg r`), at
`w` = W8 or W16, every register of the width (`al`..`r15b`, `ah ch dh bh`, `ax`..`r15w`) and
every address-size tag. It proves `instrSim_narrow : InstrSimFor Enc.enc S_narrow` from two
generic theorems, `instrSim_rr` (14 forms, `KR/Sim/Forms/Narrow/RR.lean`) and `instrSim_un`
(8 forms, `KR/Sim/Forms/Narrow/Unary.lean`). That is the 14 r,r cells of A-12 and all 8 cells of
A-13. Of the existing predicates only `Inc8` (`inc` on a low byte register) overlaps: `S_narrow`
contains it and adds `inc ah`..`inc bh` (harmless in a disjunction). `S_narrow` has no
register-immediate member, so it does not overlap `TestRI8`/`AndRI8`. The model runs are in
`KR/Model/Forms/Narrow/`. `KR/Ext/Narrow.lean` proves `narrow_le_ext` (by `ext_embed`) and
checks the classifier `narrowB` on a 22-instruction program, one instruction per (operation,
width) form, and against eight neighbouring forms.
`KR/Ext/NarrowWitness.lean` is the §2.3 (4) witness: the program at 0x401000
(`narrowImage.check` by `decide +kernel`, so the encoder accepts every form; the 63 bytes equal
GNU `as` output), and `headline_ext` applied to one Kraken step of `add ah, bl` and one of `neg ax`
(`headline_ext_addAh_witness`, `headline_ext_negAx_witness`). The encoder is unchanged.

- *Residue, not done: the 12 r,imm cells of A-12* (`op r8/r16, imm` for the seven operations,
  minus `TestRI8`/`AndRI8`). E8 therefore delivers 21 of the 33 new forms of its table row. The
  r,imm cells need the E-I and accumulator handlers at sizes 1 and 2, a two-byte immediate read,
  and the `83 /k ib` sign extension at W16; they are left for a follow-up stage, to be scheduled
  by the coordinator. No groundwork for them is in the repository.
  *Update (E11).* Stage E11 proved all 14 r,imm cells (the 12 above and `TestRI8`/`AndRI8`
  again, which overlap harmlessly) as `S_narrowRI` ("Stage E11 as landed"), so A-12 is complete.
- *Registers.* `NCorr` (`KR/Sim/Forms/Narrow/Regs.lean`) relates the model's `rgfi_size` read and
  `write_rgfi_size` write at sizes 1 and 2 to Kraken's `Reg64s.get`/`set` for a low byte, a high
  byte (no REX: index 4-7 means `ah`..`bh`, `write_rgfi_size1_high_run`) and a 16-bit register.
  The encoder emits no REX byte for a high-byte operand and an empty REX (`40`) for
  `spl bpl sil dil`; `ncorr_enc` derives the right case from the encoder's REX bits.
- *Flags.* AF of `and or xor test` is `undefined` in Kraken; the simulation picks the model's
  `undef_flg` draw for it. `inc`/`dec` keep CF; `neg` sets CF = (src ≠ 0); `not` writes no flag.
  No form was excluded.
- *Measured.* 2,357 lines in 17 new files; every file 0.4-2.3 CPU-s user and at most 1.88 GB
  peak RSS (`/usr/bin/time … lake env lean FILE`).
- *Hardware.* `test/hw/narrow/` has 44 one-instruction vectors over all 22 forms, with `ah ch dh
  bh` as source and destination, `sil dil bpl` (empty REX), r8-r15, the 0x66 prefix, nonzero bits
  above the operand, carries and borrows out of bit 7/15, signed overflow, AF edges and CF set
  before `inc`/`dec`. All 44 agree among the model, Kraken and this machine's CPU, with AF masked
  as model-undefined for the logic operations (`run.out`, `cmp.jsonl.gz`). Deviation from §6: no
  G-enc row was added and G-enc was not run; its generator already draws these operations at W8
  and W16 with `ah`..`dh` (`test/genc/Gen.lean:54`).
- *Encoder hint.* The hardware vectors use the default hint only, so the alternative G-E
  encodings (`02/03 … 3A/3B`, and `84/85` with the fields exchanged, chosen by `swap := true`)
  are covered by the proof of `enc_bop_rr` (all hints) but by no hardware vector.

#### Stage E9 as landed (encoder `Enc.encX`, transfer lemmas)

D-N stays (a): `KR/Encoder/Core.lean` and `KR/Encoder.lean` are unchanged. The existing files
that changed are the root import list `KrakenRefinement.lean` and `test/headline/Axioms.lean`
(appends only), the G-enc driver files `test/genc/Gen.lean`, `drive.py`, `setup.sh`,
`causes.py`, `README.md` and the scalar cause tables `causes.txt`/`causes-seed2.txt` (one legend
line), and the docs; no other file under `KrakenRefinement/` changed.
- `KR/Encoder/Vex.lean` (imports only `Encoder/Core.lean`, so G-enc can run it): `VexHint`
  (`vex3`), `HintX := Hint × VexHint`, `isVexB` (every `.avx` instruction and `mulx`),
  `encodeAtX`, `encodeX` (`encodeAtX` then the size check, as `encode` is `encodeAt` then the
  size check; it is `encode` when `isVexB i = false`, `encodeX_of_not_isVexB`), so G-enc (which
  calls `encodeAtX`) and `Enc.encX` (which wraps `encodeX`) run the same function. Covered:
  the A-SSE forms of §1.3 (xmm, address size 64 and 32), `vmovups`/`vmovdqu` at xmm and ymm (the
  ymm stores included; I-7 is a matter for `S_C`, not for the encoder), `vpaddd` at xmm and ymm
  (memory only as the second source), `vzeroupper` and `mulx` r32/r64. Registers 16-31 and zmm
  give `none` (EVEX). The scalar hint's `swap` selects the store opcode for register-register
  moves and exchanges the two sources of a register-register `vpaddd` (LLVM MC's choice); E10's
  `vpaddd` proofs must therefore cover both source orders (lane addition commutes).
- `KR/Glue/EncTransfer.lean`: `EncExt` (the §2.4 text), **`instrSim_transfer` proved**, then
  `refinementFor_enc_restrict` (the §2.5 scratch proof, with `progIn_mono` inlined so that the
  file imports only `Glue/Reduction`, `Statement/RTotal`, `Encoder` and `Encoder/Vex`),
  `Enc.encX`, `Enc.IsVex`, `Enc.encExtX` (`down := Prod.fst`, `up h := (h, {})`) and
  `Enc.encX_length`. The transfer proof substitutes a `Host` whose program replaces every
  instruction directive other than the one being simulated by the byte array of its `E'` bytes
  (step 1 of §2.4 replaces only the `V` instructions; replacing all others needs no decision
  procedure for `V` and the same size argument). Addresses, labels and `instrEffect` are equal
  under both hosts; `Encodable E` and `R E` hold under the substituted host for `X.down ∘
  hints`; the code bytes come back through `Frame` (`codeAt_of_frame`: code is outside `dmem`,
  `memKey` is injective on canonical addresses) and `CodeDisjoint` through `SameDom`. Up to the
  end of `instrSim_transfer` the file has 273 lines, 233 of them non-blank (module docstring
  included; `awk 'NR<=273 && NF'`), under the 1,400-line budget. The proof helpers are `private`
  except `codeAt_of_frame`.
- `KR/Ext/EncXScalar.lean`: `instrSim_ext_encX : InstrSimFor Enc.encX (fun i => S_ext i ∧ ¬
  Enc.IsVex i)` and `headline_ext_encX`, the inhabitant of the transfer's hypotheses with the
  concrete encoders. It is the planned `instrSim_extX_scalar` of §2.4 with the side condition
  `hScalar` kept as a conjunct of the set; E10 owes the planned name and statement, by proving
  `∀ i, S_ext i → ¬ Enc.IsVex i` (per batch). A `decide` example in the same file shows that
  `Enc.encX` encodes an `IsVex` instruction (`vmovdqu (%rdi), %ymm0` is `c5 fe 6f 07`), so
  `Encodable Enc.encX` holds for programs `Enc.enc` cannot encode.
- G-enc mode x (`test/genc/README.md`, `doc/evidence/genc.md`): 3000 cases per seed, seeds 1 and
  2, both assemblers, three printers each; every non-agreeing row has a cause, 0 unmapped. The
  `vex3` hint and negative `pshufd` immediates, which the random gate never reaches, are 12 fixed
  rows in `test/genc/x/` (both assemblers, all agree). The scalar mode's cases and output are
  unchanged; its cause tables gain one legend line (`evex`).

#### Stage E10 as landed (`S_extX`, `headline_extX`; partial)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- A-SSE, 4 of the 16 forms (each through both of its encodings, 8 encodings): `movups`,
  `movaps`, `movdqu`, `movdqa` with an xmm destination and an xmm source (`SseMovRR`, `KR/Sim/Forms/Sse/Move.lean`), each through both opcodes the encoder
  can emit (the load opcode, and with the hint's `swap` the store opcode). One generic proof
  (`instrSim_sseMovRow`) is instantiated per mnemonic. The model side
  (`KR/Model/Forms/Sse/`): the `F3` prefix scan, the decode of `[pre] [REX] 0F op ModRM` at
  mod = 11, the legacy exception check (`chk_exc_legacy_run`: CR0.TS = CR0.EM = 0,
  CR4.OSFXSR = 1 under `UserMode64`), dispatch lemmas by `rfl` for the eight opcode/prefix
  pairs, and run lemmas for the six handlers (register type 1: bits 128-511 kept). Kraken's
  `setLegacy` does the same (`replaceLow`), so no form needed a side condition.
- `KR/Model/Lib/Zmm.lean`: `zmmVec_set512`, `getElem_zmmVec`, `changeSlice_low`
  (`changeSlice_bits x 0 m v = x.replaceLow v` at abstract widths) and the 16-byte
  `xmmi_size`/`write_xmmi_size` run lemmas. No concrete 512-bit term is evaluated.
- `KR/Ext/SetX.lean`: `S_C` (the VEX extension point, `False`), `S_extX := S_ext ∨ S_sse ∨ S_C`,
  `ext_le_extX`, and `ext_not_vex : ∀ i, S_ext i → ¬ Enc.IsVex i`, proved once for the whole
  set (not per batch): the tactic `unfold_instr_preds` delta-expands every `KrakenRefinement`
  definition whose type is a telescope ending in `Instr → Prop` (so parameterised families such
  as E8's `NarrowRR (o : BOp) (w : Width)` too), `cases_finite_local` splits locals of
  enumeration or structure type (`o`, `p : BOp × Width`) one at a time, stopping as soon as the
  case closes by computation (`isVexB = false` by `rfl`). It holds as long as every form is `∃ …, i = .regular …`
  whose operation is a closed term once its enumeration parameters are split; a Boolean
  classifier, a `match` on `i`, or an operation over a parameter of recursive or indexed type
  would need its own lemma. Checked against the `S_ext` of stages E5/E8 and E11 as well as
  E10's own.
- `KR/HeadlineExtX.lean`: `instrSim_extX_scalar : InstrSimFor Enc.encX S_ext` (the planned name
  and statement, `instrSim_transfer Enc.encExtX ext_not_vex instrSim_ext`), `instrSim_C`,
  `instrSim_extX`, `headline_extX : RefinementFor Enc.encX S_extX`, and `headline_ext_of_extX`,
  `headline_990_of_extX`, `headline_of_extX` (the `Enc.enc` statements, through
  `refinementFor_enc_restrict`). `KR/Ext/Lift/HeadlineX.lean`: `headline_extX_step1X` (a new
  file rather than an append to `Ext/Lift/Headline.lean`, which would need a new import).
- Witness (§2.3 (5)): `KR/Ext/SseWitness.lean`, the program `add rax, rbx; movaps xmm1, xmm2;
  movdqu xmm3, xmm1; ret` with `ProgIn S_extX` (classifier `extXB`), `Encodable Enc.encX`
  (`KR/Ext/LayoutX.lean`, the layout checker repeated for `encodeX`), `R` by `rTotal`, and a
  three-step `Eventually step1C` run from directive 0 through `add`, `movaps` and `movdqu`
  (`sse_three_steps`), applied through `headline_extX` (`headline_extX_sse_witness`). It has no
  VEX form, since none landed, and no memory operand, so the aligned case of §2.3 (5)
  (`movaps xmm1, [rsi]` with a 16-byte-aligned address) is not shown.
- Hardware: `test/hw/sse/`, 48 cases (the four mnemonics, both opcodes, six register pairs
  including REX.R, REX.B and dst = src), bytes from `Enc.encodeAtX`, run on this machine's CPU
  (AVX-512F) with zmm0-15 seeded and read back (all 512 bits; 256 on a CPU without AVX-512F),
  compared with Kraken's result for the same start state, computed by executing `Instr.interp`
  (`Emit.lean`); `check.py` also asserts that Kraken's result is the restated effect. All 48
  agree; the mutated expectation (bytes 16-31 of the destination cleared) fails on all 48. The
  model is not executed; it agrees with Kraken on these forms by `instrSim_sseMovRR`. Only
  address size 64 is emitted, although `SseMovRR` admits any address size.
- G-enc: no new rows; E9's mode-x rows already cover the four `x r,r` forms
  (`test/genc/results-x.txt`, `movups/movaps/movdqu/movdqa x r,r`).

Not done (budget; *later:* E13b and E14 did the A-SSE forms, E12, E13a and E15 the C forms
except `vpaddd`/`mulx` with a memory source, E15 the I-7 vector, see §5.1): the A-SSE memory forms (`movups`/`movaps`/`movdqu`/`movdqa` with a memory
operand, 8 cells) and `paddd`/`pshufd` (4 cells); all of group C (`vmovups`/`vmovdqu` at xmm and
ymm, `vzeroupper`, `vpaddd`, `mulx`), which needs a model-side VEX decode
(`vex_decode_and_execute`, `vex_0f_execute`, `vex_0f38_execute`) not started here. `S_C` is
`False`; I-7 stays a static exclusion to be applied when C-1 lands (no VEX.256 store in any C
predicate). The ymm support of the general vector pipeline (`runner.c`, `RunCases.lean`,
`HwVec/Emit.lean`) was not added: `test/hw/sse/` runs its own small runner, compared with
Kraken executed (not the model). No lockstep3 directed cells (§6) were added for the SSE forms.
The §2.3 (5) witness lacks the VEX form and the aligned SSE memory form. I-7 is prose only:
with `S_C = False` there is no predicate to exclude it from, and its counterexample is neither a
Lean fact nor a hardware vector yet. Status: E10 is unfinished; the rest (SSE memory forms,
A-15, the model-side VEX decode, group C, the I-7 vector) is a follow-up stage.

#### Stage E11 as landed (`S_narrowRI` and `S_bt`)

`KR/Sim/Forms/NarrowRI.lean` defines `S_narrowRI` (a `def`): `NarrowRI o w`, that is `op r, imm`
for `o` in `add or and sub xor cmp test`, `w` = W8 or W16, every register of the width (`al`..
`r15b`, `ah ch dh bh`, `ax`..`r15w`), every immediate the encoder accepts and every address-size
tag. `instrSim_narrowRI : InstrSimFor Enc.enc S_narrowRI` comes from the generic `instrSim_ri o hw`
(`KR/Sim/Forms/NarrowRI/RI.lean`). That is the 14 r,imm cells of A-12: the 12 E8 left, and
`TestRI8`/`AndRI8` again for low byte registers (harmless in a disjunction; `S_narrowRI` adds
`ah`..`bh` for them). `S_narrowRI` is appended to `S_A` and `instrSim_narrowRI` to `instrSim_A`.
- *Encodings.* `enc_bop_ri` (`KR/Sim/Forms/NarrowRI/Enc.lean`, every hint) shows the encoder
  emits one of three shapes: the accumulator form for `al`/`ax` (`04 0C 24 2C 34 3C A8 ib`,
  `66 05 … 3D iw`, `66 A9 iw`) unless the hint's `noAcc` is set; the general form
  `[66] [REX] 80/81 /d` (`F6`/`F7 /0` for `test`) with the immediate at full width; and at W16,
  for every operation but `test`, `66 [REX] 83 /d ib` when the value is a signed byte or lies in
  `[0xFF80, 0xFFFF]`. The model side is `KR/Model/Forms/NarrowRI/Exec.lean`: the E-I handler at
  operand size 1 or 2 (`nalu_ei_exec_run`), the accumulator handler (`nalu_acc_exec_run`) and
  its dispatch for the 14 accumulator opcodes (`dispatch_accN`), and the 16-bit sign extension
  and truncation of the immediate (`logext16`, `bits_loghead16`). The `83 ib` form at W16 is the
  byte sign-extended to 16 bits, which equals the encoder's value modulo 2^16 for every value
  the encoder admits (`imm_short`).
- *Reuse.* Registers, flags and the final step are stage E8's (`NCorr`, `ncorr_enc`, `bop_spec`,
  `rr_finish`); AF of `and or xor test` is Kraken's `undefined`, instantiated with the model's
  draw. E8's removed groundwork (`immK`, `bop_imm_instrEffect`, the accumulator dispatch) was
  re-created in E11's own files (`KR/Sim/Forms/NarrowRI/Kraken.lean`,
  `KR/Model/Forms/NarrowRI/Exec.lean`); no file of E8 was edited.
- *Ext.* `KR/Ext/NarrowRI.lean` proves `narrowRI_le_ext` (by `ext_embed`) and checks the
  classifier `narrowRIB` on a 15-instruction program (each (operation, width) form once and
  `test al, imm8` for `A8`; every encoding shape occurs, including `66 83` with a value in
  `[0xFF80, 0xFFFF]`) and against seven neighbouring forms. `KR/Ext/NarrowRIWitness.lean` is the
  §2.3 (4) witness: the program at 0x401000 (`narrowRIImage.check` by `decide +kernel`; the 57
  bytes equal GNU `as` output) and `headline_ext` applied to one Kraken step of `add al, 5` from
  rax = 0x1_0000_00FE (`headline_ext_addAl_witness`: rax = 0x1_0000_0003). The encoder is
  unchanged.
- *Hardware.* `test/hw/narrowri/` has 43 one-instruction vectors over all 14 forms and all
  three encoding shapes (accumulator, general, `66 83` with byte values -128, -1, 1 and 127 and
  with the values 0xFF80 and 0xFFF0 from the encoder's positive range),
  with `ah ch dh bh`, `sil dil bpl` (empty REX), r8-r15, nonzero bits above the operand, carries,
  borrows and signed overflow. All 43 agree among the model, Kraken and this machine's CPU, with
  AF masked as model-undefined for the logic operations. No G-enc row was added; the bytes of
  the witness program were compared with GNU `as` by hand (`objdump -d` of the same 15 lines).
- *`bt`, `S_bt`.* `KR/Sim/Forms/Bt.lean` defines `S_bt` (a `def`), the disjunction of `BtRR64`,
  `BtRR32` (`bt r, r`, `[REX] 0F A3 /r`) and `BtRI64`, `BtRI32` (`bt r, imm8`, `[REX] 0F BA /4
  ib`), every base and offset register and every address-size tag; `instrSim_bt` is appended to
  `instrSim_A`. It was run on the CPU before the proof: `test/hw/bt/` has 19 vectors (offsets
  below, at and above the width, the imm8 taken modulo the width, REX.B/REX.R registers), all
  agree with PF AF SF OF masked as undefined, so no finding and no exclusion. The model side
  (`KR/Model/Forms/Bt/Exec.lean`) runs `x86_bt_0f_a3` and `x86_bt_bts_btr_btc_0f_ba` (dispatched
  on reg = 4, `dispatch_BA4`) at operand size 8 and 4: CF := bit `offset mod width` of the base
  (`logbit_zext`, `mod_natCast`), then four `undef_flg` draws for PF AF SF OF; ZF is not
  written, and `btFlags_eq` restates the update as `updFlags` with ZF kept. Kraken's effect is
  unfolded by `Iff.rfl` (`btRR64_instrEffect` …), for every status value; the simulation takes
  the one with the model's four drawn bits, as the `mul` forms do. The encoder's bytes come from
  `enc_rr` (E4) and `enc_rr_imm8` (new, the same with an imm8 tail), the decode from E4's
  `decode_two`. `KR/Ext/Bt.lean` proves `bt_le_ext` (by `ext_embed`) and checks the classifier
  `btB` on a 7-instruction program (every form, with and without REX, imm8 63, 31, 70 and 0) and
  against seven neighbours (`bts` in its four forms, `bt` at W16 and W8). `KR/Ext/BtWitness.lean`
  is the §2.3 (4) witness: the program at 0x401000 (`btImage.check` by `decide +kernel`; the 30
  bytes equal GNU `as` output) and `headline_ext` applied to one Kraken step of `bt rax, rcx`
  from rax = 2, rcx = 65, which sets CF (`headline_ext_btRax_witness`). `bts` stays excluded
  (I-8).
- *Measured.* 1,896 lines in 17 new Lean files (`S_narrowRI` 1,113 in 10, `S_bt` 783 in 7);
  every file under 4 CPU-s user (`/usr/bin/time … lake env lean FILE`; the largest are
  `NarrowRI/Enc.lean`, 2.5 s, and `Bt/Exec.lean`, 3.4 s).

#### Stage E12 as landed (group C, partial: `S_vex`)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- The model-side VEX decode as reusable run lemmas (`KR/Model/Lib/Vex.lean`), stated for an
  abstract prefix record `VexDec` (R, X, B, W, vvvv, L, pp) with `VexDec.Holds d vp` (the
  monadic `vex_get_*` getters return `d`'s fields) and instantiated for the two prefix vectors
  `vp2 b1` (`C5`) and `vp3 b1 b2` (`C4`): `fde_vex_run` (`x86_fetch_decode_execute` to
  `vex_decode_and_execute`), `vex2_decode_run`/`vex3_decode_run` (to `vex_0f_execute`, or for
  `C4` with m-mmmm = 2 to `vex_0f38_execute`) and the no-ModRM forms
  `vex2_decode_plain_run`/`vex3_decode_plain_run`. The `vex_0f_execute` opcode chain is
  dispatched by `simp +decide` over the getter equalities (about 1 s per lemma). No 512-bit
  literal is evaluated. `KR/Sim/Forms/Vex/Decode.lean` composes them from the bytes of
  `Enc.vexPrefix` (`decode_vex`, `decode_vex_plain`), with the field values computed once per
  byte layout by `decide` (`KR/Sim/Forms/Vex/Fields.lean`).
- C-1, 4 of its cells: `vmovups` and `vmovdqu` between xmm registers and between ymm registers
  (`VexMovRR`, `KR/Sim/Forms/Vex/Move.lean`), each through the load opcode (`10`/`6F`) and,
  with the hint's `swap`, the store opcode (`11`/`7F`), and both `C5` and `C4` prefixes (forced
  by a source or destination register above 7 in ModRM.rm, or by the hint's `vex3`). One
  generic proof `instrSim_vmovRow` is instantiated per mnemonic and width. Model handlers:
  `vmov_a_rr_run`/`vmov_b_rr_run` (register types 2/3: bits from 128 or 256 up cleared, as
  Kraken's `setAvx`).
- C-5 `vzeroupper` (`VZeroUpper`, at every `AvxWidth` tag, `KR/Sim/Forms/Vex/Zero.lean`). The
  model's `logand_int` loop is evaluated on natural numbers once and for all (`logand_int_nat`,
  `KR/Model/Forms/Vex/Zero.lean`), so the 16 register writes need no concrete values.
- `S_vex := VexMovRR ∨ VZeroUpper` (`KR/Sim/Forms/Vex.lean`) with classifier `vexB`
  (`vexB_sound`), appended to `S_C` (`False ∨ Sim.Vex.S_vex`) and `Vex.instrSim_vex` appended to
  `instrSim_C`, per the extension protocol. `ext_not_vex` is unchanged and still checks.
- I-7: `Ext.not_extX_ymm_store` (`KR/Ext/VexI7.lean`: no `vmovups`/`vmovdqu` with a memory
  destination at W256 is in `S_extX`, so a later batch that admits one breaks it). On the model
  side (`KR/Model/Forms/Vex/StoreI7.lean`), `store_ignores_upper`: with a memory operand,
  `x86_operand_to_zmm_mem` on a 256-bit value is the same computation as on its low 128 bits, at
  every operand size (the cause of I-7; harmless at size 16); `i7_store_step`, its instance at
  size 32 for the ymm values 2^200 + 5 and 5; `i7_kraken_bytes`, the bytes Kraken's `storeAvx`
  writes for the same two values differ (byte 25). This is not a Lean counterexample to
  `InstrSimFor`: that the handler reaches the step with the full ymm value at size 32, and that
  `wme_size … 32` then writes 16 zero bytes, is by reading (see Not done).
- Witness (§2.3 (5)): `KR/Ext/VexWitness.lean`, the program `add rax, rbx; vmovdqu ymm1, ymm2;
  vzeroupper; ret` (bytes `48 01 d8`, `c5 fe 6f ca`, `c5 f8 77`, `c3`), with `ProgIn S_extX`
  (classifier `extXVB`), `Encodable Enc.encX`, `R` by `rTotal`, a three-step `Eventually step1C`
  run from zmm2 = 2^200 + 7 to zmm1 = 7, applied through `headline_extX`
  (`headline_extX_vex_witness`), and a second run stopped after the move at
  zmm1 = 2^200 + 7 (`vex_two_steps`, `headline_extX_vex_witness_move`): together they observe
  bit 200 moved by the 256-bit move and cleared by `vzeroupper`. `extXVB_cases`
  checks by `decide +kernel` that the classifier accepts the landed forms (including registers
  above 7) and rejects the VEX memory forms, `vpaddd` and `mulx`.

- Hardware: `test/hw/vex/` (`Emit.lean`, `check.py`, `run.sh`, `run.out`) runs every
  `VexMovRR` row (both mnemonics, xmm and ymm, load and store opcode, `C5` and `C4`, six
  register pairs including registers above 7 and dst = src) and `vzeroupper` (`C5`/`C4`, both
  width tags) on the E10 harness `test/hw/sse/sse_hw.c`, which sets and reads back all 512 bits
  of zmm0-15. Of the 100 combinations 82 have distinct bytes (ModRM.rm ≥ 8 forces `C4`, and the
  two `vzeroupper` width tags share their bytes); `Emit.lean` runs each distinct encoding once,
  named by the prefix byte emitted (33 `c5`, 49 `c4`): 82 of 82 agree, CPU (AMD EPYC 9254,
  AVX-512F) against Kraken executed; the self-test against the legacy-SSE expectation differs on
  all 82. The model is not executed
  (it agrees with Kraken by proof).

Not done, with the blocker and a cost estimate each (*later:* E13a, E13b, E14 and E15 did all of
it except `vpaddd`/`mulx` with a memory source, the I-7 counterexample as a Lean model run (E15
has it on hardware) and the model runs through the shared pipeline; §5.1). Costs are in units of
this stage's landed work, "1 row" being about the size of `vmovups`/`vmovdqu` r,r (`Sim/Forms/Vex/Move.lean` plus
its model handler, about 400 lines).
- **16- and 32-byte memory run lemmas (shared blocker).** The model's memory lemmas exist at 1,
  2, 4 and 8 bytes (`rme_size1/2/4/8_run`, `wme_size1/2/4/8_run`); `rme_size`/`wme_size` at 16
  and 32 bytes, related to Kraken's `loadAvx`/`storeAvx`, are needed by every memory form
  below. Cost: about 1 row.
- **C-1 memory forms** (xmm/ymm loads, xmm stores). Also need `decode_vex` for mod ≠ 11 with
  SIB/displacement (the landed decode lemmas cover mod = 11 and no ModRM), composing E9's
  address bridge. Cost: 1 row for the decode, 1 for the forms, after the memory lemmas.
- **Full I-7 counterexample** (a run of `x86_vmovups_vmovupd_vmovdqu_vex_b` with L = 1,
  mod ≠ 11 to the memory it leaves, against `storeAvx`). Needs the C-1 memory decode and
  `wme_size … 32`. Cost: about half a row after those.
- **A-SSE memory forms (8 cells)**, with the `gp_unaligned` argument for `movaps`/`movdqa`
  (the model's alignment check and Kraken's `checkAlign` both pass on an aligned address).
  Legacy decode with memory ModRM exists (E9); needs the 16-byte memory lemmas. Cost: about
  1.5 rows.
- **`vpaddd` (C-3) and `paddd`**: an induction lemma for the model's `simd_add_spec_fuel` (fuel
  1024, recursion on `total_size` with `loghead_int`/`logtail_int`/`logapp`) against Kraken's
  `packedBinOp 32 (+)`, shaped like `logand_int_nat`, then VEX.vvvv as a first source
  (`vpaddd`) and the legacy decode (`paddd`). Cost: about 1 row for the lemma and `vpaddd`,
  half a row for `paddd`.
- **`pshufd`**: `x86_pshufd` (`vendor/x86isa/Out/Pshuf.lean:72`) reads the source through
  `x86_operand_from_modr_m_and_sib_bytes` with `inst_ac? = true`, fetches imm8 with `rme_size 1`
  (an existing lemma), and writes `pshufd src imm` with `write_xmmi_size 16` (E10's accessor);
  `pshufd` must be proved equal to Kraken's shuffle for every imm8, by dword selection. Cost:
  about 1 row.
- **`mulx` (C-4)**: map `0F38` is reached by `vex3_decode_run`; needs the model's GPR handler
  (two writes, the hi = lo case, W selecting 32/64 bits) against Kraken's. Cost: about 1 row.
- **§2.3 (5) with an aligned SSE memory form**: after the A-SSE memory forms; then a small
  witness edit.
- **Hardware, model executed, and the I-7 vector**: ymm state in `runner.c`, `RunCases.lean`
  and `HwVec/Emit.lean` so the model runs on vector vectors, plus a memory read-back for the
  I-7 store cell. Cost: about 1 row. The encoder is unchanged, so there are no new G-enc rows.

Order: the task put the C memory forms before `vzeroupper` and the witness. They were taken in
the other order because the memory forms need the two missing pieces above (memory ModRM under
VEX, 16/32-byte memory lemmas), while `vzeroupper` and the witness reuse the register decode
that had just landed.

#### Stage E13a as landed (group C, partial: `S_vexPadd`, `S_mulx`)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- `KR/Model/Lib/Simd.lean` (shared with E13b): the model's `simd_add_spec_fuel` at 32-bit lanes
  evaluated on natural numbers by induction on the lane count (`simd_add_spec_fuel_32`, against
  `addLanes`), Kraken's `packedBinOp 32 (· + ·)` at width `32*k` read the same way
  (`packedAdd_toNat`), and their composition `simd_add_spec_packed`:
  `simd_add_spec B 32 a.toNat b.toNat = pure (packedBinOp 32 (·+·) a b).toNat` for `B = 32*k`,
  `k < 1024` (the fuel). The 128-bit instance (`k := 4`) is the one `paddd` needs. No concrete
  wide value is evaluated.
- C-3, 2 of its cells: `vpaddd` with three xmm registers and with three ymm registers
  (`VexPaddRR`, `KR/Sim/Forms/Vex/Padd.lean`), both source orders the encoder emits (the hint's
  `swap` exchanges VEX.vvvv and ModRM.rm; `packedAdd_comm`) and both prefixes. Model:
  `dispatch_vpaddd` and `vpaddd_rr_run` (`KR/Model/Forms/Vex/Padd.lean`; the first source is read
  from `vex_vvvv_reg_index`, `vvvv_index` inverts the encoder's complement). Batch `S_vexPadd`
  (`KR/Sim/Forms/VexPadd.lean`, classifier `vexPaddB`).
- C-4, 2 of its cells: `mulx` with a register source at 64 and 32 bits (`MulxRR`,
  `KR/Sim/Forms/Vex/Mulx.lean`), every register triple including `hi = lo` (both sides write
  `lo` first, then `hi`), any address size. Model: `chk_exc_type13_run` (the TYPE-13 check only
  reads the feature list), `dispatch_mulx` (through `vex_0f38_execute`, after its
  `ext_vex_0f38_execute` hook), `mulx64_run`/`mulx32_run` (`KR/Model/Forms/Vex/Mulx.lean`); the
  post-state goes through the two-register lemma `sim_gpr2_rip`. Batch `S_mulx`
  (`KR/Sim/Forms/VexMulx.lean`, classifier `mulxB`).
- `S_C` is now `False ∨ Sim.Vex.S_vex i ∨ Sim.Vex.S_vexPadd i ∨ Sim.Vex.S_mulx i`, and
  `instrSim_C` gained `Vex.instrSim_vexPadd` and `Vex.instrSim_mulx`. The proofs of E12's
  `not_extX_ymm_store` (`KR/Ext/VexI7.lean`) and `extXVB_sound` (`KR/Ext/VexWitness.lean`) named
  `S_C`'s disjuncts by position and broke when it grew; they were rewritten (statements
  unchanged) so a further append does not break them. `not_extX_ymm_store` still holds: no new
  predicate admits a memory operand.
- `KR/Ext/VexCWitness.lean`: classifier `extXCB = extXVB || vexPaddB || mulxB` (`extXCB_sound`),
  `extXCB_cases` (by `decide +kernel`: accepts both `vpaddd` widths, `mulx` at 64 and 32 bits with
  `hi = lo` and `src = rdx`; rejects the VEX memory loads and stores, `vpaddd` and `mulx` with a
  memory source and `mulx` at 16 bits), and the program `vpaddd ymm1, ymm2, ymm3;
  vpaddd xmm9, xmm10, xmm11; mulx r8, rax, rcx; mulx r9d, r10d, r11d; ret` with
  `ProgIn S_extX` and `Encodable Enc.encX` (bytes `c5 ed fe cb`, `c4 41 29 fe cb`,
  `c4 62 fb f6 c1`, `c4 42 2b f6 cb`, `c3`). No Kraken run is stepped through on it.
- Hardware (`test/hw/vex/`, AMD EPYC 9254): `run_padd.sh` (`EmitPadd.lean`, `check_padd.py`, the
  E10 runner `sse_hw.c`), 56 distinct encodings of `vpaddd` (xmm and ymm, nine register triples
  with registers above 7 in each field and repeated registers, both source orders, `C5`/`C4`),
  all 512 bits of zmm0-15: 56 agree, CPU against Kraken executed and Kraken against the lane-wise
  sum restated in Python; the self-test (destination's upper bytes kept) differs on all 56.
  `run_mulx.sh` (`EmitMulx.lean`, `check_mulx.py`, a new runner `vex_gpr_hw.c` that seeds and
  reads back the 15 GPRs other than `rsp`), 140 cases (both widths, ten register triples
  including `hi = lo`, `src = rdx` and registers above 7, seven operand pairs at the edges):
  140 agree, CPU against Kraken executed and against the product restated in Python; the
  self-test (halves exchanged) differs on 94 and agrees on the 46 where exchanging changes
  nothing (`hi = lo`, or equal halves). The x86isa model is executed on the same bytes and start
  registers by `ModelPadd.lean` and `ModelMulx.lean` (lockstep3's `buildσ` and `runModel`, one
  step, trivial choice source; run by the two scripts): 56 and 140 agree with Kraken's executed
  result in every compared register (zmm0-15, or the 15 GPRs other than `rsp`, which must stay
  unchanged), with rflags unchanged and rip at the next instruction; their self-test (expect the
  start registers) differs on all 56 and all 140. Cells of `MulxRR` with no vector, resting on the
  proof alone: `rsp` as `hi`, `lo` or `src` (`vex_gpr_hw.c` does not seed or read `rsp`), and any
  address size other than 64 (`Enc.encodeAtX` emits the same five bytes for address sizes 64,
  32, 16 and 8 on a register form, so the CPU cannot see the field; Kraken's and the model's
  results at those sizes are covered by `instrSim_mulxRR` only).
- The encoder is unchanged, so there are no new G-enc rows. No new model defect was found.

Not done, with the blocker and a cost estimate each (units as in "Stage E12 as landed"; *later:*
E15 did the C-1 memory forms, the rest stays open, §5.1):
- **C-1 memory forms** (`vmovups`/`vmovdqu` xmm and ymm loads, xmm stores; 6 cells). Needs (a)
  `rme_size`/`wme_size` run lemmas at 16 and 32 bytes (`rml128`/`rml256`/`wml128` reduce to `rb`/`wb`
  under `app_view`, as `rml64_run` does; about half a row), (b) Kraken's 16/32-byte loads and
  stores against `MemAgree` (`MemAgree.storeN`, `R.of_storeN` and `sim_storeN_rip` are stated for
  `n ≤ 8`; about half a row), (c) `decode_vex` for ModRM mod ≠ 11 with SIB and displacement,
  composing E9's `OpAt`/`operand_ix` with the VEX prefix bytes and an `AShape`-style encoder lemma
  for `Enc.vexPrefix` (about 1 row), (d) the forms (about 1 row). Not started: the budget went to
  C-3 and C-4, which needed none of (a)-(c). ymm stores stay excluded (I-7) whatever lands.
- `vpaddd`/`mulx` with a memory source: after (a)-(c).
- A Kraken run through the new forms applied to `headline_extX` (as `vex_three_steps`): about
  half a row.
- The model on these vectors through the shared hardware pipeline (`runner.c`, `RunCases.lean`,
  `HwVec/Emit.lean`: the model under four choice sources and its undefined bits, ymm state): as
  in E12. `ModelPadd.lean`/`ModelMulx.lean` already run the model one step under the trivial
  choice source on the same cases (above).

#### Stage E13b as landed (A-SSE memory moves; partial)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- `S_sse := SseMovRR ∨ SseMovLoad ∨ SseMovStore` (`KR/Sim/Forms/Sse.lean`), `instrSim_sse` by
  `instrSim_or`, and the classifier `sseB`/`sseB_sound` extended to the new forms. `S_extX`,
  `headline_extX` and their statements are unchanged; `S_sse` only grows (every E10 form is the
  first disjunct).
- `SseMovLoad`/`SseMovStore` (`KR/Sim/Forms/Sse/MoveMem.lean`): `movups`, `movaps`, `movdqu`,
  `movdqa` with an xmm register and a memory operand `[b + ix + e]` (any base register, optional
  index with any scale, any displacement), address size 64, in both directions (load opcodes
  `10`/`28`/`F3 6F`/`66 6F`, store opcodes `11`/`29`/`F3 7F`/`66 7F`). One generic proof per
  direction (`instrSim_sseLoadRow`, `instrSim_sseStoreRow`), instantiated per mnemonic. Not in
  the predicates: rip-relative and base-less operands and address size 32 (see Not done).
- Model side: `rme_size16_run`/`wme_size16_run` (`KR/Model/Forms/Sse/Mem.lean`, the 16-byte
  paths of `rme_size`/`wme_size` under `UserMode64`, no alignment hypothesis) and the four load
  and four store handlers on a memory operand (`sse_load_mem_run`, `sse_store_mem_run`,
  `KR/Model/Forms/Sse/MoveMem.lean`). Decode with a ModRM memory operand, SIB and displacement:
  `decode_sse_m` (`KR/Sim/Forms/Sse/DecodeMem.lean`), reusing the narrow-memory address bridge
  (`operand_ix`). Kraken side: `loadAvx_all`, `storeAvx_all`, `loadAvx_intro`, `storeAvx_intro`,
  the 16-byte
  `MemAgree`/`R` store lemmas and `sim_store16_rip` (`KR/Sim/Forms/Sse/Mem.lean`).
- Alignment: for `movaps`/`movdqa` Kraken checks 16-byte alignment (`checkAlign := true`); an
  unaligned access is `gp_unaligned`, `False` under `Effects.All`, so the simulation is proved for
  every address and the aligned case is the only one with content. The model does not check
  (I-9, below); no exclusion is needed.
- I-9 (`issues/9-model-sse-align/README.md`, DESIGN §7): the model runs a misaligned
  `movaps`/`movdqa` where the CPU raises #GP. The behaviour was already read in the plan (§1.3
  row A-14: "M checks only when AC is set ... and R pins AC = 0"); E13b adds the hardware
  confirmation and the issue record. No static exclusion (the refinement is not falsified);
  recorded as a fidelity gap of the model.
- Witness (§2.3 (5)): `KR/Ext/SseMemWitness.lean`, the program `add rax, rbx; vmovdqu ymm1, ymm2;
  movaps xmm3, [rsi]; movdqa [rsi], xmm1; ret` (bytes `48 01 d8`, `c5 fe 6f ca`, `0f 28 1e`,
  `66 0f 7f 0e`, `c3`), with
  `ProgIn S_extX` (classifier `extXVB`) and `Encodable Enc.encX` by `decide +kernel`, `R` by
  `rTotal` for a start state with sixteen data bytes at the 16-byte aligned address 0x600000
  (`startMem16_R`), a four-step `Eventually step1C` run (`mem_four_steps`: rax = 7,
  zmm1 = 2^200 + 7, xmm3 = the loaded bytes, the 16 data bytes replaced by xmm1's low 16 bytes;
  the load and the store steps go through `loadAvx_intro`/`storeAvx_intro`, so neither Kraken
  step is `False`) applied through `headline_extX`
  (`headline_extX_mem_witness`). `extXVB_mem_cases` checks that the classifier accepts the
  eight memory forms (with index, scale, negative displacement, registers above 7) and rejects
  address size 32, a rip-relative operand, a base-less operand, `paddd` and `pshufd`.
- Changed outside this stage's files, because the old proof or test pinned the E10 shape of
  `S_sse`: the proof (not the statement) of `Ext.not_extX_ymm_store` (`KR/Ext/VexI7.lean`; now
  `rintro (h | h | h)` and, for `S_sse` and `S_C`, `unfold_instr_preds; simp`, which names no
  batch, so later batches of either set need no edit there unless they admit a VEX.256 store; at
  the merge with E13a take this version of the line), and the list of `Ext.extXB_rejects`
  (`KR/Ext/SseWitness.lean`), whose two memory-form entries are now in `S_extX`; they are
  replaced by a rip-relative load and an address-size-32 store, still outside.
- Encoder: unchanged (`Enc.sseMove` already emitted the memory forms), so no G-enc rows.
- Hardware: `test/hw/sse/mem/` (`EmitMem.lean`, `sse_mem_hw.c`, `check_mem.py`, `run_mem.sh`,
  `run_mem.out`): 384 cases (4 mnemonics × load/store × xmm3/xmm9 × `[rsi]`, `[rdi - 8]`,
  `[r12 + rcx*8 + 0x10]`, `[rbp]`, `[r13]` (forced disp8), `[rsp + 0x10]` (forced SIB),
  `[rdi + rcx*1 - 10]`, `[rdx + 0x1000]` (disp32) × offsets 0, 4, 8 from a 64-byte aligned
  buffer), each run on the CPU
  (AMD EPYC 9254, AVX-512F; all of zmm0-15 and the 64 buffer bytes read back), in Kraken
  (`Instr.interp` executed) and in the model (`runModel 1` from lockstep3's `buildσ`). 256 agree
  on all three; the 128 misaligned `movaps`/`movdqa` cases are CPU #GP (SIGSEGV, si_code 128),
  Kraken `gp_unaligned`, model completes (I-9). The self-test (load expectation with bytes 16-63
  cleared, store expectation with the store dropped) fails on all 256 successful cases.
- The docstring of `KR/Ext/SetX.lean` was stale after E13b (and after E13a for `S_C`); this stage
  could not edit that file. The final pass rewrote it (module docstring only).

Not done, with the blocker and a cost estimate each ("1 row" as in E12, about 400 lines; *later:*
E14 did `paddd`/`pshufd`; the operand modes stay open, §5.1):
- **`paddd` and `pshufd`** (r,r and r,m). Blocker: budget. Needed: the model's
  `simd_add_spec_fuel` at 128 bits / 32-bit lanes against Kraken's `packedBinOp 32 (+)` (stage
  E13a has such a lemma in its worktree, `Model/Lib/Simd.lean`, not in this stage's base), the
  handler runs (`xmmi_size`, `x86_operand_from_modr_m_and_sib_bytes` at register type 1, for
  `pshufd` the immediate read by `rme_size 1` at rip and the model's `pshufd`), dispatch for
  `66 0F FE`/`66 0F 70`, a decode with an immediate after the ModRM operand, and the Sim rows.
  Cost: about 1.5 rows for `paddd` (after the lane lemma) and 2 rows for `pshufd`.
- **Rip-relative, base-less and address-size-32 SSE memory operands.** The predicates stop at
  `⟨some (.reg b), ix, e⟩` at address size 64, as the narrow memory forms did. Needed: the
  rip-relative and addr32 bridges (E5's `Addr32`, `RipRelAt`) composed with `decode_sse_m`.
  Cost: about 1 row.

#### Stage E14 as landed (A-SSE `paddd`, `pshufd`, A-15)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- `S_sse := SseMovRR ∨ SseMovLoad ∨ SseMovStore ∨ SseArithRR ∨ SseArithM`
  (`KR/Sim/Forms/Sse.lean`); `instrSim_sse` by `instrSim_or`; `sseB` gains four cases and
  `sseB_sound` re-nests its store cases (`.inr (.inr (.inl …))`) and covers the new ones. `S_extX`,
  `headline_extX` and their statements are unchanged; `S_sse` only grows (the E13b disjunct
  `SseMovStore` is now the left of a new `∨`).
- `SseArithRR` (`KR/Sim/Forms/Sse/Arith.lean`): `paddd xmm a, xmm b` (`66 0F FE /r`) and
  `pshufd xmm a, xmm b, e` (`66 0F 70 /r ib`), any address-size tag (the register forms ignore
  it), any xmm0-15, any immediate expression the encoder admits (`Enc.imm8`: `inSU 8`); the
  immediate seen by Kraken (`immByte k e`, the low 8 bits of `e` at the instruction's range) is
  shown equal to the byte the encoder emitted.
- `SseArithM` (`KR/Sim/Forms/Sse/ArithMem.lean`): the same two mnemonics with a memory source
  `[b + ix + e]` (base register, optional index with any scale, any displacement), address size
  64, as E13b's loads. Not in the predicates: rip-relative, base-less, address size 32.
- Model side (`KR/Model/Forms/Sse/Arith.lean`, `ArithMem.lean`): `pshufd_eq` (the model's
  `pshufd` equals Kraken's `shuffleDwords` on the low 8 bits of the immediate, for every source
  and immediate; the model takes the immediate as `ib` from `rme_size 1` at rip after the
  operand, Kraken as `(e.interp …).toBitVec.take 8`); `paddd_rr_run`, `pshufd_rr_run`,
  `paddd_mem_run`, `pshufd_mem_run`; the `paddd` lane step reuses E13a's `simd_add_spec_packed`
  (`KR/Model/Lib/Simd.lean`, unchanged) at `B = 128`, `k = 4`; `effective_addr_imm` (the count of
  immediate bytes passed to `x86_effective_addr` matters only for mod 0 / r/m 5, rip-relative,
  which the predicates exclude); dispatch lemmas `dispatch_66_FE`, `dispatch_66_70` by `rfl`.
- Alignment: Kraken reads both sources with `checkAlign := true`; misaligned is `gp_unaligned`,
  `False`. The model does not check (I-9, addendum in `issues/9-model-sse-align/README.md`); no
  exclusion.
- Witness (§2.3 (5)): `KR/Ext/SseArithWitness.lean`, the program `add rax, rbx; paddd xmm1,
  xmm2; pshufd xmm3, xmm1, 0x1b; ret` (bytes `48 01 d8`, `66 0f fe ca`, `66 0f 70 d9 1b`, `c3`),
  `ProgIn S_extX` and `Encodable Enc.encX` by `decide +kernel`, a three-step `step1C` run with
  a lane carry-out (`0xffffffff + 2`) and bits above 128 preserved (`arith_three_steps`), through
  `headline_extX` (`headline_extX_arith_witness`). `arithCases` checks that the classifier accepts
  the register forms and base-register memory forms (index, scale, negative and 32-bit
  displacements, `rsp`/`rbp`/`r13` bases, registers above 7, a non-literal immediate) and rejects
  rip-relative, base-less, address-size-32 memory sources and ymm `paddd`.
- Changed outside this stage's new files, because they pinned the E13b shape: the lists of
  `Ext.extXB_rejects` (`KR/Ext/SseWitness.lean`) and `Ext.extXVB_mem_cases`
  (`KR/Ext/SseMemWitness.lean`), whose `paddd`/`pshufd` register entries are now in `S_extX`; they
  are replaced by a rip-relative `paddd` and an address-size-32 `pshufd`, still outside.
  `KR/Ext/VexI7.lean` needed no edit. `test/headline/Axioms.lean` gains one import line (in the
  import block) and appended checks.
- Encoder: unchanged (`Enc.avxForms` already emitted `66 0F FE` and `66 0F 70 ib`; the G-enc
  tables already contain both), so no G-enc rows.
- Hardware: `test/hw/sse/arith/` (CPU AMD EPYC 9254). Register forms (`run_arith.sh`,
  `run_arith.out`): 104 cases (8 register pairs including xmm8-15 and equal registers × `paddd`
  and 12 `pshufd` immediates, two of them written as negative values), CPU = Kraken on all 104,
  model = Kraken on all 104 (zmm0-15, rip and rflags); self-tests fail on 104/104 (CPU) and
  102/104 (model; the 2 survivors are `pshufd` 0xe4 with equal registers, a
  no-op). Memory forms (`run_arith_mem.sh`, `run_arith_mem.out`, runner `test/hw/sse/mem/
  sse_mem_hw.c`): 144 cases (`paddd`, `pshufd` 0x1b, 0x39 × xmm3, xmm9 × E13b's eight addressing
  forms × offsets 0, 4, 8); 48 aligned agree on all three (zmm0-15 and the buffer; the model's
  result counts only if its rip is past the instruction and its rflags are unchanged, a check
  that fails on all 144 when the expected rip is moved by 1), 96 misaligned are CPU #GP / Kraken
  `gp_unaligned` / model completes (I-9); the self-test fails on all 48 aligned.
- No new model defect: the model's lane order and immediate decoding agree with Kraken and the
  CPU on every case run, and `pshufd_eq` proves the lane selection for all inputs.

Not done, with the blocker and a cost estimate each:
- **Rip-relative, base-less and address-size-32 memory sources** of `paddd`/`pshufd` (and of
  E13b's moves). For `pshufd` rip-relative, the model's displacement base counts the immediate
  byte (`num_imm_bytes = 1`), so the bridge must add 1 to the rip-relative target; Kraken's
  `rngOf k` already ends after the immediate. Cost: about 1 row, shared with E13b's item.
- **A `headline_extX` witness through a memory-form step** (`paddd xmm, [rdi]` or `pshufd` with a
  memory source). The kernel-checked non-vacuity program `arithProg` has register forms only; for
  `SseArithM` the evidence that Kraken's aligned step is not `False` is the executed hardware
  harness (48 aligned cases) and the classifier tests. Template: E13b's `memProg`/`memHost` in
  `KR/Ext/SseMemWitness.lean` (an aligned 16-byte data page at 0x600000, `startMem16_R`,
  `CodeDisjoint`). Cost: one new witness file of about 280 lines, mostly copied, about a quarter
  of a row.
- `paddd`/`pshufd` at `AvxWidth.W256` or VEX encodings: not A-15 (group C).

#### Stage E15 as landed (group C: the C-1 memory forms)

Landed (all under `Enc.encX`, proved, axioms `propext`, `Classical.choice`, `Quot.sound`):
- `VexMovLoad`/`VexMovStore` (`KR/Sim/Forms/Vex/MoveMem.lean`): `vmovups` (`VEX.0F 10`/`11`) and
  `vmovdqu` (`VEX.F3.0F 6F`/`7F`) with the memory operand `[b + ix + e]` (any base register,
  optional index with any scale, any displacement), address size 64: xmm and ymm loads, xmm
  stores (6 cells). One generic proof per width and direction (`instrSim_vexLoadRowX`,
  `instrSim_vexLoadRowY`, `instrSim_vexStoreRowX`), instantiated per mnemonic. Batch
  `S_vexMem := VexMovLoad ∨ VexMovStore` (`KR/Sim/Forms/VexMem.lean`, classifier `vexMemB`,
  `vexMemB_sound`). The ymm stores stay excluded (I-7); `not_extX_ymm_store` builds unchanged
  (its source is untouched; its `.olean` changes only because `S_C` did).
- `S_C` is now `False ∨ S_vex ∨ S_vexPadd ∨ S_mulx ∨ S_vexMem` (one appended disjunct) and
  `instrSim_C` (`KR/HeadlineExtX.lean`) gained `| exact Vex.instrSim_vexMem` (the precedent of
  E13a). `S_extX` only grows: a scratch proof (`run-E15/scratch/Grows.lean`, not in the tree)
  shows `S_extX_prev i → S_extX i` for the E13a definition restated.
- Model side: `rml256_run`, `rme_size32_run` (`KR/Model/Forms/Vex/Mem.lean`, the 32-byte read of
  `rme_size` under `UserMode64`, no alignment hypothesis; the 16-byte paths are E13b's
  `rme_size16_run`/`wme_size16_run`); `vex2_decode_sib_run`/`vex3_decode_sib_run`
  (`KR/Model/Forms/Vex/DecodeMem.lean`, the VEX decode when ModRM is followed by a SIB byte);
  `vmov_a_mem_run` and `vmov_b_mem_run` (`KR/Model/Forms/Vex/MoveMem.lean`, the handlers
  `x86_vmovups_vmovupd_vmovdqu_vex_a`/`_b` on a memory operand: the load at L = 0 and 1, the
  store at L = 0 only, which first reads its 16 destination bytes). Decode: `decode_vex_m`
  (`KR/Sim/Forms/Vex/DecodeMem.lean`; it gives the decoded VEX fields before the ModRM byte, so
  that E9's `operand_ix` can be called with the model's REX byte) and `vexMov_mem_front`, which
  composes it with `operand_ix`, `dispatch_vmov` and the TYPE-4 exception check.
- Kraken side: `loadAvx_all256`/`loadAvx_intro256` (32-byte loads); the 16-byte loads and the
  store reuse E13b's `loadAvx_all`, `storeAvx_all`, `MemAgree.loadN`, `sim_store16_rip`. The
  post-state of a load goes through `sim_zmm_rip`.
- Witness (§2.3 (5)): `KR/Ext/VexMemWitness.lean`. Classifier `extXMB = extXCB || vexMemB`
  (`extXMB_sound`); `extXMB_cases` (by `decide +kernel`) accepts the six forms (with index,
  scale, negative displacement, `rsp`/`rbp`/`r13` bases, registers above 7) and rejects both ymm
  stores, address size 32, a rip-relative and a base-less operand and `vpaddd` with a memory
  source. Program `add rax, rbx; vmovdqu ymm1, [rsi]; vmovups xmm9, [rsi + r8*8 + 8];
  vmovups [rsi + 0x10], xmm2; ret` (bytes `48 01 d8`, `c5 fe 6f 0e`, `c4 21 78 10 4c c6 08`,
  `c5 f8 11 56 10`, `c3`; the xmm load has a three-byte VEX prefix and a SIB byte, the other two
  memory steps a two-byte prefix and none; amended in review round 1; r8 = 1 in the start
  state, so the index term contributes 8 to the address 0x600010, amended in review round 2) with `ProgIn S_extX` and
  `Encodable Enc.encX`, `R` by `rTotal` for a start state with 32 data bytes at 0x600000
  (`startMem32_R`), a four-step `Eventually step1C` run (`vmem_four_steps`: rax = 7, zmm1 = the
  32 bytes zero-extended, zmm9 = data bytes 16-31 zero-extended, data bytes 16-31 replaced
  by xmm2's low 16 bytes; the load and store steps go through `loadAvx_intro256`,
  `loadAvx_intro` and `storeAvx_intro`, so none is `False`), applied
  through `headline_extX` (`headline_extX_vmem_witness`).
- Changed outside this stage's files: the proof (not the statement) of `Ext.extXCB_sound`
  (`KR/Ext/VexCWitness.lean`), whose `S_mulx` branch closed with `simp only [..., or_true]` and so
  relied on `S_mulx` being the last disjunct of `S_C`; `true_or` added (as its `S_vexPadd` branch
  already had). `extXMB_sound`'s own branch has the same shape (a `true_or` there is unused
  now and the linter flags it); the next append to `S_C` must add it.
- Encoder: unchanged (`Enc.vexMove` already emitted the memory forms), so no G-enc rows. No new
  model defect: I-7 is reconfirmed on hardware (below), nothing else.
- Hardware: `test/hw/vex/mem/` (`EmitVexMem.lean`, `check_vexmem.py`, `run_vexmem.sh`,
  `run_vexmem.out`; the CPU runner is E13b's `test/hw/sse/mem/sse_mem_hw.c`, unchanged): 432
  cases (2 mnemonics × load/store × xmm/ymm × registers 3 and 9 × E13b's eight addressing forms
  and `[rcx + r9*1 - 2]` (index r9: VEX.X, three-byte prefix) × offsets 0, 4, 8 from a 64-byte
  aligned buffer), each on the CPU (AMD EPYC 9254; zmm0-15 and the 64 buffer bytes), in Kraken
  (`Instr.interp` executed) and in the model (`runModel 1`). The 324 loads and xmm stores agree on
  all three and with the effect restated in Python (an xmm/ymm load clears the zmm register from
  byte 16/32 up). The 108 ymm stores (not in `S_extX`) are class I-7: CPU = Kraken = the 32-byte
  store, the model writes the low 16 bytes and then 16 zero bytes, registers equal. The
  self-test (load keeps the upper bytes, store dropped) fails on all 432.

Not done, with the blocker and a cost estimate each ("1 row" as in E12, about 400 lines):
- **Rip-relative, base-less and address-size-32 VEX memory operands.** As for E13b: the
  predicates stop at `⟨some (.reg b), ix, e⟩` at address size 64. Needed: E5's `Addr32` and
  `RipRelAt` bridges composed with `decode_vex_m`. About 1 row (shared with the SSE case).
- **`vpaddd`/`mulx` with a memory source.** Blocker: budget. The decode and address parts now
  exist (`decode_vex_m`, `vexMov_mem_front` is specific to `dispatch_vmov`); needed: the
  handlers' memory branches (`vpaddd` reads by `x86_operand_from_modr_m_and_sib_bytes` at 16/32
  bytes; `mulx` by `rme_size` 4/8) and the rows. About 1 row each.
- **ymm stores**: excluded (I-7); they cannot land while the model stores 16 bytes and zeros.
- The model on these vectors under the four choice sources of the shared pipeline: as in E12;
  the vectors here use the trivial choice source only.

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
  - the SSE/VEX forms with upper-lane garbage in the destination;
  - **ymm store with a non-zero upper half** (`vmovups`/`vmovdqu [m256], ymm`, ymm[255:128] ≠ 0):
    expected MODEL WRONG on every vector (I-7, §3.5). It confirms the exclusion; the forms stay
    out of `S_C`;
  - narrow `sar`/`shl`/`shr` at every masked count 0..31 (residue, §1.7), before they are
    planned.
- **How rep vectors line up.** The runner single-steps (`PTRACE_SINGLESTEP`, `test/hw/README.md`,
  `runner.c`), and a `rep` string instruction traps after each iteration: one step executes one
  iteration (`doc/evidence/hw-model.md:116-117`; probe `test/hw/repro/singlestep-probe.in/.out`,
  `rep stosb` with rcx = 3 stops with rcx = 2 and rip unchanged). Kraken takes one step for the
  whole instruction, and the model c+1 steps (§3.1). The rep vectors therefore compare **final
  states only**: the runner steps until rip leaves the instruction (bounded by c+1 steps, and the
  step count is recorded; a new runner option, since `runner.c` today takes a fixed step count
  `n`, `doc/evidence/hw-model.md:80`), the model runs until rip leaves the instruction (c+1 steps), and both
  are compared with Kraken's single step. Intermediate states are not compared. Whether the CPU
  leaves the instruction after c steps or c+1 for c > 0 is recorded by the count-1 and count-2
  cells, not assumed.
- Run on this host's CPU (AMD EPYC 9254, which has AVX2; `doc/evidence/hw-model.md`).

**lockstep3** (`test/lockstep3/RunForms.lean`, `RunDirected.lean`): add directed cells per new
form, through the proved-sound Bool checkers (`KrakenRefinement/Check`, `stepSim_at_of_checks`).
- Kraken `step1` leaves, the runner, and x86isa under the three choice sources.
- The rep cells check that the n = c+1 model steps are found (the runner iterates `runN` until
  `R` holds).
- The mutation self-test is extended with one Kraken-side and one model-side mutation per new
  family.

**Axiom audit** (`test/headline/Axioms.lean`):
- Add `headline_ext`, `headline_ext_sig`, `headline_ext_step1`, `headline_of_ext`,
  `headline_990_of_ext`, `headline_sig_of_ext`, `xmss3a20_le_ext`, `refinementFor_mono`,
  `refinementSigFor_mono`, `refinementStep1For_mono`, every `instrSim_<batch>`; in EL
  `stackDisciplineX_of`, `eventually_step1C_of_step1X`, `headline_ext_step1X`,
  `headline_ext_retX`, `headline_step1_of_ext`, `headline_990_step1_of_ext`,
  `headline_ret_of_ext`, `headline_990_ret_of_ext`; and in E9/E10 `instrSim_transfer`,
  `refinementFor_enc_restrict`, `headline_extX`, `headline_extX_step1X` and the derivations of
  the old headlines from them.
- Expected footprint: `[propext, Classical.choice, Quot.sound]` or a subset.
- The lexical ban (`sorry admit axiom native_decide bv_decide implemented_by extern`) is checked
  by grep over the new files as a second gate, not as the gate.

## 7. Risks, open decisions, scope

### Risks

| risk | trigger | mitigation |
|---|---|---|
| a model I-6-like bug in a path never hardware-tested (rcl/rcr 8/16, shld/shrd, sar 8/16, the movs W32 pointer path) | a proof gets stuck on a goal that is false | hw vectors before the proof stage (§6). A false refinement becomes a finding, and the form is excluded statically, as with I-6 |
| a vacuous form through Kraken `False` (`gp_unaligned`, `unimplemented`) | a form proved "too easily" | the non-vacuity witnesses run a non-False form per stage (§2.3 (4)) and, for `headline_extX`, through one VEX and one aligned SSE form (§2.3 (5)); the review checks each `instrSim_*` for `False.elim` of `hstep` |
| the cost of the rep-string induction | E6 over 2× its estimate | split E6: no-rep first (one step on both sides), then rep |
| the cost of 512-bit `zmmVec` terms (simp or decide blowup) | E10 file over 60 CPU-s | prove at abstract `BitVec 512` with `setWidth` lemmas, with no concrete vectors |
| encoder transfer (D-N) harder than expected | the Host substitution of `instrSim_transfer` (§2.4 steps 1-2) over E9's budget | fall back to the in-place `Enc.encodeAt` edit (D-N option (b)), which is a statement-constituent change with its own review profile (§2.4) |
| another model defect on a VEX/SSE path (as I-7) | hw vectors of §6 show MODEL WRONG | static exclusion of the form, as with I-7 |
| imul1 or count-0 r32 write-back differs | §1.1 A-3 and §3.2 stage obligations | read before proving; if the refinement is false, it becomes a finding plus an exclusion |
| byte-identity broken by the root import edits | `.olean.hash` of old modules changes | imports only in the root file; old modules do not import new ones |
| the step1 lift over `rspKindX` harder than a copy (EL) | the `rep` induction or `safe_avx` over budget | land tier 2 without the hard classes first (e.g. `mul`/`rcl`/`mulx`/`jmpInd`), adding `movs`/`stos` and `.avx` to `extraKind` later; each addition widens `StackDisciplineX`, and the adding stage proves `StackDisciplineX_prev p → StackDisciplineX p` in scratch (§5.1) |
| programs with jump tables outside the step1 route (§2.6) | a leanVM build emits `jmp *%reg` after a non-establishing instruction | they keep `headline_ext` with a caller-supplied `Eventually step1C`; record the shape, and decide whether a target-set fact is worth a hypothesis (it is a state-dependent one) |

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
