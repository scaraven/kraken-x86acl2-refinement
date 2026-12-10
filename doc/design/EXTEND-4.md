# Round 4 of the extension

Each stage of round 4 has its own "Stage <X> as landed" section below.

## Stage F as landed (CPU features, T3 witnesses, Intel probe kit)

Stage F proves no new instruction form and changes no existing statement, no instruction set, no
encoder and no model file. It adds three things.

### 1. Which CPU features each proved set needs (`KrakenRefinement/Features/`)

`featuresNeeded : Instr → List Feature` (`Features/Defs.lean`) lists the CPUID features an
instruction needs beyond baseline x86-64 (the psABI's x86-64-v1: CMOV, SSE, SSE2 and the rest of
the base set). It is a syntactic function of the operation and, for a vector operation, of its
width and of whether a VEX-form operation has a register among 16-31 (`usesHighVex`): `tzcnt` BMI1,
`lzcnt` LZCNT, `popcnt` POPCNT, `mulx`/`rorx`/`shlx`/`shrx`/`sarx` BMI2, `adcx`/`adox` ADX,
`pshufb`/`palignr` SSSE3, `pblendw` SSE4.1, the SHA operations SHA, the VEX operations AVX (AVX2
for `vpaddd`/`vpsrld` on ymm), the EVEX operations AVX512F (and AVX512VL below 512 bits; `vpsrld`
with a memory source is EVEX-only). The
module docstring cites the CPUID bit of each feature (Intel SDM Vol. 2 instruction pages, "CPUID
Feature Flag" column, or for POPCNT the bit its #UD condition names; AMD APM Vol. 3 Appendix D;
the Intel bits and flags are checked against SDM 325462-093US, the AMD column is not page-checked;
for the EVEX forms the SDM also accepts AVX10.1 in place of AVX512F/AVX512VL) and records two
choices:

* registers 16-31. The batch predicates of `S_C` and `S_D` quantify over all 32 vector registers.
  The EVEX-only operations (`vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd`, `vpsrld` on zmm or
  with a memory source) need AVX512F (and AVX512VL below 512 bits) on any register. A VEX-form
  operation (`vmovups`, `vmovaps`, `vmovdqa`, `vmovdqu`, `vpaddd`, `vpsrld` at 128/256 bits,
  `vmovd`/`vmovq`) with a register among 16-31 is what `usesHighVex` detects: GNU as assembles it
  as EVEX (`vpaddd xmm16, xmm1, xmm2` is `62 e1 75 08 fe c2`), so it needs AVX512F and AVX512VL
  (`vmovd`/`vmovq`: AVX512F); GNU as rejects `vmovdqa`/`vmovdqu` there, which keep the EVEX value.
  Legacy SSE and SHA operations have no encoding with such a register and keep the value of the
  operation. For SHA, GNU as 2.42 does emit an EVEX map-4 form (`62 e4 7c 08 dc c1` for
  `sha256msg1 xmm16, xmm1`), but Intel removed the SHA promotions from the APX specification and
  GNU as 2.43 removed them too (gas/NEWS, 2.43: "Remove KEYLOCKER and SHA promotions from EVEX
  MAP4"), so no CPU is known to run those bytes and no feature list covers them (the assembler
  transcript is `test/features/as-high.out`, made by `test/features/as-high.sh`). Every bound
  comes in two forms where it matters: `feat_<b>` holds for every member of the batch, and `feat_<b>_low` (hypothesis
  `usesHighVex i = false`) for the members with no VEX-form operation on 16-31. **Proved:**
  `usesHighVex_of_encodable` (`Features/Enc.lean`): every instruction of a program `Encodable`
  under `Enc.encX` has `usesHighVex i = false` (`Enc.vecNum` is `none` for 16-31; the encoder's
  EVEX forms are the EVEX-only operations). So the `_low` bounds cover every program the
  `headline_extX` and `headline_extM` hypotheses admit, including EVEX instructions on 16-31
  (example: `vmovdqa32 zmm31, zmm31`, `vmovdqa32_zmm31_extM_low`); for the program of
  `headline_extM`'s witness this is `usesHighVex_of_encodable` applied to its `e_encodableX`.
* the AVX state enable (CPUID.OSXSAVE, XCR0) is a property of the machine state (I-131), not a
  feature here.

The theorems (statements only; `python3 -I test/features/table.py` prints this table from them):

* `features_xmss : ∀ i, S_xmss i → featuresNeeded i = []` and `features_xmss3a20` (the same for
  `S_xmss3a20`): the leanXMSS sets of `headline` and of the second generation need no feature.
* one lemma `feat_<b> : ∀ i, <B> i → featuresNeeded i ⊆ F` per batch of `S_A` (33), `S_B` (3),
  `S_sse` (1), `S_C` (10) and `S_D` (9), by the tactic `feat_guard` (`Features/Guard.lean`, the
  same unfold-split-compute scheme as `not_vex_guard`), and `feat_xmss3a20`; for the 10 batches
  with a VEX-form operation also `feat_<b>_low : ∀ i, <B> i → usesHighVex i = false →
  featuresNeeded i ⊆ F'` (both through `featuresAt`, which takes `usesHighVex i` as an argument,
  so no register is split);
* `features_A`, `features_B`, `features_sse`, `features_C`, `features_D`, and for the three
  extension headlines `features_ext` (`S_ext`: BMI1, LZCNT, POPCNT), `features_extX` (`S_extX`:
  those, BMI2, AVX, AVX2, and AVX512F/AVX512VL for registers 16-31) and `features_extM`
  (`S_extM`: every feature here but ADX); `features_C_low` and `features_extX_low` (`S_extX`
  with `usesHighVex i = false`: BMI1, LZCNT, POPCNT, BMI2, AVX, AVX2). `S_D` and `S_extM` have no
  set-level `_low` bound: with `usesHighVex i = false` they need the same features
  (`features_extM_low_attained`), so `features_D` and `features_extM` hold with or without it;
* `features_ext_attained`, `features_extX_attained`, `features_extX_low_attained`,
  `features_extM_attained`, `features_extM_low_attained`: every feature of the bounds of
  `features_ext`, `features_extX`, `features_extX_low` and `features_extM` is needed by some
  instruction of the set (with `usesHighVex i = false` for `features_extX_low_attained` and
  `features_extM_low_attained`, the latter for `features_extM`'s bound; each from the batch's
  Boolean classifier), so none of the four bounds can be shrunk. `vpaddd_xmm16_extX` is
  the member of `S_extX` that needs AVX512F and AVX512VL.

| group | theorem | predicate | `usesHighVex i` | features needed (at most) |
|---|---|---|---|---|
| S_A | `feat_unary2` | `Sim.Unary2.S_unary2` | any | none |
| S_A | `feat_shift2` | `Sim.Shift2.S_shift2` | any | none |
| S_A | `feat_extMisc` | `Sim.ExtMisc.S_extMisc` | any | none |
| S_A | `feat_aluCarry` | `AluCarry.S_aluCarry` | any | none |
| S_A | `feat_reg32` | `Reg32.S_reg32` | any | none |
| S_A | `feat_narrow` | `Sim.Narrow.S_narrow` | any | none |
| S_A | `feat_narrowRI` | `Sim.Narrow.S_narrowRI` | any | none |
| S_A | `feat_bt` | `Sim.Bt.S_bt` | any | none |
| S_A | `feat_memSrc` | `Sim.MemSrc.S_memSrc` | any | none |
| S_A | `feat_memIx` | `Sim.MemIx.S_memIx` | any | none |
| S_A | `feat_bts` | `Sim.Bts.S_bts` | any | none |
| S_A | `feat_bts16` | `Sim.Bts.S_bts16` | any | none |
| S_A | `feat_narrowShift` | `Sim.NarrowShift.S_narrowShift` | any | none |
| S_A | `feat_narrowCarry` | `Sim.NarrowCarry.S_narrowCarry` | any | none |
| S_A | `feat_narrowMul` | `Sim.NarrowMul.S_narrowMul` | any | none |
| S_A | `feat_narrowImul` | `Sim.NarrowImul.S_narrowImul` | any | none |
| S_A | `feat_bitCount` | `Sim.BitCount.S_bitCount` | any | bmi1, lzcnt, popcnt |
| S_A | `feat_rmwAlu` | `Sim.Rmw.S_rmwAlu` | any | none |
| S_A | `feat_rmwCarry` | `Sim.Rmw.S_rmwCarry` | any | none |
| S_A | `feat_rmwUnary` | `Sim.Rmw.S_rmwUnary` | any | none |
| S_A | `feat_rmwShift` | `Sim.Rmw.S_rmwShift` | any | none |
| S_A | `feat_rmwShiftN` | `Sim.Rmw.S_rmwShiftN` | any | none |
| S_A | `feat_rmwShxd` | `Sim.Rmw.S_rmwShxd` | any | none |
| S_A | `feat_addrAny` | `Sim.AddrAny.S_addrAny` | any | bmi1, lzcnt, popcnt |
| S_A | `feat_xchg` | `Sim.Xchg.S_xchg` | any | none |
| S_A | `feat_t3` | `Sim.T3.S_t3` | any | none |
| S_A | `feat_t4Mul` | `Sim.T4.S_t4Mul` | any | none |
| S_A | `feat_t4Shxd16` | `Sim.T4.S_t4Shxd16` | any | none |
| S_A | `feat_t4Shxd16M` | `Sim.T4.S_t4Shxd16M` | any | none |
| S_A | `feat_t4BtcM` | `Sim.T4.S_t4BtcM` | any | none |
| S_A | `feat_rmwAny` | `Sim.Rmw.S_rmwAny` | any | none |
| S_A | `feat_rmwAny32` | `Sim.Rmw.S_rmwAny32` | any | none |
| S_A | `feat_bitCountAny32` | `Sim.BitCount32.S_bitCountAny32` | any | bmi1, lzcnt, popcnt |
| S_B, S_sse, S_C | `feat_rot816` | `Sim.Rot816.S_rot816` | any | none |
| S_B, S_sse, S_C | `feat_addr32` | `Sim.Addr32.S_addr32` | any | none |
| S_B, S_sse, S_C | `feat_string` | `Sim.Rep.S_string` | any | none |
| S_B, S_sse, S_C | `feat_sse` | `Sim.Sse.S_sse` | any | none |
| S_B, S_sse, S_C | `feat_vex` | `Sim.Vex.S_vex` | any | avx, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vex_low` | `Sim.Vex.S_vex` | false | avx |
| S_B, S_sse, S_C | `feat_vexPadd` | `Sim.Vex.S_vexPadd` | any | avx, avx2, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vexPadd_low` | `Sim.Vex.S_vexPadd` | false | avx, avx2 |
| S_B, S_sse, S_C | `feat_mulx` | `Sim.Vex.S_mulx` | any | bmi2 |
| S_B, S_sse, S_C | `feat_vexMem` | `Sim.Vex.S_vexMem` | any | avx, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vexMem_low` | `Sim.Vex.S_vexMem` | false | avx |
| S_B, S_sse, S_C | `feat_mulxMem` | `Sim.MemSrc.S_mulxMem` | any | bmi2 |
| S_B, S_sse, S_C | `feat_vpadddMem` | `Sim.MemSrc.S_vpadddMem` | any | avx, avx2, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vpadddMem_low` | `Sim.MemSrc.S_vpadddMem` | false | avx, avx2 |
| S_B, S_sse, S_C | `feat_bmi2` | `Sim.Vex.S_bmi2` | any | bmi2 |
| S_B, S_sse, S_C | `feat_addrAnyX` | `Sim.AddrAny.S_addrAnyX` | any | bmi2, avx, avx2, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_addrAnyX_low` | `Sim.AddrAny.S_addrAnyX` | false | bmi2, avx, avx2 |
| S_B, S_sse, S_C | `feat_vexA` | `Sim.VexA.S_vexA` | any | bmi2, avx, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vexA_low` | `Sim.VexA.S_vexA` | false | bmi2, avx |
| S_B, S_sse, S_C | `feat_addrAny32X` | `Sim.AddrAny32X.S_addrAny32X` | any | bmi2, avx, avx2, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_addrAny32X_low` | `Sim.AddrAny32X.S_addrAny32X` | false | bmi2, avx, avx2 |
| S_D | `feat_vexPsrldRI` | `Manual.VexPsrldRI` | any | avx, avx2, avx512f, avx512vl |
| S_D | `feat_vexPsrldRI_low` | `Manual.VexPsrldRI` | false | avx, avx2 |
| S_D | `feat_vexMovqRR` | `Manual.VexMovqRR` | any | avx, avx512f |
| S_D | `feat_vexMovqRR_low` | `Manual.VexMovqRR` | false | avx |
| S_D | `feat_vexMovGpr` | `Manual.VexMovGpr` | any | avx, avx512f |
| S_D | `feat_vexMovGpr_low` | `Manual.VexMovGpr` | false | avx |
| S_D | `feat_sseShufRR` | `Manual.SseShufRR` | any | ssse3, sse41 |
| S_D | `feat_shaRR` | `Manual.ShaRR` | any | sha |
| S_D | `feat_evexMovRR` | `Manual.EvexMovRR` | any | avx512f, avx512vl |
| S_D | `feat_evexProrRI` | `Manual.EvexProrRI` | any | avx512f, avx512vl |
| S_D | `feat_evexPsrldZ` | `Manual.EvexPsrldZ` | any | avx512f |
| S_D | `feat_evexTernRRI` | `Manual.EvexTernRRI` | any | avx512f, avx512vl |
| sets | `feat_xmss3a20` | `Programs3a20.S_xmss3a20` | any | none |
| sets | `features_xmss` | `S_xmss` | any | none (exactly) |
| sets | `features_xmss3a20` | `Programs3a20.S_xmss3a20` | any | none (exactly) |
| sets | `features_A` | `S_A` | any | bmi1, lzcnt, popcnt |
| sets | `features_B` | `S_B` | any | none |
| sets | `features_sse` | `Sse.S_sse` | any | none |
| sets | `features_C` | `S_C` | any | bmi2, avx, avx2, avx512f, avx512vl |
| sets | `features_C_low` | `S_C` | false | bmi2, avx, avx2 |
| sets | `features_D` | `S_D` | any | avx, avx2, ssse3, sse41, sha, avx512f, avx512vl |
| sets | `features_ext` | `S_ext` | any | bmi1, lzcnt, popcnt |
| sets | `features_extX` | `S_extX` | any | bmi1, lzcnt, popcnt, bmi2, avx, avx2, avx512f, avx512vl |
| sets | `features_extX_low` | `S_extX` | false | bmi1, lzcnt, popcnt, bmi2, avx, avx2 |
| sets | `features_extM` | `S_extM` | any | bmi1, lzcnt, popcnt, bmi2, avx, avx2, ssse3, sse41, sha, avx512f, avx512vl |

The per-batch bounds are not claimed minimal; the tightness evidence is the five proved
`*_attained` theorems for the set-level bounds.

What this says about the extension sets: `S_ext` needs only BMI1, LZCNT and POPCNT (the
bit-count batches `S_bitCount`, `S_addrAny`, `S_bitCountAny32`); BMI2 enters with `S_C` (in
`S_extX` only). A program `headline_extX` covers needs at most BMI1, LZCNT, POPCNT, BMI2, AVX,
AVX2 (`features_extX_low` with `usesHighVex_of_encodable`); an `S_extX` instruction with a VEX
operation on xmm/ymm16-31 would also need AVX512F and AVX512VL, but it is not `Encodable` under
`Enc.encX`, so no headline theorem covers it. A program `headline_extM` covers needs at most every
feature here but ADX (`features_extM`, no hypothesis needed), AVX512F/AVX512VL coming from the
EVEX operations of `S_D` on any register. ADX is needed by no proved instruction. DESIGN §3.8 points here.

### 2. T3: a Kraken step through `headline_ext` for every `S_t3` disjunct

EXTEND-3 "Known gaps" (T3 step coverage): 4 of the 21 disjuncts of `S_t3` had a witness. Stage F
adds `KrakenRefinement/Ext/T3StepWitness.lean` with one for each of the other 17, built as the
four are: a start state, a one-step Kraken run `<form>_first_step` whose post is false at the
start, and `headline_ext_<form>_witness`, which applies `headline_ext` and shows that the model run
has at least one step. Sixteen run on `t3Host` (the bytes `T3Witness` checked against GNU `as`)
at the directive with the form, with 16 data bytes at 0x600000 (`t3Mem`); the module docstring
tabulates start values and posts. They step the memory forms too: loads (`mov r8w, [rsp + 8]`,
`mov al, [rbx + rcx*4]`, `movsx ax, byte [r13*8 - 8]`, `cmovb r11w, word [rbx + 2]`), stores
(`sete byte [rbx + 1]`, `mov byte [rbx + 4], ah`) and the stack (`push r9w`, `pop dx`).
`Movzx8M16` cannot run on `t3Host`: its directive, `movzx r9w, byte [rip + 16]`, reads a code
byte of the image, which no data memory may contain (`CodeDisjoint`). It runs instead on a new
one-directive image `t3RipHost`: `movzx r9w, byte [rip + 0x1feff7]` at 0x401000, operand
0x600000; the encoder's bytes `66 44 0f b6 0d f7 ef 1f 00` (`t3RipImage_check`) are the ones
`as --64` emits. All 17 witnesses (and their first steps and helpers) are in
`test/headline/Axioms.lean`, each also instantiated with a concrete `SailChoice`.
The T3 step-coverage gap of EXTEND-3 is closed: 21 of 21 disjuncts.

### 3. Intel probe kit (`test/hw/intel-probe/`)

`probe.c` (inline assembly, gcc only: `gcc -O1 -o probe probe.c && ./probe`) answers two
questions on an Intel CPU: (a) the destination of `bsr`/`bsf` at 16, 32 and 64 bits with a zero
source (DESIGN §3.8 named idealisation); (b) I-130, whether `sha256msg1`, `sha256msg2`,
`sha256rnds2` complete with a memory operand at offsets 1, 4, 8, 12, 15 from a 16-byte boundary
(only if CPUID reports SHA; a `pshufb` control row shows the fault handler works). The README
gives the command, the AMD output (`amd-epyc-9254.out`, run on this host: every zero-source
destination unchanged; every SHA row completes with the aligned result; `pshufb` faults off 0) and
what each possible Intel output means for which theorem and issue. It was run on this host only.

**Defects.** None found; no issue opened (I-150..I-159 unused).

**CPU features, G-enc, hardware.** No new instruction form, so no new hardware vectors and no
G-enc rows (the encoder did not change). The T3 witnesses reuse `t3Image`'s bytes, already checked
against GNU `as`; the one new byte string was checked with `as --64` (above).

**Counts.** Cells (EXTEND-ABC §1.7): 0 new. Theorems: 85 in `A`, `BC`, `D`, `Sets` (56
per-batch, 10 per-batch `_low`, 1 `feat_xmss3a20`, 12 `features_*` bounds, 5 `*_attained`, 1
`vpaddd_xmm16_extX`), 3 in `Defs.lean` (`subset_of_all`, `features_of_at`, `features_low_of_at`)
and 4 public in `Enc.lean` (`avxOpHighVex_of_avxForms`, `usesHighVex_of_encodeX`,
`usesHighVex_of_encodable`, `vmovdqa32_zmm31_extM_low`; 2 private helpers);
`grep -c "^theorem" KrakenRefinement/Features/*.lean`; all 92 in `Axioms.lean`
(`grep -c "^#check_std_axioms KrakenRefinement.Features\." test/headline/Axioms.lean`);
`test/features/table.py` prints 79 rows (all but the `*_attained` theorems and
`vpaddd_xmm16_extX`); 17 witnesses (`grep -c "^theorem headline_ext_"
KrakenRefinement/Ext/T3StepWitness.lean`).

**Files.** `KrakenRefinement/Features/{Defs,Guard,A,BC,D,Sets,Enc}.lean`,
`KrakenRefinement/Ext/T3StepWitness.lean`, `test/features/{table.py,as-high.sh,as-high.out}`,
`test/hw/intel-probe/{probe.c,README.md,amd-epyc-9254.out}`; appends to `test/headline/Axioms.lean`
and the root `KrakenRefinement.lean`; a paragraph at the end of DESIGN §3.8; the README Round 4
bullet.

**Not done.** Nothing of the task is left out. Limits: `featuresNeeded` is a table transcribed
from the SDM, not derived from the encoder's bytes (the encoder link proved is only
`usesHighVex_of_encodable`); the per-batch bounds are not proved minimal (the five set-level
bounds are proved attained); no feature value was checked on hardware; the probe kit has not been
run on an Intel CPU.
