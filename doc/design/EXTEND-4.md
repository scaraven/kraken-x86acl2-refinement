# Round 4 of the extension

Each stage of round 4 has its own "Stage <X> as landed" section below.

## Stage F as landed (CPU features, T3 witnesses, Intel probe kit)

Stage F proves no new instruction form and changes no existing statement, no instruction set, no
encoder and no model file. It adds three things.

### 1. Which CPU features each proved set needs (`KrakenRefinement/Features/`)

`featuresNeeded : Instr → List Feature` (`Features/Defs.lean`) lists the CPUID features an
instruction needs beyond baseline x86-64 (the psABI's x86-64-v1: CMOV, SSE, SSE2 and the rest of
the base set). It is a syntactic function of the operation and, for a vector operation, of its
width: `tzcnt` BMI1, `lzcnt` LZCNT, `popcnt` POPCNT, `mulx`/`rorx`/`shlx`/`shrx`/`sarx` BMI2,
`adcx`/`adox` ADX, `pshufb`/`palignr` SSSE3, `pblendw` SSE4.1, the SHA operations SHA, the VEX
operations AVX (AVX2 for `vpaddd`/`vpsrld` on ymm), the EVEX operations AVX512F (and AVX512VL below
512 bits). The module docstring cites the CPUID bit of each feature (Intel SDM Vol. 2 instruction
pages, "CPUID Feature Flag" column; AMD APM Vol. 3 Appendix D; the Intel bits and flags are
checked against SDM 325462-093US, the AMD column is not page-checked; for the EVEX forms the SDM
also accepts AVX10.1 in place of AVX512F/AVX512VL) and records two choices:

* a vector operation gets the features of the encoding `Enc.encX` emits for it. An xmm16-31
  operand of a VEX or legacy operation has only an EVEX encoding, which `Enc.encX` never emits
  (`Enc.vecNum` is `none`), so such an instruction is in no `Encodable` program; its value is
  that of the operation on xmm0-15. The same holds for an operation at a width it does not exist
  at. This is a definition, not a theorem: no lemma ties `featuresNeeded` to the encoder.
* the AVX state enable (CPUID.OSXSAVE, XCR0) is a property of the machine state (I-131), not a
  feature here.

The theorems (statements only; `python3 -I test/features/table.py` prints this table from them):

* `features_xmss : ∀ i, S_xmss i → featuresNeeded i = []` and `features_xmss3a20` (the same for
  `S_xmss3a20`): the leanXMSS sets of `headline` and of the second generation need no feature.
* one lemma `feat_<b> : ∀ i, <B> i → featuresNeeded i ⊆ F` per batch of `S_A` (33), `S_B` (3),
  `S_sse` (1), `S_C` (10) and `S_D` (9), by the tactic `feat_guard` (`Features/Guard.lean`, the
  same unfold-split-compute scheme as `not_vex_guard`), and `feat_xmss3a20`;
* `features_A`, `features_B`, `features_sse`, `features_C`, `features_D`, and for the three
  extension headlines `features_ext` (`S_ext`: BMI1, LZCNT, POPCNT), `features_extX` (`S_extX`:
  those and BMI2, AVX, AVX2) and `features_extM` (`S_extM`: every feature here but ADX);
* `features_ext_attained`, `features_extX_attained`, `features_extM_attained`: every feature of
  those three bounds is needed by some instruction of the set (an instruction from the batch's
  Boolean classifier), so none of the three bounds can be shrunk.

| group | theorem | predicate | features needed (at most) |
|---|---|---|---|
| S_A | `feat_unary2` | `Sim.Unary2.S_unary2` | none |
| S_A | `feat_shift2` | `Sim.Shift2.S_shift2` | none |
| S_A | `feat_extMisc` | `Sim.ExtMisc.S_extMisc` | none |
| S_A | `feat_aluCarry` | `AluCarry.S_aluCarry` | none |
| S_A | `feat_reg32` | `Reg32.S_reg32` | none |
| S_A | `feat_narrow` | `Sim.Narrow.S_narrow` | none |
| S_A | `feat_narrowRI` | `Sim.Narrow.S_narrowRI` | none |
| S_A | `feat_bt` | `Sim.Bt.S_bt` | none |
| S_A | `feat_memSrc` | `Sim.MemSrc.S_memSrc` | none |
| S_A | `feat_memIx` | `Sim.MemIx.S_memIx` | none |
| S_A | `feat_bts` | `Sim.Bts.S_bts` | none |
| S_A | `feat_bts16` | `Sim.Bts.S_bts16` | none |
| S_A | `feat_narrowShift` | `Sim.NarrowShift.S_narrowShift` | none |
| S_A | `feat_narrowCarry` | `Sim.NarrowCarry.S_narrowCarry` | none |
| S_A | `feat_narrowMul` | `Sim.NarrowMul.S_narrowMul` | none |
| S_A | `feat_narrowImul` | `Sim.NarrowImul.S_narrowImul` | none |
| S_A | `feat_bitCount` | `Sim.BitCount.S_bitCount` | bmi1, lzcnt, popcnt |
| S_A | `feat_rmwAlu` | `Sim.Rmw.S_rmwAlu` | none |
| S_A | `feat_rmwCarry` | `Sim.Rmw.S_rmwCarry` | none |
| S_A | `feat_rmwUnary` | `Sim.Rmw.S_rmwUnary` | none |
| S_A | `feat_rmwShift` | `Sim.Rmw.S_rmwShift` | none |
| S_A | `feat_rmwShiftN` | `Sim.Rmw.S_rmwShiftN` | none |
| S_A | `feat_rmwShxd` | `Sim.Rmw.S_rmwShxd` | none |
| S_A | `feat_addrAny` | `Sim.AddrAny.S_addrAny` | bmi1, lzcnt, popcnt |
| S_A | `feat_xchg` | `Sim.Xchg.S_xchg` | none |
| S_A | `feat_t3` | `Sim.T3.S_t3` | none |
| S_A | `feat_t4Mul` | `Sim.T4.S_t4Mul` | none |
| S_A | `feat_t4Shxd16` | `Sim.T4.S_t4Shxd16` | none |
| S_A | `feat_t4Shxd16M` | `Sim.T4.S_t4Shxd16M` | none |
| S_A | `feat_t4BtcM` | `Sim.T4.S_t4BtcM` | none |
| S_A | `feat_rmwAny` | `Sim.Rmw.S_rmwAny` | none |
| S_A | `feat_rmwAny32` | `Sim.Rmw.S_rmwAny32` | none |
| S_A | `feat_bitCountAny32` | `Sim.BitCount32.S_bitCountAny32` | bmi1, lzcnt, popcnt |
| S_B, S_sse, S_C | `feat_rot816` | `Sim.Rot816.S_rot816` | none |
| S_B, S_sse, S_C | `feat_addr32` | `Sim.Addr32.S_addr32` | none |
| S_B, S_sse, S_C | `feat_string` | `Sim.Rep.S_string` | none |
| S_B, S_sse, S_C | `feat_sse` | `Sim.Sse.S_sse` | none |
| S_B, S_sse, S_C | `feat_vex` | `Sim.Vex.S_vex` | avx |
| S_B, S_sse, S_C | `feat_vexPadd` | `Sim.Vex.S_vexPadd` | avx, avx2 |
| S_B, S_sse, S_C | `feat_mulx` | `Sim.Vex.S_mulx` | bmi2 |
| S_B, S_sse, S_C | `feat_vexMem` | `Sim.Vex.S_vexMem` | avx |
| S_B, S_sse, S_C | `feat_mulxMem` | `Sim.MemSrc.S_mulxMem` | bmi2 |
| S_B, S_sse, S_C | `feat_vpadddMem` | `Sim.MemSrc.S_vpadddMem` | avx, avx2 |
| S_B, S_sse, S_C | `feat_bmi2` | `Sim.Vex.S_bmi2` | bmi2 |
| S_B, S_sse, S_C | `feat_addrAnyX` | `Sim.AddrAny.S_addrAnyX` | bmi2, avx, avx2 |
| S_B, S_sse, S_C | `feat_vexA` | `Sim.VexA.S_vexA` | bmi2, avx |
| S_B, S_sse, S_C | `feat_addrAny32X` | `Sim.AddrAny32X.S_addrAny32X` | bmi2, avx, avx2 |
| S_D | `feat_vexPsrldRI` | `Manual.VexPsrldRI` | avx, avx2 |
| S_D | `feat_vexMovqRR` | `Manual.VexMovqRR` | avx |
| S_D | `feat_vexMovGpr` | `Manual.VexMovGpr` | avx |
| S_D | `feat_sseShufRR` | `Manual.SseShufRR` | ssse3, sse41 |
| S_D | `feat_shaRR` | `Manual.ShaRR` | sha |
| S_D | `feat_evexMovRR` | `Manual.EvexMovRR` | avx512f, avx512vl |
| S_D | `feat_evexProrRI` | `Manual.EvexProrRI` | avx512f, avx512vl |
| S_D | `feat_evexPsrldZ` | `Manual.EvexPsrldZ` | avx512f |
| S_D | `feat_evexTernRRI` | `Manual.EvexTernRRI` | avx512f, avx512vl |
| sets | `feat_xmss3a20` | `Programs3a20.S_xmss3a20` | none |
| sets | `features_xmss` | `S_xmss` | none (exactly) |
| sets | `features_xmss3a20` | `Programs3a20.S_xmss3a20` | none (exactly) |
| sets | `features_A` | `S_A` | bmi1, lzcnt, popcnt |
| sets | `features_B` | `S_B` | none |
| sets | `features_sse` | `Sse.S_sse` | none |
| sets | `features_C` | `S_C` | bmi2, avx, avx2 |
| sets | `features_D` | `S_D` | avx, avx2, ssse3, sse41, sha, avx512f, avx512vl |
| sets | `features_ext` | `S_ext` | bmi1, lzcnt, popcnt |
| sets | `features_extX` | `S_extX` | bmi1, lzcnt, popcnt, bmi2, avx, avx2 |
| sets | `features_extM` | `S_extM` | bmi1, lzcnt, popcnt, bmi2, avx, avx2, ssse3, sse41, sha, avx512f, avx512vl |

Each per-batch bound is minimal in the following, weaker sense (evidence, not a theorem): for
each of the 40 (batch, feature) pairs of a non-empty bound, the statement with that feature
removed is rejected by `feat_guard` (40 of 40; scratch file generated by the stage, not
committed). `feat_guard` splits every finite parameter before it gives up, so a rejection means
a form of the batch needs the feature.

What this says about the extension sets: `S_ext` needs only BMI1, LZCNT and POPCNT (the
bit-count batches `S_bitCount`, `S_addrAny`, `S_bitCountAny32`); BMI2 enters with `S_C` (in
`S_extX` only). ADX is needed by no proved instruction. DESIGN §3.8 points here.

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

**Counts.** Cells (EXTEND-ABC §1.7): 0 new. Theorems: 70 in `Features/` (56 per-batch, 1
`feat_xmss3a20`, 10 `features_*` bounds, 3 `*_attained`), all in `Axioms.lean` with
`subset_of_all` (71 lines); 17 witnesses (`grep -c "^theorem headline_ext_"
KrakenRefinement/Ext/T3StepWitness.lean`).

**Files.** `KrakenRefinement/Features/{Defs,Guard,A,BC,D,Sets}.lean`,
`KrakenRefinement/Ext/T3StepWitness.lean`, `test/features/table.py`,
`test/hw/intel-probe/{probe.c,README.md,amd-epyc-9254.out}`; appends to `test/headline/Axioms.lean`
and the root `KrakenRefinement.lean`; a paragraph at the end of DESIGN §3.8; the README Round 4
bullet.

**Not done.** Nothing of the task is left out. Limits: `featuresNeeded` is not proved to match
the encoder's choice of encoding (see the first bullet of part 1); the per-batch minimality is a
tactic-rejection check, not a theorem (the three set-level bounds are proved attained); the probe
kit has not been run on an Intel CPU.
