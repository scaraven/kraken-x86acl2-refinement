# Extension round 4

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 4** (2026-12-10 to 2026-12-11, integration branch
`r4-int`): stages U1, F, S, P1, P2, P5, P4 and P3, one "as landed" section each, then "Round 4 as
integrated" with the totals, the statement changes and every stage's not-done items. The design
decisions of the round are stated in [DESIGN.md](../DESIGN.md) §10 and §8 (D-K (c), D-L and D-Q
superseded); the round's results in [RESULTS.md](../RESULTS.md). This record keeps what landed
with its numbers, the hardware results, the witnesses and what was not done; the proofs are the
Lean files it names, and the longer text before the condensing commit is in git history.

Paths: `KR/` = `KrakenRefinement/`, `Out/` = `vendor/x86isa/Out/`. Logs and tools named "in the
run directory" were in each stage's scratch directory, which is not in the repository.

## Stage U1 as landed

The x86isa model was regenerated at ACL2 master `7b6e9d0703` (before: `78cd95edcb`); the
translator now also translates the legacy three-byte maps `0F 38` / `0F 3A`; the proofs were
ported; the translator is pinned in `vendor/translator/`, which closes I-3.

| commit | what |
|---|---|
| `b40d1c4` | `vendor/x86isa` regenerated at ACL2 master, three-byte dispatch still stubbed (input sha256 `ff521e41…`, vendored `237772bc…`) |
| `c371424` | port to it (27 proof-internal statements gain `.Mode_64bit`, below) |
| `b2c624b` | `vendor/x86isa` with three-byte dispatch (input `5bffcc0e…`, vendored `386786d4…`; 77 modules, new `vendor/x86isa/Out/ThreeByteOpcodesDispatch.lean`); `postprocess_model.py` expects 77 files |
| `2c8e1d4` | port to it (two U2 lemmas false, I-140) |
| `ac7635f` | `vendor/translator/` and `scripts/regen-model.sh` |

Other commits: `12a75a0` and the review round (`regen-model.sh` fixes), `f1c8190` (the raw-byte
vectors `test/hw/r4-U1`), `e98a94c` (per-file sha256 lists), the review round's `ModelSmoke`
cases, documentation. Before any change, the translator copy at the old ACL2 reproduced the
round-3 vendored input (sha256 `68e4d98b…`), so differences between the imports come from ACL2,
not from the toolchain.

### What ACL2 master changed (commit `b40d1c4`)

A function-level diff of the generated Sail (a run-directory script; comments and whitespace
ignored): 21 definitions changed, none added or removed. The helpers `vex_vvvv_reg_index` and
`rex_byte_from_vex_prefixes` now take `proc_mode` (outside 64-bit mode the VEX.vvvv index is
zero-extended from 3 bits and the REX value is 0; in 64-bit mode both return what they did), and
their callers (`x86_blsi`, `x86_andn`, `x86_vandp`, `x86_mulx`, `x86_rorx`, `x86_sarx_shlx_shrx`,
`x86_vpadd*_vex`, `x86_vpsub*_vex`, `x86_vpcmpeq*_vex`, `x86_vpcmpgt*_vex`, the `vmovaps`/`vmovups`
handlers, `x86_vmovddup_vex`) no longer repeat the mode split: behaviour-preserving in 64-bit mode,
the only mode `R` admits. **A model bug fixed upstream:** `x86_movmskpd_sse`/`x86_movmskps_sse`
(`66 0F 50`, `0F 50`) had ModRM.reg and ModRM.rm swapped, and the VEX versions also took REX bits
outside 64-bit mode; Kraken has no `movmskps`/`movmskpd`, nothing here mentioned them, it is not
an I-number, and this stage tested the fix on hardware (below). The Lean diff, after normalising
fresh names and assert line strings, has 11 real changed files (Bit, DecodingAndSpecUtils,
Logical, MoveSse, MoveVex, Multiply, Padd, Pcmp, Psub, RegisterReadersAndWriters,
RotateAndShift); the other 10 are renaming noise.

### What three-byte dispatch added (commit `b2c624b`)

The translator change (REGEN-2026-NOTES item 18 in `local.patch`): `only_translate` includes
`three-byte-opcodes-dispatch` and its helpers; the stub
`unimplemented_three_byte_opcode_decode_and_execute` is removed; `second-three-byte-opcode-execute`
gets a forced unit return type; the four mandatory-prefix helpers are translated through `tr_pe`;
`dispatch_creator` handles the book; and ACL2's `default-cpuid-flag-fn` is transcribed by hand as
`cpuid_flag_fn` (`prelude.sail`). The dispatch's one `CPUID-FLAG` gate, INVPCID (`66 0F 38 82`),
needs it; ACL2 returns 1 there (`machine/cpuid.lisp:155`) and so does the transcription. MOVBE and
ADX go through `feature_flag_fn = 1` (DESIGN §4.4). Sail diff: 32 definitions added (16
`val`/`function` pairs), 2 removed (the stub), 1 changed (`two_byte_opcode_execute`). Lean: five
real files (Auxiliary, OpcodeExt, PrefixModrmSibDecoding, Prelude, TwoByteOpcodesDispatch),
ThreeByteOpcodesDispatch new, 12 renaming noise.

What the model now executes in the three-byte maps (checked by evaluation,
`issues/140-three-byte-maps-translated/after.out`):

| bytes | instruction | model |
|---|---|---|
| `0F 38 F0/F1` (no 66/F2) | MOVBE load/store | executes; a register operand (mod = 3) is #UD |
| `66 0F 38 F6` | ADCX r32/r64, r/m | executes |
| `F3 0F 38 F6` | ADOX r32/r64, r/m | executes |
| `F2 0F 38 F0/F1` | CRC32 | `x86_model_error "CRC32 not modelled"` (ACL2's own stub) |
| any other legacy `0F 38 xx`, `0F 3A xx` | e.g. PSHUFB, PALIGNR, PBLENDW, SHA256* | "Opcode Unimplemented in x86isa!" or #UD |

ACL2 `7b6e9d0703` has no legacy instruction in the `0F 3A` map. **Kraken operations this makes
provable:** `adcx`, `adox` (8 cells: × W32/W64 × register/memory; the encoder refuses W8/W16),
for stage P5. Kraken has no `movbe` or `crc32`. The model still fails on U2's six legacy
instructions, so they stay with U2's hand-written semantics; ACL2 implements none of U2's
instructions, so there was nothing to compare there.

### What the port touched

A statement diff (a run-directory script comparing every theorem header and def/structure text
under `KR/`, `KrakenRefinement.lean` and `test/`) at the review round: 10,090 declarations at the
base, 10,107 at the head; changed 0, missing 2, added 19 (9 in `KR/Manual`, 9 in
`test/hw/r4-U1/ModelRaw.lean`, `smoke3`). No headline, witness or guard statement changed.
- **27 statements differ only by `.Mode_64bit`** after `vex_vvvv_reg_index` /
  `rex_byte_from_vex_prefixes`: model-level lemmas in `KR/Model/Forms/{MemSrc,Vex}/…`,
  `Model/Lib/Vec67Vex.lean`, `Model/Lib/Vex.lean`, and `KR/Sim/Forms/{AddrAny,AddrAny32X,MemSrc,
  Vex,VexA}/…`. At `.Mode_64bit` each says what it said before.
- **2 missing because they became false** (I-140): `dispatch_three_byte_error` and
  `xstep_none_legacy` said the escape byte alone makes the model fail; MOVBE (`48 0F 38 F0 03`) now
  executes. **9 added** (`KR/Manual/Sim/LegacyDispatch.lean`, `Legacy.lean`), among them
  `xstep_none_legacy3` (with `hop : U2Op3 esc opc`); its only caller derives `hop` from its own
  hypothesis, so everything above it, `headline_extM` included, is unchanged.
- Proofs: `vex_vvvv_reg_index .Mode_64bit` in 19 files; `rex_byte_from_vex_eq` reproved. Nothing
  else relied on the three-byte model error (`test/u2/Guards.lean` and `RefCmp.lean` test
  `decodeM`, not the model).

**Gate:** `lake build` (1983 jobs); `test/headline/Axioms.lean` 2,250 `ok` lines (2,247 at the
master port, minus 2, plus 5), each at most `[propext, Classical.choice, Quot.sound]`; `lake
build Lockstep3 HwVec ModelSmoke` (253 jobs). The review round added the `smoke3` block to
`test/ModelSmoke.lean`, which pins the three-byte maps on ModelSmoke's own start state: ADCX,
ADOX and a MOVBE load execute with the right result, MOVBE with a register operand is
`Fault: (:UD)`, CRC32 is "CRC32 not modelled", and the six U2 opcodes (with and without `66`,
register ModRM `C1`) are "Opcode Unimplemented in x86isa!", except `0F 3A 0E` without `66`, which
is #UD. So a regeneration that turned an intercepted opcode into #UD would fail the gate.

### Hardware suites and lockstep on the new model

All 44 suite scripts of `test/hw` (every `run*.sh`, `test/hw/repro/repro.sh`,
`test/hw/t4/issues/run.sh`) were rerun against the U1 build and diffed against their stored
outputs after masking paths and timings; differing outputs were compared row by row:

| result | suites |
|---|---|
| output identical to the stored one (39) | `addr32`, `bt`, `e1`, `movmi32`, `narrow`, `narrowri`, `rep`, `repro`, `rot816` (448 `-in` agree, 247 MODEL WRONG I-6), `s1`, `s1/run_bmi2`, `s2`, `s3`, `s4` (90 MODEL WRONG I-6), `s4b`, `s5`, `s5/mulx`, `s5/vpaddd`, `s7`, `s7/vec` (30 `gp-I9`), `shift2`, `sse`, `sse/arith` (both), `sse/mem` (128 I-9), `t2/a32` (90 `gp-I9`, 20 I-7), `t2/vec` (84 `gp-I9`, 28 I-7), `t3`, `t3/p2`, `t3/p3`, `t4` (9 MODEL WRONG: I-110, I-111), `t5`, `u2` (26,000: CPU = Kraken = `xstepM`, the model fails on all), `u2/align`, `unary2`, `vex`, `vex/mem` (108 I-7), `vex/run_mulx`, `vex/run_padd` |
| same class counts; the text differs only in dictionary order or shard count (3) | `t1` (3,697 agree; the stored run used 12 shards, this one the default 4), `s6` (6,519 agree, 260 `kraken-undefined`), `s6/hint` (1,014 agree) |
| differs as already documented (1) | `extmisc`: 50 agree and 4 KRAKEN WRONG. The stored `run.out` predates the lean-sail bump (3 `bts` MODEL WRONG, I-8). The new output equals `test/hw/s3/rerun-extmisc.out` byte for byte, and a row comparison against `s3/rerun-extmisc-cmp.jsonl.gz` finds 0 differing rows |
| writes into the repository (1) | `test/hw/t4/issues/run.sh` rewrote `test/hw/t4/issues/i110.out` and `i111.out` with identical contents (`git status` is clean) |

So on every vector of the instruction-form suites, the model's outcome under the U1 model equals
its outcome under the round-3 model.

**Lockstep3** (the README's commands, 16 jobs), repeated on the round-3 model at `6b9744c`: every
row matches apart from `ms`. Random (90 forms): 3,228 / 3,228 runs (+4 not run, I-2), 35,424
Kraken steps, `b_fail` 0, `failures` 0, `bad_runs` 0, mirrors 0 differ. Directed (44 forms):
11,196 / 11,196 runs, 114,810 steps, all zero. Against the stored
`test/lockstep3/results/forms.md` and `directed.md` every count is equal except `c_demonic`
(5,365 against 5,378; 32,578 against 32,721) and `block_equal` (redefined by the upstream-Kraken
port); the round-3 model gives the same two values, so both come from changes in Kraken and the
harness. `test/lockstep3/Axioms.lean`: 21 lines, standard axioms only.

**3a2085219b runs** (`test/hw/results3a20/jobs.sh`): all six lean jobs `exit 0`; `cmp.jsonl.gz`
equal row by row, 9,097 `agree` (xmss_verify 9,000, memcpy 52, memset 45); `summary.txt` and the
lockstep rows differ only in `ms`, `c_demonic` and the block-check counts (not rerun on the
round-3 model). **ModelSmoke** unchanged. **Main run** (`test/hw/run.sh`, with the `llvm.json`
copy of sha256 `94b017bd…` that `doc/evidence/hw-model.md` names): `{"agree": 42088,
"COMMON-MODE": 1, "MODEL WRONG": 436}`, the stored `test/hw/results/classes.json` exactly; 42,525
rows each, 0 whose class or model outcome differs; the three mutation runs' class counts equal.

### Raw-byte vectors for the changed instructions (`test/hw/r4-U1/`)

The encoder-based suites cannot emit MOVBE or (V)MOVMSKPS/PD and emitted no ADCX/ADOX yet, so
`test/hw/r4-U1/run.sh` runs raw bytes (`gen.py` random GPRs, rflags and a 64-byte data block;
`ModelRaw.lean` the vendored model; `runner.c` the CPU; `compare.py` the 16 GPRs, rip, rflags
and the data block). 22 forms × 500 cases, seed 4 (`run.out`):

| model | forms | result |
|---|---|---|
| U1 (this head) | MOVBE load/store × 16/32/64 bits, ADCX/ADOX × 32/64 × reg/mem, MOVMSKPS/PD, VMOVMSKPS/PD × 128/256 (20 forms) | 10,000 agree |
| U1 | MOVBE with a register operand (mod = 3), 32/64 bits (2 forms) | 1,000 agree-#UD (model `Fault: (:UD)`, CPU SIGILL) |
| round 3 (`6b9744c`, main checkout) | the 16 three-byte forms | 8,000 model errors ("not in translated slice") |
| round 3 | the 6 (V)MOVMSK forms | 2,864 DIFFER, 136 agree (the swapped ModRM fields; every one of the 136 agreeing cases has ModRM.reg = ModRM.rm, where the swap is invisible unless the REX/VEX extension bits differ) |

Self-test: with every instruction byte replaced by NOP, all 10,000 completing cases differ. So the
MOVMSKPS/PD fix is confirmed on hardware, and the model's ADCX/ADOX agree with this CPU on 4,000
random cases.

### Issue status on ACL2 master

Unchanged by ACL2 master, each rerun: I-1b (`issues/1-noncanonical-control-transfer/XRet.lean`), I-6
(`test/c2-aluImm/RolI8Finding.lean`, `rot816`, `s4`), I-7 (`test/hw/vex/mem/run_vexmem.sh`), I-9
(`test/hw/sse/mem/run_mem.sh`, `test/hw/sse/arith/run_arith_mem.sh`, `s7/vec`, `t2/vec`, `t2/a32`),
I-110 and I-111 (`test/hw/t4/issues/run.sh`, `test/hw/t4/run.sh`). None of the functions behind them
is among the 21 changed definitions. New: I-140 (`issues/140-three-byte-maps-translated/`),
introduced by three-byte dispatch and resolved in the repository.

### Per-file sha256 (DESIGN §4.4 item 4)

`doc/evidence/x86isa-input-sha256.txt` (the generated Lean) and
`doc/evidence/x86isa-vendored-sha256.txt` (`vendor/x86isa`) list the sha256 of all 78 files,
exactly the `sha256sum` output `scripts/import-model.sh` hashes, so `sha256sum
doc/evidence/x86isa-*-sha256.txt` prints `5bffcc0e…` and `386786d4…`, the aggregates in
`vendor/x86isa/PROVENANCE`. Check: `(cd vendor/x86isa && sha256sum -c
../../doc/evidence/x86isa-vendored-sha256.txt)`.

### The translator pin (I-3)

`vendor/translator/`: `PROVENANCE` (upstream commit `0c6c023`, ACL2 `7b6e9d0703`, the
generated-Sail sha256, the ACL2 build commands, Sail 0.20.3); `local.patch` (`git diff
0c6c023..195688b`, sha256 `f9d8f71f…`: the 2026 changes as found, scripts made
location-independent, three-byte dispatch); `nothreebyte.patch` (the input of `b40d1c4`);
`scripts-2026/`; `config.toml.in`. `scripts/regen-model.sh ACL2_DIR WORKDIR` stops unless the ACL2
checkout and `sail --version` are the pinned ones (`ALLOW_UNPINNED=1` makes both warnings),
clones the translator, applies the patch, translates, generates the Lean, imports into
`WORKDIR/vendored` and compares with `vendor/x86isa`. From a `git archive` of the stage's head,
with a clean local clone of the translator as `TRANSLATOR_UPSTREAM`, it printed:

```
sail sha256     75666166fddb7f5c76f048a60b0bdcbd8f615f80957450909f83c7caa1d247ae (vendor/translator/PROVENANCE: 75666166fddb7f5c76f048a60b0bdcbd8f615f80957450909f83c7caa1d247ae)
input sha256    5bffcc0e5e23fc754b9deaee2208ebf6d0c6bc1c4cd7c085e6d6b308ee0c33da (vendor/x86isa/PROVENANCE: 5bffcc0e5e23fc754b9deaee2208ebf6d0c6bc1c4cd7c085e6d6b308ee0c33da)
vendored sha256 386786d4363a125edf31f15b42fa6b2ac2dfff8ef00903570e957a7552ccd5d0 (vendor/x86isa/PROVENANCE: 386786d4363a125edf31f15b42fa6b2ac2dfff8ef00903570e957a7552ccd5d0)
REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte
```

After the pin checks were added (review round) it printed the same four lines; on the old ACL2
checkout (`78cd95edcb`) it stopped with `error: ACL2 at 78cd95ed…, pinned 7b6e9d07… (set
ALLOW_UNPINNED=1 to continue anyway)` before cloning anything. The default GitHub URL and the
`BUILD_ACL2=1` path were not exercised; the stage built ACL2 once by hand with the PROVENANCE
commands.

### Not done

- No new forms (`adcx`/`adox` are stage P5).
- The I-140 counterexample is executed evidence only (`smoke3`, `issues/140-…/after.out`); no Lean
  theorem says MOVBE takes no error arm (about the cost of one P5 front lemma).
- Nothing was reported upstream in this stage, by the user's decision (on 2026-12-11 I-110, I-111
  and I-160 were filed; README "Bugs found").
- The ACL2 image was built with SBCL 2.6.11 (`~/.local/sbcl`), the Lisp of the existing image,
  not `/usr/bin/sbcl` 2.2.9 as the task text said.

## Stage F as landed (CPU features, T3 witnesses, Intel probe kit)

Stage F proves no new instruction form and changes no existing statement, set, encoder or model
file. It adds three things.

### 1. Which CPU features each proved set needs (`KrakenRefinement/Features/`)

`featuresNeeded : Instr → List Feature` (`Features/Defs.lean`) lists the CPUID features an
instruction needs beyond x86-64-v1: `tzcnt` BMI1, `lzcnt` LZCNT, `popcnt` POPCNT,
`mulx`/`rorx`/`shlx`/`shrx`/`sarx` BMI2, `adcx`/`adox` ADX, `pshufb`/`palignr` SSSE3, `pblendw`
SSE4.1, SHA, the VEX operations AVX (AVX2 for `vpaddd`/`vpsrld` on ymm), the EVEX operations
AVX512F (and AVX512VL below 512 bits). The module docstring cites the CPUID bit of each (Intel
bits checked against SDM 325462-093US; the AMD column not page-checked; the SDM also accepts
AVX10.1 for the EVEX forms). Two choices:
- Registers 16-31: a VEX-form operation with such a register (`usesHighVex`) is assembled by GNU
  as as EVEX (`vpaddd xmm16, xmm1, xmm2` is `62 e1 75 08 fe c2`), so it needs AVX512F and
  AVX512VL. GNU as 2.42 emits an EVEX map-4 SHA form (`62 e4 7c 08 dc c1`), but Intel removed the
  SHA promotions from APX and GNU as 2.43 removed them too, so no feature list covers them
  (`test/features/as-high.out`, made by `test/features/as-high.sh`). Each bound comes as
  `feat_<b>` and, where it matters, `feat_<b>_low` (with `usesHighVex i = false`).
  `usesHighVex_of_encodable` (`Features/Enc.lean`) proves every instruction `Encodable` under
  `Enc.encX` has `usesHighVex i = false`, so the `_low` bounds cover every program the headlines
  admit (example `vmovdqa32_zmm31_extM_low`).
- The AVX state enable (OSXSAVE, XCR0) is a property of the machine state (I-131), not a feature.

The theorems; `python3 -I test/features/table.py` prints this table from them (regenerated at the
integration head, 93 rows):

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
| S_A | `feat_p1` | `Sim.PushPop.S_p1` | any | none |
| S_A | `feat_p1a32` | `Sim.PushPop.S_p1a32` | any | none |
| S_A | `feat_p2BtcMR` | `Sim.P2.S_p2BtcMR` | any | none |
| S_A | `feat_adx` | `Sim.Adx.S_adx` | any | adx |
| S_A | `feat_rmwShiftNAll` | `Sim.Rmw.S_rmwShiftNAll` | any | none |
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
| S_B, S_sse, S_C | `feat_rot816X` | `Sim.Rot816X.S_rot816X` | any | none |
| S_B, S_sse, S_C | `feat_vexStoreY` | `Sim.VexStoreY.S_vexStoreY` | any | avx, avx512f, avx512vl |
| S_B, S_sse, S_C | `feat_vexStoreY_low` | `Sim.VexStoreY.S_vexStoreY` | false | avx |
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
| S_D | `feat_sseShufM` | `Manual.SseShufM` | any | ssse3, sse41 |
| S_D | `feat_shaM` | `Manual.ShaM` | any | sha |
| S_D | `feat_vexMovMem` | `Manual.VexMovMem` | any | avx, avx512f |
| S_D | `feat_vexMovMem_low` | `Manual.VexMovMem` | false | avx |
| S_D | `feat_evexMovMem` | `Manual.EvexMovMem` | any | avx512f, avx512vl |
| S_D | `feat_evexArithMem` | `Manual.EvexArithMem` | any | avx512f, avx512vl |
| sets | `feat_xmss3a20` | `Programs3a20.S_xmss3a20` | any | none |
| sets | `features_xmss` | `S_xmss` | any | none (exactly) |
| sets | `features_xmss3a20` | `Programs3a20.S_xmss3a20` | any | none (exactly) |
| sets | `features_A` | `S_A` | any | bmi1, lzcnt, popcnt, adx |
| sets | `features_B` | `S_B` | any | none |
| sets | `features_sse` | `Sse.S_sse` | any | none |
| sets | `features_C` | `S_C` | any | bmi2, avx, avx2, avx512f, avx512vl |
| sets | `features_C_low` | `S_C` | false | bmi2, avx, avx2 |
| sets | `features_D` | `S_D` | any | avx, avx2, ssse3, sse41, sha, avx512f, avx512vl |
| sets | `features_ext` | `S_ext` | any | bmi1, lzcnt, popcnt, adx |
| sets | `features_extX` | `S_extX` | any | bmi1, lzcnt, popcnt, bmi2, avx, avx2, avx512f, avx512vl, adx |
| sets | `features_extX_low` | `S_extX` | false | bmi1, lzcnt, popcnt, bmi2, avx, avx2, adx |
| sets | `features_extM` | `S_extM` | any | bmi1, lzcnt, popcnt, bmi2, avx, avx2, ssse3, sse41, sha, avx512f, avx512vl, adx |

The per-batch bounds are not claimed minimal; the set-level bounds are proved attained
(`features_ext_attained`, `features_extX_attained`, `features_extX_low_attained`,
`features_extM_attained`, `features_extM_low_attained`; `vpaddd_xmm16_extX` is the member of
`S_extX` that needs AVX512F and AVX512VL). A program `headline_extX` covers needs at most BMI1,
LZCNT, POPCNT, BMI2, AVX, AVX2 (and ADX since P5); `S_D`'s EVEX operations add AVX512F/AVX512VL on
any register. DESIGN §3.8 points here. Stage F's own table had 79 rows and no ADX; P5 added ADX to
five set-level bounds, and P1, P2, P4 and P3 appended 13 rows.

### 2. T3: a Kraken step through `headline_ext` for every `S_t3` disjunct

`KrakenRefinement/Ext/T3StepWitness.lean` adds a witness (a one-step Kraken run whose post is
false at the start, then `headline_ext_<form>_witness`) for each of the 17 `S_t3` disjuncts that
had none, including loads, stores and the stack (`mov r8w, [rsp + 8]`, `mov al, [rbx + rcx*4]`,
`movsx ax, byte [r13*8 - 8]`, `cmovb r11w, word [rbx + 2]`, `sete byte [rbx + 1]`, `mov byte [rbx
+ 4], ah`, `push r9w`, `pop dx`). `Movzx8M16`'s directive in `t3Host` reads a code byte
(`CodeDisjoint`), so it runs on a new image `t3RipHost`: `movzx r9w, byte [rip + 0x1feff7]` at
0x401000, bytes `66 44 0f b6 0d f7 ef 1f 00` as `as --64` emits them. The gap of EXTEND-3 "Known
gaps" is closed: 21 of 21 disjuncts.

### 3. Intel probe kit (`test/hw/intel-probe/`)

`probe.c` (gcc, inline assembly) answers on an Intel CPU: (a) the destination of `bsr`/`bsf` at
16, 32, 64 bits with a zero source (DESIGN §3.8); (b) I-130, whether the SHA instructions complete
with a memory operand at offsets 1, 4, 8, 12, 15 (with a `pshufb` control row). The AMD output
(`amd-epyc-9254.out`): every zero-source destination unchanged; every SHA row completes;
`pshufb` faults off 0. (Run on an Intel Core i7-12650H on 2026-12-11: "Known gaps / not done"
below, DESIGN §3.8 and §7 I-130.)

**Other.** No defect; no issue opened. No new hardware vectors, no G-enc rows. Counts at the
stage: 85 theorems in `A`, `BC`, `D`, `Sets` (56 per-batch, 10 `_low`, `feat_xmss3a20`, 12
`features_*`, 5 `*_attained`, `vpaddd_xmm16_extX`), 3 in `Defs.lean`, 4 public in `Enc.lean`;
all 92 in `Axioms.lean`; 17 witnesses. At the integration head: 105 + 3 + 4 = 112 theorems (68
per-batch: `S_A` 38, `S_B` 4, `S_sse` 1, `S_C` 11, `S_D` 14; 12 `_low`; P5's `adcx_ext_adx` and 5
`*_adx_attained`), 123 `#check_std_axioms KrakenRefinement.Features.` lines naming all 112.

**Not done.** `featuresNeeded` is transcribed from the SDM, not derived from the encoder's bytes
(the only encoder link proved is `usesHighVex_of_encodable`); the per-batch bounds are not proved
minimal; no feature value was checked on hardware.

## Stage S as landed (the fixed state is Linux's CR4.OSXSAVE/XCR0; I-131 closed)

User decision (2026-12-10): the pinned machine state is the one a Linux process sees. The
headline statements keep their text byte for byte; what they mean changes through `userInitVal`
(inside `UserMode64`, inside `R`) and, for `headline_extM`, through `faultM`. No new cells, no
Kraken defect, one new model issue (I-160). The final design (pin values, `xcr0Need`, the SDM
sources of the masks, the census of `ctrs` readers) is in DESIGN §3.3 and REFERENCE §3.3, and the
issue texts in `issues/131-manual-osxsave-xcr0/` and `issues/160-model-no-osxsave-ud/`.

**Where the XCR0 value comes from.** `test/hw/r4-S/xgetbv.c` on the reference host (AMD EPYC
9254, Linux 7.0.0-42-generic): `XCR0 = 0x2e7` (x87, SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM,
PKRU), equal to CPUID.(0DH,0):EAX; CPUID.01H:ECX.OSXSAVE = 1. The task expected 0xE7 or 0x2E7; the
measured value is used.

**What changed.** `userInitVal`'s `ctrs` arm: CR4 `0x620` → `0x4_0620` (OSXSAVE), `ctrs[16]` (XCR0)
`0` → `0x2E7`. `faultM` takes `xcr0` and raises #UD for VEX/EVEX when CR4.OSXSAVE = 0 or `xcr0 &&&
xcr0Need d != xcr0Need d` (`xcr0Need`: legacy 0, VEX `0x06`, EVEX `0xE7`). Changed statements:
`UserMode64.ctrs` and `faultM_user` (the pin spelled out). Removed: `Manual.osxsave_gap` (false
now; replaced by `pinned_xsave_enabled`) and the proof-internal `faultM_user'`. A script
comparing declaration headers since `cb9cf48` reports exactly 4 CHANGED (`userInitVal`,
`faultM`, `UserMode64.ctrs`, `faultM_user`), 2 REMOVED, the rest ADDED.

**Relation to the old statements.** `Model.XsavePin.ctrs_pin_diff`: exactly two `ctrs` entries
change. Of the model's 9 `ctrs` readers (`test/hw/r4-S/ctrs_census.out`), two are on proved paths
(`chk_exc_fn`, `alignment_checking_enabled_p`), and `chk_exc_fn_pin_agree` /
`alignment_checking_enabled_p_pin_agree` prove they agree under both pins. That the model step of
every proved form is the same under both pins rests on the census and on execution, **not on a
theorem**; it is why no per-form proof changed (the only proof edits are in
`KrakenRefinement/Model/Forms/Sse/Decode.lean`, `Manual/Sim/Common.lean` and
`Manual/Sim/VmovGpr.lean`, where the literal appeared). A whole-step equation is false in general
(the model reads CR4.OSXSAVE for the XSAVE family). `faultM_old_pin`: under the round-3 pin
`faultM d = (d.enc != .legacy)`, so every `xstepM` step proved in round 3 is the same step now.

**The checks are live.** `faultM_osxsave0`, `faultM_xcr0`, `execM_osxsave0`, `xstepM_osxsave0`,
`vmovdqu32_xsave_faults` (`62 F1 7E 48 6F C1` faults with CR4 = 0x620/XCR0 = 0 and with XCR0 =
0x7, not with the pin). `xstepM_evex_pin` and `headline_extM_e_old_pin` (`Manual.OldPin`) reach
the #UD from the EVEX witness's real start state with the round-3 `ctrs`. The model has no such
check (`chk_exc_legacy_run_r3`; I-160): the planned negative fact "the model raises #UD on a
vmovdqu under OSXSAVE = 0" is false and was recorded, not forced. The VEX/EVEX witnesses still go
through under the new pin.

**Tests.** `test/hw/r4-S/run.sh WORK 200`: PinCheck, 49 forms × 200 states × 4 variants (model-vex
8 forms / 1,600 cases, model-vex-gpr 5 / 1,000, model-legacy 3 / 600, manual-legacy 6 / 1,200,
manual-vex 8 / 1,600, manual-evex 19 / 3,800), **0 deviations**; the 33 manual byte strings cover
all 26 cells of `S_D` (checked by disassembly against `test/hw/u2/run_u2.out`); self-test 1,600
reported. FaultGrid against `test/u2/ref/faults.py` (the independent reference's SDM fault table):
32 forms × 4 CR0 × 4 CR4 × 257 XCR0 = 131,584 points, **0 disagreements** (self-test without the
EVEX XCR0 condition: 19,152 reported). Rerun on the model side under the new pin, each identical to
the recorded output: `test/hw/u2/run_u2.sh` (26,000; self-test 24,740), `test/u2/ref/run.sh`
(330,000, 0 disagreements; 33/33), `test/hw/vex/run.sh` (82), `run_padd.sh` (56), `run_mulx.sh`
(140), `test/hw/vex/mem/run_vexmem.sh` (324 agree, 108 I-7), `test/hw/s1/run_bmi2.sh` (1,040),
`test/hw/s5/mulx/run.sh` (216), `test/hw/s5/vpaddd/run.sh` (324), `test/hw/s7/vec/run.sh` (170,
30 gp-I9), `test/hw/t2/vec/run.sh` (528, 84 gp-I9, 28 I-7), `test/hw/t2/a32/run.sh` (690, 90
gp-I9, 20 I-7; self-test 710). Not rerun: the legacy SSE suites, `test/hw/s1/run.sh`,
`test/hw/u2/align/` and `test/hw/r4-U1/run.sh` (its `ModelRaw.lean` builds its own state).

**Other control bits.** CR0 (`0x80050033`), CR4.OSFXSR, CR4.OSXSAVE and XCR0 are Linux's. The CR4
bits read only off the proved paths (UMIP, FSGSBASE, DE, PCE, SMEP, SMAP; PGE, PKE, PCIDE) stay 0:
a user process cannot read CR4, so their values would be inferred, and none changes a step of a
proved form. Files that keep the old pin: `satisfiability/` (CR4 = 0x620 in `XDriver.lean:140`,
`Lockstep.lean:201, 1013`; not built by the gate), `test/ModelSmoke.lean` and
`test/hw/r4-U1/ModelRaw.lean` (their own start state; unaffected).

**Not done.** No whole-step "old = new" theorem (false in general). The CR4 bits no proved path
reads are not pinned to Linux's values. Known debt: `Manual/OldPin.lean` has about 75 lines of
private copies of fetch/EVEX-dispatch lemmas over `FetchPins` that can drift when the model is
regenerated; the cure (state the `FetchPins` versions next to the originals) was not done because
`Model/Mode.lean` and `Model/Fetch.lean` sit low in the import graph.

## Stage P1 as landed (`push imm`, `push [m]`, `pop [m]` at W64 and W16)

The 6 cells EXTEND-3 left of the §1.7 `push`/`pop` row, as batch `S_p1`
(`KrakenRefinement/Sim/Forms/PushPop/Batch.lean`) in `S_A`: `PushI64`, `PushI16` (any address
size), `PushM64Any`, `PushM16Any`, `PopM64Any`, `PopM16Any` (address size 64, any operand).

**Checked before the proofs.** Kraken's `.push` evaluates `src` with the old registers, then
decrements `rsp`, then stores; `.pop` loads at `rsp`, increments it, then writes `dst`, whose
address uses the updated registers. The model (`vendor/x86isa/Out/PushAndPop.lean`) does the same,
and so does the CPU (SDM POP: "If the destination operand uses rsp as a base register, the value
is computed after the increment"). Encoder unchanged (no G-enc rows): `push imm` is `6A ib` or
`68 id` (W16: `66 6A ib`, also for 0xff80..0xffff, or `66 68 iw`; `immLong` forces `68`); `push
[m]` `[66] [REX] FF /6`; `pop [m]` `[66] [REX] 8F /0`.

**Hardware** (`test/hw/r4-P1/`, written first): **127 vectors, all agree** (`tail -12 run.out`):
`push imm` W64 12 + 4 under `immLong`, W16 11 + 4, and 24 per memory form: the 10
address-size-64 modes of S7, 5 address-size-32 modes, 7 stack-aliasing rows (`d(%rsp)`, d = 0, 8,
-8, -2, 2, 0x10, and `0x10(%rsp,%rax,8)`), 1 at address size 32 (`a32esp`: `pop qword [esp +
0x35611e00]` stores at low32(rsp0 + 8 + d) = 0x600000; the address before the increment,
0x5ffff8, is unmapped, so it fails unless the incremented rsp is used), one with all flags set.
Self-test: 123 of 123 store mutations (4 not applicable), 127 of 127 flag, 127 of 127 `rsp`. No
disagreement, no issue; the aliasing order is the same on all three sides, so it is proved, not
excluded.

**Proofs.** `pop [m]` decodes its operand twice (the model recomputes the address after `rsp`
is written); `opAtG_same` moves the second computation to the first decode's bytes. The new `rsp`
is canonical by `CanonSucc` (I-1b), which Kraken's step already requires. No guard needed
narrowing; every existing statement is byte-identical. `p1B_rejects`: address size 32, widths 32
and 8, `push r64`, `push r16`, `pop r16`.

**Witness** (`Ext/P1Witness.lean`): 8 directives (bytes as GNU `as --64`), one Kraken step per cell
through `headline_ext` (`headline_ext_pushI64_witness` … `headline_ext_popM16_witness`), including
`push qword [rsp + 8]` (reads at the old rsp + 8) and `pop qword [rsp]` (stores at the new rsp).

### Counts (EXTEND-ABC §1.7)

**6 new cells** (`grep -A3 '^def S_p1' KrakenRefinement/Sim/Forms/PushPop/Batch.lean | grep -oE
'\b(PushI|PushM|PopM)(64|16)(Any)?\b' | sort -u | wc -l` → 6); the §1.7 `push`/`pop` row (10
cells) is complete, and the residue goes from 25 to 19 (to 1 after P4: `bswap r16`).

### Pass 2: the memory cells at address size 32 (batch `S_p1a32`)

`PushM64A32`, `PushM16A32`, `PopM64A32`, `PopM16A32`
(`KrakenRefinement/Sim/Forms/PushPop/Batch32.lean`), base register or none, never `rip`: 4
predicates × 2 modes = 8 (cell, mode) variants. Only the operand address is 32-bit; the stack
pointer moves at 64 bits on both sides, as on the CPU. Witness (`Ext/P1A32Witness.lean`): `push
qword [ebx + 8]` with rbx = 0xffffffff00600000, `pop word [ecx*2 + 0x600000]` with rcx =
0x100000005 (both drop the upper half), `pop qword [esp]` (stores at the incremented rsp).

### Not done

Address size 16 (no encoding). The witnesses step one encoding per cell: `68 id` (W64) and `66 6A
ib` (W16) are covered by the proof, the hardware rows and `p1Image_check`, not by a stepped
witness.

## Stage P2 as landed (`btc [m], r` at address size 64)

**Scope.** `btc [b + ix + e], r` (`0F BB /r`) at address size 64, W16/W32/W64, register base: the
3 cells T4 left out, batch `S_p2BtcMR` in `S_A` (not §1.7 residue: an upstream-only operation).
`grep -c '^def btcMR.*B : Instr' KrakenRefinement/Sim/Forms/P2/Classify.lean` = 3.

**Why it holds despite I-110.** The model (`x86_btc_0f_bb`) reads and writes the one byte at `ea
+ floor(off / 8)`; Kraken the `w`-bit word at `ea + floor(off / w) * (w / 8)`. Kraken steps only
when all `w/8` bytes are in `dmem`; the model's byte is one of them (`btc_byte_addr`), canonicity
implies the model's range check (`btc_byte_range`), and `Model.P2.wrN_one_btc` proves the
one-byte store gives the same memory as Kraken's word store. CF is the old bit on both sides
(`btc_byte_bit`). The model is more permissive only where Kraken fails (a word straddling into an
unmapped page), so the refinement holds vacuously there. No admitted disagreement; no issue
opened; I-110 stays open against the CPU.

**Guard.** `upstreamOpM` gains the three proved arms. `btc_mem_reg_not_extX` keeps its name and
now says `∀ m m', ¬ S_extX (… (.btc (.mem m) (.regOrMem (.mem m'))))` (was `∀ m r`), and so does
the matching conjunct of `not_extX_upstream_ops` (now implied by an existing conjunct; kept so
the name and conjunct count stay). Address size 32 (I-111), no register base and W8 stay excluded
by their own conjuncts. `git diff cb9cf48 -- '*.lean' | grep -E '^-.*(theorem|∀)'` prints exactly
the two old statement lines.

**Hardware** (`test/hw/r4-P2/`, before the proof; AMD only; `run.sh WORKDIR 16`, reproduced byte
for byte by a second run): 520 cases (494, then 26 in review round 1: `p2edge` 18, `p2ncb` 8);
`{"agree": 476, "MODEL WRONG": 44}`. All 395 in-range vectors agree; in all 125 probes the CPU
faults and Kraken fails; 81 agree, and 44 are I-110 straddles (`p2um`: 4 at W16, 12 at W32, 28 at
W64) where the model completes. Self-test: stores 395/395, flags 395/395 (CF/ZF/DF split
128/124/143, which depends on the shard count).

**Witness** (`Ext/P2BtcMRWitness.lean`): `btc word [rsi], cx` (cx = −1, the word below `rsi`),
`btc dword [rsi+4], edx` (edx = 33, the next dword), `btc qword [rsi+r8*2], rbx` (rbx = −52);
bytes `66 0f bb 0e | 0f bb 56 04 | 4a 0f bb 1c 46` checked with GNU `as`/`objdump`
(`test/hw/r4-P2/wit/w.s`, `w.objdump`); final memory computed from the SDM rule by
`test/hw/r4-P2/wit/w.py` (`w.out`). 25 new `#check_std_axioms` lines. Encoder unchanged; its `0F
BB /r` arm was already in G-enc.

**Not done.** Address size 32 (false, I-111); a memory offset, no or `rip` base, 8 bits (each
excluded by its own conjunct); I-110 itself (a model change).

## Stage P5 as landed (`adcx`, `adox`)

### Cells

**8 cells**, all proved: `AdcxRR64 AdcxRR32 AdoxRR64 AdoxRR32` (`Sim/Forms/Adx/Reg.lean`) and
`AdcxRM64Any AdcxRM32Any AdoxRM64Any AdoxRM32Any` (`Sim/Forms/Adx/Mem.lean`): every register and
address-size tag, every address-size-64 memory operand (rip-relative and absolute included).
`grep -h "^def Ad[co]x" KrakenRefinement/Sim/Forms/Adx/*.lean | wc -l` = 8. W8/W16 have no
encoding (`adx_narrow_unencodable`).

### Semantics compared

The model reaches `x86_adcx_adox` through the new three-byte dispatch (operand size from REX.W,
32-bit result zero-extended, only CF or OF written, no undefined flag); Kraken: `v := src + dst +
cf`, carry-out `v.unsigned != src.unsigned + dst.unsigned + cf`, every other flag kept. The proofs
use `UserMode64` only through its accessor lemmas.

### Hardware first (`test/hw/r4-P5/`)

768 cases = 2 operations × 2 widths × 16 presets (CF ZF SF OF) × 12 kinds (`rr`, `same`, eight
address-size-64 modes, two address-size-32 probes): `{"agree": 768}`, 640 `-in` and 128 probes.
Couplings: the destination is REX.R exactly when OF = 1 and the `rr` source REX.B exactly when CF
= 1; the value pair is selected by ZF/SF. Self-test: 768 flag mutations, 708 applicable register
mutations caught. An earlier run had 32 COMMON-MODE vectors on the W64 probe `0x3(%edi)` (an
8-byte read leaving the 8-byte GOT slot); the probe now uses `(%edi)`.

### Sets, guards, features

`S_adx` in `S_A`; `adxProg` (40 instructions). Nothing to narrow: `adcx`/`adox` are fork
operations (`doc/evidence/fork/Syntax-fork.lean:209-210`), so `upstreamOpB` was never true on
them. Adding `S_adx` made five set-level feature bounds false (`features_A`, `features_ext`,
`features_extX`, `features_extX_low`, `features_extM`); each gained `.adx`, the stage's only
statement changes. `adcx_ext_adx` and five `*_adx_attained` theorems prove the grown bounds
attained.

### Witness (`Ext/AdxWitness.lean`)

`headline_ext_adx_witness`: `adcx rax, rbx`; `adox r9d, ecx`; `adcx rdx, [0x600000]`; `adox esi,
[rbx + 0x600007]` (32 bytes, equal to GNU `as` 2.42, `test/hw/r4-P5/witness-as.out`). Over the
five states CF is 0, 1, 1, 0, 0 and OF is 1, 1, 1, 1, 0; `adox` with carry-in 0 is not in the
witness (the hardware and the proof cover it).

### EXTEND-ABC §1.6

Its "Where the D gaps are" paragraph now says that U1 closed the `adcx`/`adox` gap and P5 proved
the cells.

### Checks

The gate passes; 72 `#check_std_axioms` and 3 `#check_axioms_le … [propext]` lines added.

### Not done

Memory sources at address size 32: encodable (`adx_aw32_encodable`), the 128 probes agree, not
proved (cost: a `decode_adx` with `67` and the address-size-32 operand lemmas). AMD CPU only.

## Stage P4 as landed (the I-6 and I-7 translator fixes; `S_rot816X`, `S_rmwShiftNAll`, `S_vexStoreY`)

U1's regeneration left I-6 and I-7 in place. Both defects are in the Sail translator, not in
ACL2, so P4 fixed them there, as a patch `scripts/regen-model.sh` reproduces, and proved the cells
they blocked. `vendor/x86isa` was not edited by hand.

| commit | what |
|---|---|
| `014d3fa` | `vendor/x86isa` regenerated with translator commit `f174cbd` (input sha256 `a0868a9a…`, vendored `334c1d3d…`); `vendor/translator/local.patch`, both `PROVENANCE` files, the per-file sha256 lists |
| `57b17a1` | the proofs ported to the fixed model; the 19 statements that described the old defects removed (below) |
| `094e2ad` | the new simulations: `S_rot816X`, `S_rmwShiftNAll`, `S_vexStoreY`, their classifiers, the hardware vectors `test/hw/r4-P4/{rot,ymm}` |
| `6b2228e` | the three batches appended to `S_A`, `S_B`, `S_C`; witnesses; feature and upstream-operation guards; the two narrowed I-7 guards |
| `42ed7d3` | translator commit `1834cfa` (REGEN-2026-NOTES item 21 reworded; no change to the generated Sail); patch and provenance refreshed |
| review round 1 | translator commit `43eafd7` (item 21 names PUSH Ev as well; no change to the generated Sail); patch (sha256 `95343b06…`) and provenance refreshed |

### The two fixes (TCB items P4-a and P4-b of DESIGN §4.4)

**I-6 → I-200: `rotate_left_bits` / `rotate_right_bits` rotate by `mod(places, width)`**
(`translator/handwrittenSupport/prelude.sail`, item 20). The 2023 versions shifted by `places` and
`width - places`, a shift by a negative amount for `places > width`. x86isa reduces `places`
modulo the width (`rotates-spec.lisp:101, 277-279, 468, 654`; `bitops/rotate.lisp:73-81`); the
SDM's RCL/RCR/ROL/ROR Operation: `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE`, `MOD 9` / `MOD 17`.
Only the 8- and 16-bit rotates reach `places > width`; below it the result is unchanged.

**I-7 → I-201: `wme-size`'s value is `bits(256)`** (`translator/config_patterns.py`,
`forced_argument_types`; item 21), not `bits(128)`. x86isa's guard is `(n256p val)` at `nbytes =
32` (`top-level-memory.lisp:1026, 1046`), and the VEX.256 stores pass the full ymm value; SDM
VEX.256 store form: `DEST[255:0] := SRC[255:0]`. The other callers write the same bytes as before;
MOVS, ENTER's nested-frame copy and PUSH Ev now pass bits above 128 that were truncated before,
but each writes at most 8 bytes and `wme_size` writes only the low `nbytes` bytes (item 21 first
missed MOVS and ENTER, then PUSH Ev: review round 1, R2-2; commit `43eafd7`).

The translator diff replaces 4 lines of `prelude.sail` by 6 and changes 1 line of
`config_patterns.py` (the tail of `vendor/translator/local.patch`).
`issues/200-translator-rotate-mod-width/` and `issues/201-translator-wme-size-256/` hold
ready-to-post texts with the patch, the citations and reproducers. They are **not posted**. I-6 and
I-7 are already filed upstream (rems-project/sail-x86-from-acl2#8 and #9), so the texts are worded
as the fixes for those two.

**The diff of the generated Lean** (`git diff -U0 cb9cf48 014d3fa -- vendor/x86isa/Out`, 8 files,
43 insertions, 40 deletions; `index`/`diff --git` lines dropped, each hunk header shortened to
its function):

```diff
--- a/vendor/x86isa/Out/Bit.lean
+++ b/vendor/x86isa/Out/Bit.lean
@@ -198 +198 @@ def x86_bts_0f_ab
-      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
+      (bits_of_int (loghead_int 8 sailval) 256) inst_ac? { mem_ptr? := false })
@@ -282 +282 @@ def x86_btr_0f_b3
-      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
+      (bits_of_int (loghead_int 8 sailval) 256) inst_ac? { mem_ptr? := false })
@@ -368 +368 @@ def x86_btc_0f_bb
-      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
+      (bits_of_int (loghead_int 8 sailval) 256) inst_ac? { mem_ptr? := false })
--- a/vendor/x86isa/Out/DecodingAndSpecUtils.lean
+++ b/vendor/x86isa/Out/DecodingAndSpecUtils.lean
@@ -566,2 +566,2 @@ def x86_operand_to_reg_mem
-      (wme_size proc_mode operand_size addr seg_reg operand check_alignment?
-        { mem_ptr? := memory_ptr? }))
+      (wme_size proc_mode operand_size addr seg_reg (Sail.BitVec.zeroExtend operand 256)
+        check_alignment? { mem_ptr? := memory_ptr? }))
@@ -580 +580 @@ def x86_operand_to_mmx_mem
-      (wme_size proc_mode 8 addr seg_reg (Sail.BitVec.zeroExtend operand 128) check_alignment?
+      (wme_size proc_mode 8 addr seg_reg (Sail.BitVec.zeroExtend operand 256) check_alignment?
@@ -594 +594,2 @@ def x86_operand_to_xmm_mem
-      (wme_size proc_mode operand_size addr seg_reg operand check_alignment? { mem_ptr? := false }))
+      (wme_size proc_mode operand_size addr seg_reg (Sail.BitVec.zeroExtend operand 256)
+        check_alignment? { mem_ptr? := false }))
@@ -608 +609 @@ def x86_operand_to_zmm_mem
-      (wme_size proc_mode operand_size addr seg_reg (bits_of_int operand 128) check_alignment?
+      (wme_size proc_mode operand_size addr seg_reg (bits_of_int operand 256) check_alignment?
--- a/vendor/x86isa/Out/Exchange.lean
+++ b/vendor/x86isa/Out/Exchange.lean
@@ -219 +219 @@ def x86_cmpxchg8b_16b
-      (bits_of_int cx_bx 128) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
+      (bits_of_int cx_bx 256) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
--- a/vendor/x86isa/Out/Prelude.lean
+++ b/vendor/x86isa/Out/Prelude.lean
@@ -389,2 +389,3 @@ def rotate_left_bits
-  let high := (x <<< places)
-  let low := (x >>> (width -i places))
+  let placesMod := (mod places width)
+  let high := (x <<< placesMod)
+  let low := (x >>> (width -i placesMod))
@@ -395 +396 @@ def rotate_left_int
-  (assert (0 ≤b places) "prelude.sail:575.19-575.20")
+  (assert (0 ≤b places) "prelude.sail:576.19-576.20")
@@ -404,2 +405,3 @@ def rotate_right_bits
-  let low := (x >>> places)
-  let high := (x <<< (width -i places))
+  let placesMod := (mod places width)
+  let low := (x >>> placesMod)
+  let high := (x <<< (width -i placesMod))
@@ -410 +412 @@ def rotate_right_int
-  (assert (0 ≤b places) "prelude.sail:593.19-593.20")
+  (assert (0 ≤b places) "prelude.sail:595.19-595.20")
--- a/vendor/x86isa/Out/PushAndPop.lean
+++ b/vendor/x86isa/Out/PushAndPop.lean
@@ -58 +58 @@ def x86_push_general_register
-    (Sail.BitVec.zeroExtend sailval 128) (← (alignment_checking_enabled_p ()))
+    (Sail.BitVec.zeroExtend sailval 256) (← (alignment_checking_enabled_p ()))
@@ -89 +89 @@ def x86_push_ev
-    (Sail.BitVec.truncate e 128) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
+    (Sail.BitVec.truncate e 256) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
@@ -115 +115 @@ def x86_push_i
-    (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt imm)) 128)
+    (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt imm)) 256)
@@ -153 +153 @@ def x86_push_segment_register
-    (Sail.BitVec.zeroExtend sailval 128) (← (alignment_checking_enabled_p ()))
+    (Sail.BitVec.zeroExtend sailval 256) (← (alignment_checking_enabled_p ()))
@@ -281 +281 @@ def x86_pushf
-    (Sail.BitVec.zeroExtend eflags 128) (← (alignment_checking_enabled_p ()))
+    (Sail.BitVec.zeroExtend eflags 256) (← (alignment_checking_enabled_p ()))
@@ -343 +343 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend eax_ax 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend eax_ax 256) check_alignment?
@@ -348 +348 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ecx_cx 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ecx_cx 256) check_alignment?
@@ -352 +352 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edx_dx 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edx_dx 256) check_alignment?
@@ -356 +356 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebx_bx 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebx_bx 256) check_alignment?
@@ -360 +360 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esp_sp 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esp_sp 256) check_alignment?
@@ -364 +364 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebp_bp 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebp_bp 256) check_alignment?
@@ -368 +368 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esi_si 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esi_si 256) check_alignment?
@@ -372 +372 @@ def x86_pusha
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edi_di 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edi_di 256) check_alignment?
--- a/vendor/x86isa/Out/String0.lean
+++ b/vendor/x86isa/Out/String0.lean
@@ -88,2 +88,2 @@ def x86_movs
-      (wme_size proc_mode operand_size (Sail.BitVec.truncate dst_addr 64) 0
-        (Sail.BitVec.truncate src 128) inst_ac? { mem_ptr? := false })
+      (wme_size proc_mode operand_size (Sail.BitVec.truncate dst_addr 64) 0 src inst_ac?
+        { mem_ptr? := false })
@@ -380 +380 @@ def x86_stos
-        (Sail.BitVec.zeroExtend al_ax_eax_rax 128) inst_ac? { mem_ptr? := false })
+        (Sail.BitVec.zeroExtend al_ax_eax_rax 256) inst_ac? { mem_ptr? := false })
--- a/vendor/x86isa/Out/Subroutine.lean
+++ b/vendor/x86isa/Out/Subroutine.lean
@@ -80,2 +80,2 @@ def x86_call_e8_op_en_m
-        (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 32) 128)
-      else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 128))
+        (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 32) 256)
+      else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 256))
@@ -152 +152 @@ def x86_call_ff_2_op_en_m
-      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 128) check_alignment?
+      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 256) check_alignment?
@@ -156 +156 @@ def x86_call_ff_2_op_en_m
-      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 128) check_alignment?
+      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 256) check_alignment?
@@ -267,2 +267,2 @@ def x86_enter_copy_nested_frame_pointers_fuel
-          (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 operand_size)) rsp_var 2
-            (Sail.BitVec.truncate sailval 128) check_alignment? { mem_ptr? := false })
+          (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 operand_size)) rsp_var 2 sailval
+            check_alignment? { mem_ptr? := false })
@@ -304 +304 @@ def x86_enter
-  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend rbp_var 128) check_alignment?
+  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend rbp_var 256) check_alignment?
@@ -323 +323 @@ def x86_enter
-          (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt frame_temp)) 128)
+          (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt frame_temp)) 256)
--- a/vendor/x86isa/Out/TopLevelMemory.lean
+++ b/vendor/x86isa/Out/TopLevelMemory.lean
@@ -534 +534 @@ def undefined_struct_wme_size
-def wme_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 128)) (check_alignment? : Bool) (keywords : struct_wme_size) : SailM Unit := do
+def wme_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 256)) (check_alignment? : Bool) (keywords : struct_wme_size) : SailM Unit := do
```

The `Prelude.lean` hunks are the fix and the moved `prelude.sail` line numbers in the two assert
strings. Every other hunk is a `wme_size` call: its argument is now 256 bits wide.
`doc/evidence/model-postprocess.diff` is regenerated: only the two assert line numbers, hunk
offsets and timestamps moved; it still has 192 `+`/`-` lines other than file headers.

### Reproduction

`scripts/regen-model.sh` from a `git archive` of `42ed7d3`, with the translator cloned from the
local `sail-x86-from-acl2` (`TRANSLATOR_UPSTREAM`) and U1's ACL2 build (`7b6e9d0703`), printed
(and the same four lines at `6b2228e`):

```
sail sha256     b58f944036ff6b47a78f1e233a662e496eb3a9997efd1203177e349f38991375 (vendor/translator/PROVENANCE: b58f944036ff6b47a78f1e233a662e496eb3a9997efd1203177e349f38991375)
input sha256    a0868a9a56de5b09db50e54ed90b56dd0e7d8946cfa1a48b2e4e47a5522fff37 (vendor/x86isa/PROVENANCE: a0868a9a56de5b09db50e54ed90b56dd0e7d8946cfa1a48b2e4e47a5522fff37)
vendored sha256 334c1d3df3814d0f806fbef227efaaefb9cbabe3bd2a3f34569062cf571dd4dd (vendor/x86isa/PROVENANCE: 334c1d3df3814d0f806fbef227efaaefb9cbabe3bd2a3f34569062cf571dd4dd)
REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte
```

Review round 1 (translator `43eafd7`, `local.patch` sha256 `95343b06…`, documentation only): the
same command from a `git archive` of `ea6871d` printed the same three sha256 lines and
"REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte", exit 0.

### Hardware vectors, before and after (`test/hw/r4-P4/`; AMD EPYC 9254, Zen 4)

"Before" is the model of `cb9cf48` (U1's), "after" this stage's; Kraken is the same.
- **Rotates** (`rot/`): `rol`/`ror`/`rcl`/`rcr` × 8/16 bits × register/memory (`8(%rdi)`) ×
  `imm8`/`cl`, every masked count 0..31 and count bytes 32, 33, 40, 41, 48, 49, 63, 64, 255, two
  values each: 2,624 vectors. Before: `in` 1,216 agree; `out` 1,356 MODEL WRONG, 52 agree. After:
  2,624 agree. Kraken = CPU in every vector. Self-test: 1,112 store and 2,624 flag mutations, all
  caught.
- **Rotates on memory at the other modes** (`rotmodes/`, second pass): the ten operand shapes of
  `test/hw/t5/gen.py` (`a32b` as `(%edi)`, because bytes 3.. of the GOT slot are zero), count 3
  (`in`) and 9, 10, 13, 17, 18, 24, 31, 41, 63, 255 (`out`), CF 0 and 1: 2,640 vectors (320 `in`,
  2,320 `out`). Before: `in` 320 agree; `out` 1,962 MODEL WRONG, 358 agree; every one of the 160
  (mode × op × width × count kind) pairs has a MODEL WRONG vector (per mode 190-204 of 232). After:
  2,640 agree. Self-test: 2,480 store, 2,640 flag mutations caught. Limit: no vector has masked
  count 1, so OF at count 1 on these shapes rests on T5 and `rot/`.
- **VEX.256 stores** (`test/hw/r4-P4/ymm/run.sh`): `test/hw/vex/mem` 108 `I-7` → 108 agree;
  `test/hw/t2/vec` 28 `I-7`, 28 `gp-I9` → 28 agree, 28 `gp-I9`; `test/hw/t2/a32` 20 `I-7`, 20
  `gp-I9` → 20 agree, 20 `gp-I9`. Totals after: `vex/mem` 432 agree; `t2/vec` 556 agree, 84
  `gp-I9`; `t2/a32` 710 agree, 90 `gp-I9`; 0 FAIL; each self-test fails every case.

**Full rerun** (`test/hw/r4-P4/hwcmp.txt`): all 45 suites under `test/hw` (except `r4-P4`) exited
0; 44 have a U1 baseline (`r4-U1` reports 10,000 agree and 1,000 agree-#UD); 38 unchanged. The 6
that changed only moved from model disagreement to agreement:

| suite | before (U1) | after |
|---|---|---|
| `repro` | 6 `MODEL WRONG` (`rolb $9`, `rorb $9`, `rolw $17`, `rorw $255`, `rolb %cl`, `rorw %cl`) | 6 agree |
| `rot816` | 481 agree, 247 `MODEL WRONG` (all `-out`: `rol`/`ror`/`rcl`/`rcr` × 8/16) | 728 agree |
| `s4` | 1,442 agree, 90 `MODEL WRONG` (all `out`, narrow rotates) | 1,532 agree |
| `t2/a32` | 690 agree, 90 `gp-I9`, 20 `I-7` | 710 agree, 90 `gp-I9` |
| `t2/vec` | 528 agree, 84 `gp-I9`, 28 `I-7` | 556 agree, 84 `gp-I9` |
| `vex/mem` | 324 agree, 108 `I-7` | 432 agree |

No agree count fell. The six suites' committed outputs are replaced by this run's, and labels that
described the defects as current were reworded (`test/hw/rot816/run.sh`, `check_vexmem.py`,
`check_t2.py`, `repro/native.c` "pre-fix model").

### What is proved

| batch (appended to) | forms | predicate / simulation |
|---|---|---|
| `Sim.Rot816X.S_rot816X` (`S_B`) | `rol`/`ror`/`rcl`/`rcr` of `r8` (low bytes) or `r16`, by any `imm8` or by `cl`, any address size: 16 forms | `KrakenRefinement/Sim/Forms/Rot816X/Forms.lean`; `instrSim_rot816X` |
| `Sim.Rmw.S_rmwShiftNAll` (`S_A`) | the 8/16-bit group 2 on memory with any count; address size 64 with any operand, 32 with a base register or none | `SopMNAnyP AnyCount`, `SopMNAny32P AnyCount` (`Sim/Forms/RmwShiftNAll.lean`); `instrSim_rmwShiftNAll` |
| `Sim.VexStoreY.S_vexStoreY` (`S_C`) | `vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m], ymm`; address size 64 with any operand, 32 with a base register or none | `VexMovStoreYAny`, `VexMovAStoreYAny`, `VexMovStoreY32`, `VexMovAStoreY32`; `instrSim_vexStoreY` |

T5's narrow group-2 simulations are now instances of a bound-generic theorem
(`instrSim_sopMNAnyB`/`32B`); `sagreeNB_all` gives the agreement at bound 31 from the fixed
specs. The ymm stores end in `wrN 32 σ.mem ea (ymmVal Z reg)`; for `vmovaps`/`vmovdqa` a
misaligned address makes Kraken's step `False`. `upstreamOpM` and `a32ProvedB` gain the ymm-store
arms. Features: `feat_rot816X`, `feat_rmwShiftNAll` `⊆ []`; `feat_vexStoreY` `⊆ [.avx, .avx512f,
.avx512vl]`, `_low` `⊆ [.avx]`; set-level bounds unchanged. No proof reads CR4 or XCR0.

**Witnesses:** `headline_ext_rolcl8_witness` (`rol al, cl`, cl = 9, al 0x81 → 0x03),
`headline_ext_ror8x_witness` (`ror bl, 9`, 0x01 → 0x80), `headline_ext_rolClMem_witness` (`rol
byte [rsi], cl`, cl = 9, stores 2 over 1), `headline_extX_vexStoreY_witness` (`vmovups [rsi],
ymm2`: all 32 bytes become `01..20`, with `deadbeef` at bits 300-331 not stored),
`headline_extX_vexStoreYA_witness` (`vmovaps [rsi], ymm2`, `c5 fc 29 16`) and
`headline_extX_vexStoreYD_witness` (`vmovdqa [esi], ymm2`, `67 c5 fd 7f 16`).

### Counts (EXTEND-ABC §1.7)

`python3 -I test/hw/r4-P4/count.py` (`count.out`): **20 new cells** (`S_rot816X` 8, the narrow
register rotates by `cl`; `S_rmwShiftNAll` 8, the memory rotates by `cl`; `S_vexStoreY` 4, the
`[m256], ymm` stores, of which `vmovaps`/`vmovdqa` are group E operations); **16 cells extended to
every count** (the `imm8` rotates, register and memory); **40 address-size-32 (cell, mode)
variants**, 24 new (memory rotates by `cl` 16, ymm stores 8).

### Statement changes

Statement diff against `cb9cf48` at the stage: base 10,316, head 10,543; changed 8, missing 19,
added 246 (at review round 1: head 10,590, added 293; at review round 2: head 10,585, added 288).
- **Changed 8:** `S_A`, `S_B`, `S_C` (one disjunct each); `upstreamOpM`, `a32ProvedB` (arms);
  `not_extX_ymm_store` (`Ext/VexI7.lean`), now under `(∃ m', src = .mem m') ∨ (aw ≠ .W64 ∧ (aw ≠
  .W32 ∨ m.base = some .rip))`; `not_extX_vmova_out` and `not_extX_upstream_ops` (their two W256
  store conjuncts gain the same hypotheses; now implied by the conjuncts next to them, kept so the
  count and order stay).
- **Missing 19, false for the fixed model** (`57b17a1`): the 16 `*_allOnes_ne` / `*_exact_iff` of
  `KrakenRefinement/Sim/Forms/Rot816/Excluded.lean`, `store_ignores_upper`, `i7_store_step`, and
  `model_rol8_9`. The fixed behaviour is stated by the 16 `*_all` lemmas, `vmov_b_mem_run_y`,
  `vmova_b_mem_run_y` and `model_rol8_9_fixed`.
- **Byte-identical but now coerced:** store run lemmas passing a 128-bit value to `wme_size` now
  elaborate with `setWidth 256`; callers rewrite with `zeroExtend128_256`.

### Shared files (appends, and the guard narrowing above)

`Ext/Set.lean`, `Ext/SetX.lean`, `HeadlineExt.lean`, `HeadlineExtX.lean`,
`Ext/UpstreamOps/{A,BC}.lean`, `Features/{A,BC,Sets}.lean`, `test/headline/Axioms.lean` (146
lines, 25 imports, three `example` sections), `KrakenRefinement.lean` (24 imports). No encoder file
changed, so no new G-enc rows.

### Gate

At the stage head (review round 2, `288f0dc`): `lake build` (2049 jobs); `test/headline/Axioms.lean`
2,554 `ok` lines, empty after filtering; `lake build Lockstep3 HwVec ModelSmoke` (253 jobs).
Earlier: 2047 jobs and 2,533 lines (the base's 2,387 plus 146) at `6b2228e` and `2e80081`;
2,554 at review round 1 (`0f003b8`).

### Not done, and limits

- Hardware: base-register shapes at address size 64 other than `8(%rdi)` have no vector above
  the rotation width (T5 ran them within the bound).
- Not admitted: the ymm stores at address size 16 or rip-relative at address size 32; the
  high-byte rotates `ah`..`bh`.
- Upstream: the I-200/I-201 texts are not posted.

## Stage P3 as landed (memory operands of the hand-written instructions)

**At the head of the stage:** 31 cells, all proved, in five new `S_D` batches (`SseShufM`,
`ShaM`, `VexMovMem`, `EvexMovMem`, `EvexArithMem`), three passes, witnesses through
`headline_extM`. G-enc: `test/genc/r4-P3/check.out` 566 agree, `checkE.out` 675 agree and 1
`both-reject`, `checkI.out` 504 agree and 2 `both-reject` (each under GNU as and LLVM MC); U2's
`test/genc/u2/check.out` 2006 agree and 3 `enc-none,asm-accepts`. Hardware: 31,000 cases,
`unexpected: 0` in each run. Axioms.lean: 102 new `#check_std_axioms` lines (43 + 31 + 28; 90
distinct names). FIPS 180-4 known answers through the memory forms:
`test/hw/r4-P3/sha/ShaKatMem.lean`. The U1 model implements none of these forms (it fails on all
cases), so there was no ACL2 semantics to compare with. **No Kraken defect and no new issue.**

### Cells

Pass 1, 10 cells (`grep -cE "^theorem instrSimM_[A-Za-z0-9]+M : InstrSimForM Enc.encX \(fun"
KrakenRefinement/Manual/Sim/LegacyMem.lean KrakenRefinement/Manual/Sim/VmovMem.lean` gives 6 and
4): `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` with an `m128`
source (xmm0-15), and `vmovd xmm, m32`, `vmovq xmm, m64`, `vmovd m32, xmm`, `vmovq m64, xmm`, at
every address-size-64 operand (the S7 recipe). Kraken has no other memory form of these
operations (no VEX `pshufb`/`palignr`/`pblendw`, no `sha1*`).

### Semantics (SDM transcription, `Manual/DecodeMem.lean`, `Manual/ExecMem.lean`)

`decodeMemM` matches the SDM opcode rows of the memory forms (ModRM.mod ≠ 11), so it never
overlaps `decodeM`; `interceptMemM` uses the same guards as `interceptM`, and `manualStep` tries it
only when `interceptM` gives `none`. `execMemM` reuses the model's accessors (`faultM`'s checks,
which Tables 2-21 and 2-22 list for memory operands too; `x86_effective_addr`; #GP on a length
above 15 or a non-canonical next `rip`; `rme08` for the immediate; `load_bytes_from_ea` /
`store_bytes_to_ea`). The legacy `m128` access checks 16-byte alignment; `vmovd`/`vmovq` none (the
#AC condition is false under `UserMode64`). The SHA functions are U2's.

### Statements changed

- `xstepM_of_not_intercepted` gains `hm : interceptMemM σ = none` (false without it; only
  `Axioms.lean` names it).
- `extMB_cases`, `extMB_cases_legacy` (guards that became false when `S_D` grew): the
  address-size-64 memory forms move to the accepted list; the same forms at address size 32 are
  rejected.
- Definitions that grew: `S_D`, `dB`, `u2Forms` (address size, memory arms; no register encoding
  changed), and later `avxForms` (the `vpternlogd` line), `features` (EVEX `vpsrld` below 512 bits
  lists AVX512VL), `manualStep`, `MemDec` (a `vvvv` field). Every other statement's text is
  byte-identical (`git diff 285a812 -- '*.lean' | grep '^-' | grep -v '^---'`); no line of
  `test/headline/Axioms.lean` is removed.

### What the theorem covers and what it does not (I-130, stores into unmapped pages)

- Misaligned SHA operand: Kraken and the manual semantics fault (#GP, as the SDM says); this AMD
  CPU completes (I-130; 300 `mis` cases `ok/fault/fault`). Kraken's step is `False` there, so the
  proved content covers exactly the aligned operands.
- Misaligned `pshufb`/`palignr`/`pblendw`: all three fault (300 `fault/fault/fault`).
- A `vmovd`/`vmovq` (and pass 2 `vmovdqu32`) store straddling into an unmapped page: CPU and
  Kraken fault, the model completes (its application view has no page faults on a store), 200 `end`
  cases `fault/fault/MANUAL-RUNS` (300 in pass 2). Nothing is claimed there (DESIGN §3). Straddling
  loads fault on all three.

### Hardware vectors (`test/hw/r4-P3/`, written before the proofs)

Pass 1 (`run_p3.sh`): 1,000 cases per form, 10,000: eight operand shapes, all 16 base registers,
`disp32`/`vex3` hints, every immediate in the first 256 cases, every tenth case a probe. Result
`unexpected: 0`: 9,000 `in` cases `ok/ok/ok`; the plain model fails on all 10,000. No-op self-test:
matches Kraken on 215 of 9,000 (`palignr` 114, `pshufb` 95, `pblendw` 6), consistent with no-op
inputs but not checked case by case. G-enc (`check.out`): 566 rows; 560 agreed at pass 1, 6
`enc-none,asm-accepts` (EVEX controls the encoder refused then); 566 at the head. U2's rows: 2004 /
5 at pass 1, 2006 / 3 at the head.

### Witness (`Manual/WitnessMem.lean`)

`headline_extM_m_witness`: `pshufb xmm1, [rsi]` (`66 0f 38 00 0e`), `sha256msg1 xmm11, [rsi]`
(`44 0f 38 cc 1e`), `vmovq [rsi], xmm1` (`c5 f9 d6 0e`), from rsi = 0x600000 and the bytes `01 02 ..
10`: xmm1 = `ff00112233445566778899aabbccddee`, xmm11 = `77c92313a0d64fa36296da462469859f`, stored
`ee dd cc bb aa 99 88 77`, this CPU's values (`test/hw/r4-P3/mw.c`, `mw.out`).

### Checks

The gate passes (`timeout 7200 lake build`; `Axioms.lean` standard axioms only; `lake build
Lockstep3 HwVec ModelSmoke`); pass 1 added 43 `#check_std_axioms` lines and `ConcreteP3`.

### Pass 2: the EVEX `vmovdqu32`/`vmovdqa32` memory forms

**12 cells** (batch `EvexMovMem`, `Manual/Sim/EvexMem.lean`): `vmovdqu32`/`vmovdqa32` ×
128/256/512 × load/store, registers 0-31, by two generic theorems.
- **`disp8*N`:** EVEX scales a one-byte displacement by the access size and the model's
  `x86_effective_addr` does not, so the encoder emits these forms with a 32-bit displacement
  (`memMod aw .long`; both assemblers emit the same under `{disp32}`), and `decodeEvexMem` refuses
  mod = `01`. A restriction of the encoder, not of Kraken's semantics.
- `vmovdqa32` checks alignment (Type E1 #GP), `vmovdqu32` only the #AC condition. The model's
  accessors run at 32 and 64 bytes (the Sail type comment lists at most 16; the Lean functions are
  total). Store bridge up to 64 bytes (`Manual/Sim/EvexMemRun.lean`).
- Hardware (`run_p3e.sh`): 12,000, `unexpected: 0`: 10,800 `ok/ok/ok`; 600 misaligned
  `vmovdqa32` `fault/fault/fault`; 300 `end` loads `fault/fault/fault`, 300 `end` stores
  `fault/fault/MANUAL-RUNS`; the model fails on all; the no-op self-test matches on 0.
- G-enc (`checkE.out`): 676 rows; at pass 2 672 agree, 1 `both-reject` (memory to memory), 3
  `enc-none,asm-accepts`; at the head 675 / 1.
- Witness `headline_extM_em_witness`: `vmovdqu32 xmm17, [rsi]` (`62 e1 7e 08 6f 8e 00 00 00 00`),
  `vmovdqa32 [rsi], xmm1` (`62 f1 7d 08 7f 8e 00 00 00 00`), from zmm17 all ones: zmm17 =
  `100f0e0d0c0b0a090807060504030201` zero-extended, data `ff ee dd .. 11 00` (`ew.c`, `ew.out`).
- Checks: 31 new `#check_std_axioms` lines. (It said 34 until review round 1: pass 2's rename had
  rewritten the three U2 lines `Manual.e_post`, `Manual.e_steps`, `Manual.headline_extM_e_witness`
  into duplicates, dropping the U2 witness from the audit; review round 1 restored them.)

### Pass 3: the EVEX `vprord`, `vpsrld`, `vpternlogd` memory forms

**9 cells** (batch `EvexArithMem`, `Manual/Sim/EvexMemI.lean`): × 128/256/512, a memory last
source (no broadcast), registers 0-31, one generic theorem. Encoder: `vprord` `EVEX.66.0F.W0 72 /0
ib`, `vpsrld` `72 /2 ib` (EVEX at every width), `vpternlogd` `EVEX.66.0F3A.W0 25 /r ib`, 32-bit
displacement. The decoder requires EVEX.R̄ = R̄' = 1 on the `/0`, `/2` forms (review round 1);
other values are not intercepted. Execution: `4·KL` bytes without an alignment check (Type E4),
then U2's SDM functions; Kraken's side is connected through `prord_eq`, `psrld_eq`,
`ternaryLogic_eq_pternlogd`.
- Hardware (`run_p3i.sh`): 9,000, `unexpected: 0`: 8,100 `ok/ok/ok`; 900 `end` probes
  `fault/fault/fault`; the model fails on all. No-op self-test: 377 of 8,100 match (`vpsrld` 315,
  all with an immediate ≥ 32; `vpternlogd` 62, not checked case by case; `vprord` 0).
- G-enc (`checkI.out`): 506 rows, 504 agree, 2 `both-reject` (a memory second source of
  `vpternlogd`, a memory destination of `vprord`).
- Guards that became false: `extMB_cases` and `extMB_cases_evexMem` (the forms move to the
  accepted lists; address size 32 rejected).
- Witness `headline_extM_im_witness`: `vpternlogd xmm1, xmm2, [rsi], 0x96`, `vprord xmm17, [rsi],
  8`, `vpsrld xmm3, [rsi], 4`: zmm1 = `ceb392d182a0d6c08b335cb3daeaba86`, zmm17 =
  `0d100f0e090c0b0a0508070601040302`, zmm3 = `0100f0e000c0b0a00080706000403020` (`iw.c`, `iw.out`).
- Checks: 28 new `#check_std_axioms` lines.

### Not done

- EVEX `disp8*N` forms (not emitted, not intercepted); broadcast forms (not in Kraken's syntax).
- Address size 32 for the 31 cells: encodable, G-enc agrees, not proved (about a day).
- No new independent Python reference for the memory path; the decoder on bytes the encoder never
  emits has no second reference (about half a day).
- AMD CPU only.

## Round 4 as integrated

Integration branch `r4-int`, from main `6b9744c` (round 3); the last commit that changes anything
built is `7869f07`, where the counts below were taken.

### Merge order and hand fixes

| step | commits | what the coordinator did by hand |
|---|---|---|
| U1 | `b40d1c4` … `882a984` (on the branch directly) | nothing |
| F | merge `3ab1478`, then `cb9cf48` | the union merge kept both stages' document titles in this file; `cb9cf48` drops one |
| S | `258d049` … `cbca0e2` (on the branch directly, from `cb9cf48`) | nothing |
| P1, P2, P5 | merges `6ac13f4`, `1f2f5de`, `ddd1107`, then `285a812` | joined the proof lists of `A_not_upstreamOp` and `features_A` (one `]` per stage) and restored the `feat_guard` proof lines of `feat_p1a32` and `feat_p2BtcMR`. No statement changed |
| P4 | merge `e4e9a5b`, then `bfc51ef` | P4's `wme_size` takes `BitVec 256`, and P1's push/pop and P2's `btc` model proofs were written for 128 bits: five lemmas added (`wme_size8_run256`, `wme_size2_run256`, `bits256_setWidth`, `trunc256_setWidth` in `Model/Forms/PushPop/PushM.lean`; `ofInt256_loghead8` in `Model/Forms/P2/BtcMR.lean`) and used in `KrakenRefinement/Model/Forms/PushPop/{PushI,PushM,PopM,M67}.lean` and `KrakenRefinement/Model/Forms/P2/BtcMR.lean`; guard docstrings and list tails joined; `feat_adx`'s proof line restored. Statement diff: 0 changed, 0 missing, 5 added |
| P3 | merge `7869f07` | conflicts only in the root file, `README.md`, this file and `Axioms.lean`, resolved by union |
| docs | this commit | documentation reconciliation; no `.lean` file changed |

### Reconciliation of the stages' lists

The stages listed sentences outside their own sections that their work made stale. Each was
checked against the code and updated in the integration's docs commit (historical text gained a
note rather than a rewrite). The current text of every reconciled statement is in DESIGN.

### Statement changes against round 3

The statement diff `6b9744c` → head: 10,090 declarations at the base, 11,366 at the head; 23
changed, 23 missing, 1,299 added, and 27 changed only by `.Mode_64bit`:

| stage | changed (C) / missing (M) | reason |
|---|---|---|
| U1 | the 27 `.Mode_64bit` statements | the VEX helpers take the processor mode; at `.Mode_64bit` each says what it said |
| U1 | M `dispatch_three_byte_error`, `xstep_none_legacy` | false once the three-byte maps are translated (I-140); replaced by `three_byte_error`, `xstep_none_legacy3` |
| S | C `userInitVal`, `UserMode64.ctrs`, `faultM`, `execM`, `faultM_user`; M `osxsave_gap`, `faultM_user'` | the pin (CR4 `0x620` → `0x40620`, XCR0 `0` → `0x2E7`) and the modelled #UD, by user decision |
| P1, P2, P5, P4 | C `S_A` | appended disjuncts `S_p1`, `S_p1a32`, `S_p2BtcMR`, `S_adx`, `S_rmwShiftNAll` |
| P4 | C `S_B`, `S_C` | appended `S_rot816X`, `S_vexStoreY` |
| P2 | C `btc_mem_reg_not_extX`; C `not_extX_upstream_ops` (its `btc [m], r` conjunct); C `upstreamOpM` (arms) | guards made false by set growth, narrowed |
| P4 | C `not_extX_ymm_store`, `not_extX_vmova_out`; C `not_extX_upstream_ops` (its two ymm-store conjuncts); C `upstreamOpM`, `a32ProvedB` (arms) | the same; the ymm stores |
| P4 | M the 16 `*_allOnes_ne`/`*_exact_iff`, `store_ignores_upper`, `i7_store_step`, `model_rol8_9` | statements of the defects I-6/I-7, false for the fixed model |
| P3 | C `S_D`, `dB`, `u2Forms`, `avxForms`, `features`, `manualStep` | definitions that grew; no register encoding changed |
| P3 | C `xstepM_of_not_intercepted`; C `extMB_cases`, `extMB_cases_legacy` | false without the change once `S_D` grew |

Born in round 4 and changed later in the round (against `cb9cf48`: 28 changed, 21 missing): P5's
five feature bounds (`.adx`), P3's positional `MemDec.mk` terms, and P4's coerced store lemmas.

**The four headline statements are byte-identical.** `git grep -h -E '^theorem
(headline|headline_ext|headline_extX|headline_extM) ' <rev> -- 'KrakenRefinement/*.lean' |
md5sum` gives `7ed498f77e57870c5050e572f60ce90e` at both `6b9744c` and `HEAD`. `RefinementFor`,
`RefinementForM`, `R` and `UserMode64` keep their text; the meaning changed only through
`userInitVal` (stage S) and the grown sets.

### New cells, per stage (counted as EXTEND-ABC §1.7)

| stage | cells | under | other |
|---|---|---|---|
| U1, F, S | 0 | | |
| P1 | 6 | `headline_ext` | 8 (cell, mode) variants at address size 32 |
| P2 | 3 | `headline_ext` | not §1.7 residue |
| P5 | 8 | `headline_ext` | |
| P4 | 20 | `headline_ext` (16 rotates), `headline_extX` (4 ymm stores) | 16 cells extended to every count; 40 address-size-32 variants, 24 of them new |
| P3 | 31 | `headline_extM` (over `xstepM`) | |
| **total** | **68** | 37 under `RefinementFor`, 31 under `RefinementForM` | 32 new (cell, mode) variants; 16 cells extended |

The commands are those of each stage's section. The §1.7 residue went from 25 to 19 after P1 and
to **1** after P4. The one left is `bswap r16`, which Kraken leaves `undefined` and the encoder
refuses (`Sim/Forms/ExtMisc/Bswap.lean`).

### Issues

- **Opened:** I-140 (U1; resolved in the repository); I-160 (S; open, harmless under the pin);
  I-200 and I-201 (P4; fixed locally; upstream texts ready and not posted).
- **Closed:** I-3 (U1, the translator is pinned) and I-131 (S, user decision). I-6 and I-7 are
  fixed locally by I-200/I-201; their upstream issues (rems-project/sail-x86-from-acl2#8, #9) stay
  open.
- **Unchanged:** I-1b, I-9, I-110 and I-111, also at ACL2 `7b6e9d0703`. I-110 no longer blocks
  `btc [m], r` at address size 64 (P2). I-130 is reconfirmed by P3: 300 misaligned SHA cases.
- The issue-id ranges reserved for F (150), P1 (170), P2 (180), P3 (190) and P5 (210) were not
  used. **No Kraken defect was found in round 4.**

### Hardware vectors added this round

| stage | vectors | result | source line |
|---|---|---|---|
| U1 | 11,000 | 10,000 agree, 1,000 agree-#UD | `test/hw/r4-U1/run.out`: `TOTAL 11000: agree 10000 agree-#UD 1000` |
| P1 | 127 | 127 agree | `test/hw/r4-P1/run.out`: `total 127 {'agree': 127}` |
| P2 | 520 | 476 agree, 44 MODEL WRONG (I-110 probes, Kraken fails) | `test/hw/r4-P2/run.out`: the `"classes"` line |
| P5 | 768 | 768 agree | `test/hw/r4-P5/run.out`: the `"classes"` line |
| P4 | 5,264 | `rot/` 2,624 and `rotmodes/` 2,640, all agree | `test/hw/r4-P4/{rot,rotmodes}/run.out`: `classes by tag` |
| P3 | 31,000 | `unexpected: 0`; 27,900 `ok/ok/ok`, 2,300 fault on all three, 300 I-130, 500 stores into an unmapped page that the manual semantics completes (Kraken fails) | `test/hw/r4-P3/run_p3{,e,i}.out`: the `TOTAL` lines (10,000 + 12,000 + 9,000) |
| **total** | **48,679** | | |

Command (prints each source line): `grep -h 'TOTAL 11000: agree' test/hw/r4-U1/run.out; grep -h
'^total' test/hw/r4-P1/run.out; grep -h '"classes"' test/hw/r4-P2/run.out test/hw/r4-P5/run.out;
grep -h 'classes by tag' test/hw/r4-P4/{rot,rotmodes}/run.out; grep -hP '^TOTAL\t\t'
test/hw/r4-P3/run_p3*.out`. For P3 the first `TOTAL` line of each file is the run; the second is the
no-op self-test.

Not counted above: stage S's checks without the CPU (PinCheck 9,800 cases, FaultGrid 131,584
points, `test/hw/r4-S/run.out`); P4's reruns of existing suites (156 VEX.256 store vectors, 45
suites, `test/hw/r4-P4/hwcmp.txt`); F's probe output.

**Rerun at the integration.** P1's and P2's suites were written before P4's `wme_size` change, so
both were rerun on the integrated model: P1's output equals the committed `run.out` apart from the
CPU-name line, `mutate.out` identical; P2 (8 shards instead of 16) has the same lines in another
order and the same classes. The suites of S, P5 and P3 were rerun at head `3317342`: all five exit
0, each identical to the committed `.out` apart from CPU-name and timing lines.

### Gate (at `7869f07`, this worktree)

- `timeout 7200 lake build`: "Build completed successfully (2155 jobs)".
- `timeout 1800 lake env lean test/headline/Axioms.lean`: 2,884 `ok` lines (2,247 at `6b9744c`)
  and 12 `#print axioms` results, every list a subset of `[propext, Classical.choice,
  Quot.sound]`: 2,200 with all three, 319 `[propext, Quot.sound]`, 337 `[propext]`, 28 `[]`.
- `timeout 3600 lake build Lockstep3 HwVec ModelSmoke`: "Build completed successfully (253 jobs)",
  with the two known module-system warnings.

### Known gaps / not done (from every stage's Not-done list)

- **Intel runs.** `bsr r32` with a zero source (DESIGN §3.8) and I-130 needed an Intel run of
  `test/hw/intel-probe/`. *Done on 2026-12-11* on an Intel Core i7-12650H
  (`test/hw/intel-probe/intel-i7-12650h.out`): the zero-source destination is kept, as on AMD, and
  the misaligned SHA forms raise #GP, as Kraken says. Every hardware vector of round 4 ran on one
  AMD Zen 4 only. No CPU-feature value was checked on hardware (F).
- **I-160** stays open; `xstepM` inherits it for the VEX forms the model executes. Harmless under
  the pin.
- **Upstream reports** were drafted and not posted during the round, by user decision: I-200 and
  I-201 (still not posted); the MOVMSKPD/S fix ACL2 master made (U1); I-160 (filed after the
  round, on 2026-12-11, as acl2/acl2#2127).
- **Address size 16** is out everywhere (no Kraken encoding).
- **Address size 32** is not proved for P3's 31 cells (encodable, and the G-enc rows agree; about
  a day), P5's four memory cells,
  `btc [m], r` (false, I-111), and the ymm stores with a `rip` base (no encoding).
- **EVEX forms (P3):** `disp8*N` neither emitted nor intercepted (closed after round 4:
  doc/evidence/disp8n.md); broadcast not in Kraken's syntax;
  no independent decoder reference (about half a day).
- **`btc` (P2):** a memory offset, no or `rip` base, and 8 bits stay excluded; I-110 not fixed.
- **P4:** the high-byte rotates `ah`..`bh` not admitted; base-register shapes other than
  `8(%rdi)` have no vector above the width; no `rotmodes/` vector has masked count 1.
- **Witnesses (P1):** `68 id` at W64 and `66 6A ib` at W16 are not stepped.
- **I-140:** the counterexample is executed only.
- **Stage S:** no whole-step "old pin = new pin" theorem (false in general; the agreement rests on
  the `ctrs` census and PinCheck); the CR4 bits no proved path reads are left 0;
  `Manual/OldPin.lean` has about 75 lines of private copies; the SATISFIABILITY runs of DESIGN
  §5.5/§5.6 and the `satisfiability/` checkers still use CR4 = `0x620`.
- **Evidence not repeated on the fixed model:** `doc/evidence/hw-model.md`'s main run (42,525
  vectors, 436 I-6 MODEL WRONG) was repeated on U1's model but not after P4 (the suites of S, P5 and
  P3 were rerun after P4 and agree).
- **F:** `featuresNeeded` is transcribed from the SDM; per-batch bounds not proved minimal.
- **U1:** the default GitHub URL of `scripts/regen-model.sh` and its `BUILD_ACL2=1` path were not
  exercised; ACL2 was built with SBCL 2.6.11.
- **Docstrings:** several module docstrings of round-1 to round-3 batches still say "the ymm stores
  stay out (I-7)" or that narrow rotates keep a count side condition "(I-6)" (for example
  `Sim/Forms/AddrAny/VexMove.lean`, `Sim/Forms/RmwAny.lean`, `Ext/AddrAny32XWitness.lean`). They
  stay true of their own batch, not of the sets, and were left unchanged.
