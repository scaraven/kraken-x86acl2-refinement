# Extension round 4

Each stage of round 4 has its own "as landed" section below, written by that stage.

Paths: `KR/` = `KrakenRefinement/`, `Out/` = `vendor/x86isa/Out/`, `RUN` = the stage's scratch
directory, which is not in the repository. The logs quoted below are in it.

## Stage U1 as landed

The x86isa model was regenerated at ACL2 master `7b6e9d0703`. The input before was `78cd95edcb`.
The translator now also translates the legacy three-byte maps `0F 38` / `0F 3A`. The proofs
were ported, and the translator is pinned in `vendor/translator/`, which closes I-3. The
main commits on top of `6b9744c`, the ones that change the model, the proofs or the pin, are:

| commit | what |
|---|---|
| `b40d1c4` | `vendor/x86isa` regenerated at ACL2 master, three-byte dispatch still stubbed (input sha256 `ff521e41…`, vendored `237772bc…`) |
| `c371424` | port to it (27 proof-internal statements gain `.Mode_64bit`, below) |
| `b2c624b` | `vendor/x86isa` with three-byte dispatch (input `5bffcc0e…`, vendored `386786d4…`; 77 modules, new `Out/ThreeByteOpcodesDispatch.lean`); `postprocess_model.py` expects 77 files |
| `2c8e1d4` | port to it (two U2 lemmas false, I-140) |
| `ac7635f` | `vendor/translator/` and `scripts/regen-model.sh` |

The other commits are `12a75a0` and the review-round commit (`regen-model.sh` fixes), `f1c8190`
(the raw-byte vectors `test/hw/r4-U1`), `e98a94c` (per-file sha256 lists), the review-round
`ModelSmoke` cases, and documentation (`git log --oneline 6b9744c..` lists them all; `RUN/logs/stmtdiff-r1.txt` is the declaration count at the review round).

The first import was checked before any change. The translator copy at the old ACL2
(`78cd95edcb`) reproduces the round-3 vendored input, sha256 `68e4d98b…`. Differences between
the two imports therefore come from ACL2, not from the toolchain.

### What ACL2 master changed (commit `b40d1c4`)

The method was a function-level diff of the generated Sail, `RUN/tools/sailfns.py
translator-old/output translator/output`. It ignores comments and whitespace; its output is in
`RUN/logs/sailfns-master.txt`. 21 definitions changed and none were added or removed. Two
helpers changed:

* `vex_vvvv_reg_index` (`register_readers_and_writers.sail`) and `rex_byte_from_vex_prefixes`
  (`decoding_and_spec_utils.sail`) now take `proc_mode`.
* Outside 64-bit mode the VEX.vvvv index is zero-extended from 3 bits, and the REX value is 0.
* In 64-bit mode both return what they returned before.

Every caller used to repeat the `n64_bit_mode?` case split itself. ACL2 x86isa now does the split
inside the helpers, and these callers were simplified:

* `x86_blsi`, `x86_andn`, `x86_vandp`, `x86_mulx`, `x86_rorx` and `x86_sarx_shlx_shrx`;
* `x86_vpadd*_vex`, `x86_vpsub*_vex`, `x86_vpcmpeq*_vex` and `x86_vpcmpgt*_vex`;
* `x86_vmovaps_vmovapd_vmovdqa_vex_a/_b`, `x86_vmovups_vmovupd_vmovdqu_vex_a/_b` and
  `x86_vmovddup_vex`.

Each of these is behaviour-preserving in 64-bit mode, the only mode `R` admits.

**A model bug fixed upstream.** `x86_movmskpd_sse` and `x86_movmskps_sse` (`66 0F 50`, `0F 50`)
had ModRM.reg and ModRM.rm swapped, with the GPR destination read from r/m. `x86_vmovmskpd_vex`
and `x86_vmovmskps_vex` had the same swap and also took REX bits outside 64-bit mode. Kraken has
no `movmskps`/`movmskpd`, no proof and no test before this stage mentions them (`grep -rli movmsk
KR test` at `6b9744c` is empty), and it is not an I-number. This stage tested the fix on
hardware (`test/hw/r4-U1`, "Raw-byte vectors" below).

The Lean output shows the same picture (`RUN/tools/leannoise.py . 6b9744c b40d1c4`). After
normalising the backend's fresh names (`v_NNN`, `k_exNNN_`) and the `.sail:line` strings of
asserts, 11 changed files are real: Bit, DecodingAndSpecUtils, Logical, MoveSse, MoveVex,
Multiply, Padd, Pcmp, Psub, RegisterReadersAndWriters and RotateAndShift, the files of the 21
definitions. The other 10 changed files are renaming noise.

### What three-byte dispatch added (commit `b2c624b`)

This is the translator change, described in REGEN-2026-NOTES item 18 inside `local.patch`:

* `config_patterns.only_translate` now includes `three-byte-opcodes-dispatch`, its
  `make-event`, and the three-byte ModR/M and mandatory-prefix helpers of
  `prefix-modrm-sib-decoding`.
* The stub `unimplemented_three_byte_opcode_decode_and_execute` is removed (`opcode_ext.sail`).
* `second-three-byte-opcode-execute` gets a forced unit return type.
* The four `{32,64}-bit-compute-mandatory-prefix-for-0F-{38,3A}-three-byte-opcode` helpers are
  translated through `tr_pe`.
* `manualInterventions.dispatch_creator` also handles this book.
* ACL2's `default-cpuid-flag-fn` is transcribed by hand as `cpuid_flag_fn` (`prelude.sail`,
  with nested ifs and decimal literals).

The dispatch has one `CPUID-FLAG` gate, INVPCID (`66 0F 38 82`, leaf 7 EBX bit 10), and that
gate needs `cpuid_flag_fn`. ACL2's `default-cpuid-flag-fn` (`machine/cpuid.lisp:155`) returns 1
there, and so does the transcription. The MOVBE and ADX gates go through `feature_flag_fn = 1`,
as the rest of the model does (DESIGN §4.4).

Sail diff (`sailfns.py translator/output translator-3b/output`, `RUN/logs/sailfns-3b.txt`):

* 32 definitions added (16 `val` and `function` pairs):
  * `three_byte_opcode_decode_and_execute`, `first_three_byte_opcode_execute` and
    `second_three_byte_opcode_execute`;
  * the eight `*_three_byte_opcode_modr_m_p` / `compute_mandatory_prefix_for_*three_byte*`
    helpers;
  * the four mode-specific mandatory-prefix helpers;
  * `cpuid_flag_fn`.
* 2 removed (the stub).
* 1 changed: `two_byte_opcode_execute` now calls `three_byte_opcode_decode_and_execute`.

The Lean diff shows the same five real files: Auxiliary, OpcodeExt, PrefixModrmSibDecoding,
Prelude and TwoByteOpcodesDispatch. ThreeByteOpcodesDispatch is new. The other 12 changed files
are renaming noise (`leannoise.py . b40d1c4 b2c624b`).

What the model now executes in the three-byte maps, read from `first_three_byte_opcode_execute`
and checked by evaluation in `RUN/logs/adx-probe.out` and
`issues/140-three-byte-maps-translated/after.out`:

| bytes | instruction | model |
|---|---|---|
| `0F 38 F0/F1` (no 66/F2) | MOVBE load/store | executes; a register operand (mod = 3) is #UD |
| `66 0F 38 F6` | ADCX r32/r64, r/m | executes |
| `F3 0F 38 F6` | ADOX r32/r64, r/m | executes |
| `F2 0F 38 F0/F1` | CRC32 | `x86_model_error "CRC32 not modelled"` (ACL2's own stub) |
| any other legacy `0F 38 xx`, `0F 3A xx` | e.g. PSHUFB, PALIGNR, PBLENDW, SHA256* | "Opcode Unimplemented in x86isa!" or #UD |

ACL2 `7b6e9d0703` has no legacy instruction in the `0F 3A` map.

**Kraken operations this makes provable (for stage P5).** These are `adcx` and `adox`
(`.lake/packages/Kraken/Kraken/X64/Syntax.lean:201-202`; the encoder refuses W8/W16,
`KR/Encoder/Core.lean:554-561`). Counted as in EXTEND-ABC §1.7 (operation × width × operand
kind), that is 8 cells: `adcx`/`adox` × W32/W64 × register/memory source. Kraken has no `movbe`
or `crc32` (`grep -n 'movbe\|crc32' …/Syntax.lean` is empty). The model still fails on
`pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1` and `sha256msg2`, so those stay with
U2's hand-written semantics. ACL2 implements none of U2's hand-written instructions, so the
comparison on the U2 vectors that the task asks for, where ACL2 overlaps U2, has nothing to
compare. The U2 suite's model column is in the hardware table below.

### What the port touched

**Statement changes.** `RUN/tools/stmtdiff.py . 6b9744c HEAD` compares every theorem header and
every def/structure text under `KR/`, `KrakenRefinement.lean` and `test/`. At the head of the
review round it finds 10,090 declarations at the base and 10,107 at the head: changed 0,
missing 2, added 19 (the 9 of `KR/Manual` below; 9 in the raw-byte harness
`test/hw/r4-U1/ModelRaw.lean`; `smoke3` in `test/ModelSmoke.lean`). No headline, witness or
guard statement changed.

* **27 statements differ only by `.Mode_64bit`** inserted after `vex_vvvv_reg_index` /
  `rex_byte_from_vex_prefixes`. These are model-level lemmas whose statements name the helper,
  whose arity changed:
  * `KR/Model/Forms/{MemSrc,Vex}/…`, `Model/Lib/Vec67Vex.lean` and `Model/Lib/Vex.lean`
    (`rex_byte_from_vex_eq`);
  * `KR/Sim/Forms/{AddrAny,AddrAny32X,MemSrc,Vex,VexA}/…` (`*_front*`, `mulx_fetch`,
    `shx_fetch`, `vvvv_index`).
  The list is in `RUN/logs/stmtdiff-3b.txt`. They are not byte-identical. They cannot be, because
  the function they mention takes one more argument. At `.Mode_64bit` each says what it said
  before.
* **2 statements are missing because they became false** (I-140): `dispatch_three_byte_error`
  and `xstep_none_legacy`. Both said that the escape byte `38`/`3A` alone makes the model fail.
  MOVBE (`48 0F 38 F0 03`) now executes.
* **9 declarations were added** (`KR/Manual/Sim/LegacyDispatch.lean`, `Legacy.lean`):
  * `first_three_byte_error`, `second_three_byte_error`, `two_byte_three_byte`, `U2Op3`,
    `three_byte_error`, `xstep_none_legacy3`;
  * three `_aux` helpers.
  `xstep_none_legacy3` is `xstep_none_legacy` with `rest` replaced by `opc :: rest` and with
  `hop : U2Op3 esc opc`. `instrSimM_legacyRow`, its only caller, derives `hop` from its own
  `hform`, so its statement and everything above it, `headline_extM` included, are unchanged.
  `three_byte_no_modrm` is unchanged and still proved.

**Proof changes.**

* ACL2 master needed `vex_vvvv_reg_index .Mode_64bit` in 19 files.
* `rex_byte_from_vex_eq` was reproved by unfolding the new helper.
* Three-byte dispatch needed the two Manual files above.
* Nothing else relied on the three-byte model error. The other users of three-byte bytes were
  checked: `test/u2/Guards.lean` and `test/u2/ref/RefCmp.lean` test `decodeM`, the manual decoder,
  not the model. `Ext/NarrowCarry.lean` uses `adcx` only as a classifier rejection, which is set
  level. Before the review round ModelSmoke ran no three-byte instruction; its `smoke3` block
  (Gate, below) now pins them.

**Gate** (the stage's check command; logs `RUN/logs/build-kr-3b2.log`, `axioms-3b.out` and
`smoke-3b.out`):

* `lake build`: "Build completed successfully (1983 jobs)";
* `lake env lean test/headline/Axioms.lean`: 2,250 `ok` lines, every one `[propext,
  Classical.choice, Quot.sound]` or fewer. That is 2,247 at the master port, minus the 2 deleted
  names, plus the 5 new ones;
* `lake build Lockstep3 HwVec ModelSmoke`: "Build completed successfully (253 jobs)", and
  ModelSmoke's original `#guard_msgs` block is unchanged. The review round added a second block,
  `smoke3`, which pins the three-byte maps on ModelSmoke's own start state
  (`initialise_64_bit_mode` with CR4 |= 0x600, not `UserMode64`): ADCX, ADOX and a MOVBE load
  execute with the right result, MOVBE with a register operand is `Fault: (:UD)`, CRC32 is "CRC32
  not modelled", and the opcodes of the six U2 forms, each with and without `66`, register ModRM
  `C1`, no REX/F2/F3, are "Opcode Unimplemented in x86isa!". The exception is `0F 3A 0E` without
  `66` (no such form in the SDM), which is #UD. That covers every encoding `xstepM` intercepts;
  memory operands, REX and F2/F3 variants are not run. The lemmas of
  `KR/Manual/Sim/LegacyDispatch.lean` only say that these opcodes fail; which failure they reach
  is pinned by this block, so a regeneration that turned an intercepted one into #UD would fail
  the gate.

### Hardware suites and lockstep on the new model

All 44 suite scripts of `test/hw` were rerun on this host against the U1 build. That covers
every `test/hw/*/run*.sh` and `*/*/run*.sh`, `repro/repro.sh` and `t4/issues/run.sh`; the main
run `test/hw/run.sh` and `results3a20/jobs.sh` are treated separately below. The driver is
`RUN/hwrerun.sh`, and each output is `RUN/hw/<suite>.out`. `RUN/tools/hwcmp.sh`
(`RUN/logs/hwcmp.txt`) diffs each output with the stored output named in its script's usage line,
after masking the work-directory paths and timings. Where an output differs, `RUN/tools/cmpcls.py
STORED NEW` compares the stored and new `cmp.jsonl.gz` row by row (class counts, and rows whose
class or model outcome differs).

| result | suites |
|---|---|
| output identical to the stored one (39) | `addr32`, `bt`, `e1`, `movmi32`, `narrow`, `narrowri`, `rep`, `repro`, `rot816` (448 `-in` agree, 247 MODEL WRONG I-6), `s1`, `s1/run_bmi2`, `s2`, `s3`, `s4` (90 MODEL WRONG I-6), `s4b`, `s5`, `s5/mulx`, `s5/vpaddd`, `s7`, `s7/vec` (30 `gp-I9`), `shift2`, `sse`, `sse/arith` (both), `sse/mem` (128 I-9), `t2/a32` (90 `gp-I9`, 20 I-7), `t2/vec` (84 `gp-I9`, 28 I-7), `t3`, `t3/p2`, `t3/p3`, `t4` (9 MODEL WRONG: I-110, I-111), `t5`, `u2` (26,000: CPU = Kraken = `xstepM`, the model fails on all), `u2/align`, `unary2`, `vex`, `vex/mem` (108 I-7), `vex/run_mulx`, `vex/run_padd` |
| same class counts; the text differs only in dictionary order or shard count (3) | `t1` (3,697 agree; the stored run used 12 shards, this one the default 4), `s6` (6,519 agree, 260 `kraken-undefined`), `s6/hint` (1,014 agree) |
| differs as already documented (1) | `extmisc`: 50 agree and 4 KRAKEN WRONG. The stored `run.out` predates the lean-sail bump (3 `bts` MODEL WRONG, I-8). The new output equals `test/hw/s3/rerun-extmisc.out` byte for byte, and `cmpcls.py` against `s3/rerun-extmisc-cmp.jsonl.gz` finds 0 differing rows |
| writes into the repository (1) | `t4/issues/run.sh` rewrote `test/hw/t4/issues/i110.out` and `i111.out` with identical contents (`git status` is clean) |

So on every vector of the instruction-form suites, the model's outcome under the U1 model equals
its outcome under the round-3 model.

**Lockstep3** (`RUN/ls3rerun.sh`). The runs used the README's commands with 16 jobs: random,
`run.py forms --nstates 12 --k 10`; directed, `--directed --perclass 12 --k 10`.

Both runs were repeated on the round-3 model from the main checkout at `6b9744c`, with the same
commands and output only to RUN. Every result row matches, apart from its `ms` timing:

| run | runs (U1 / round 3) | rows that differ apart from `ms` | U1 totals |
|---|---|---|---|
| random (90 forms) | 3,228 / 3,228 (+4 not run, I-2) | 0 | 35,424 Kraken steps; `b_fail` 0, `failures` 0, `bad_runs` 0, mirrors 0 differ |
| directed (44 forms) | 11,196 / 11,196 | 0 | 114,810 Kraken steps; `b_fail` 0, `failures` 0, `bad_runs` 0 |

The summaries are in `RUN/ls3/summary-{random,directed}{,-old}.md`, and the row comparison is in
`RUN/ls3/rowcmp.txt`.

Against the stored `test/lockstep3/results/forms.md` and `directed.md`, every count is equal
except two:

* `c_demonic`: 5,365 against the stored 5,378, and 32,578 against 32,721;
* `block_equal`, which the upstream-Kraken port redefined.

The round-3 model gives the same two values as U1, so both come from changes in Kraken and the
harness since those files were stored, not from the model.

`lake env lean test/lockstep3/Axioms.lean`: 21 lines, each with at most `[propext,
Classical.choice, Quot.sound]` (`RUN/ls3/axioms.out`).

**3a2085219b runs** (`test/hw/results3a20/jobs.sh`): all six lean jobs printed `exit 0`.

* Hardware vectors: `cmp.jsonl.gz` is equal row by row to the stored one, 9,097 `agree`
  (xmss_verify 9,000, memcpy 52, memset 45).
* `summary.txt` differs only in the `ms` timings.
* The lockstep rows differ only in `ms`, `c_demonic` and the block-check counts. These are the
  same fields as above, but this suite was not rerun on the round-3 model.

**ModelSmoke**: `lake build ModelSmoke` passes, and its `#guard_msgs` fixes the output of all six
cases, so the output is unchanged.

**Main run** (`test/hw/run.sh RUN/hwmain RUN/llvm.json 12`; log `RUN/logs/hwmain.out`). It used
the `llvm.json` copy with the sha256 that `doc/evidence/hw-model.md` names (`94b017bd…`, taken
from an earlier stage's scratch directory), so no leanVM checkout was needed. Result:
`{"agree": 42088, "COMMON-MODE": 1, "MODEL WRONG": 436}`, the stored `test/hw/results/classes.json`
exactly. `cmpcls.py test/hw/results/cmp.jsonl.gz RUN/hwmain/cmp.jsonl.gz`: 42,525 rows each,
none only on one side, 0 rows whose class or model outcome differs. The class counts of the three
mutation runs (`mut-flag`, `mut-store`, `mut-rip`) equal the stored ones
(`RUN/logs/hwmain-cmpcls.txt`).

### Raw-byte vectors for the changed instructions (`test/hw/r4-U1/`)

The encoder-based suites above cannot emit MOVBE or (V)MOVMSKPS/PD (Kraken has neither) and
emit no ADCX/ADOX yet (stage P5). `test/hw/r4-U1/run.sh` therefore runs raw bytes:
`gen.py` draws random GPRs, rflags and a 64-byte data block, `ModelRaw.lean` runs the vendored
model on them (the set-up of `test/ModelSmoke.lean`), `runner.c` runs the same bytes on this CPU,
and `compare.py` compares the 16 GPRs, rip, rflags (CF PF AF ZF SF DF OF) and the data block.
The (V)MOVMSK cases first load the XMM/YMM source with (V)MOVDQU from the data block (two
instructions). 22 forms × 500 cases, seed 4; output `test/hw/r4-U1/run.out`:

| model | forms | result |
|---|---|---|
| U1 (this head) | MOVBE load/store × 16/32/64 bits, ADCX/ADOX × 32/64 × reg/mem, MOVMSKPS/PD, VMOVMSKPS/PD × 128/256 (20 forms) | 10,000 agree |
| U1 | MOVBE with a register operand (mod = 3), 32/64 bits (2 forms) | 1,000 agree-#UD (model `Fault: (:UD)`, CPU SIGILL) |
| round 3 (`6b9744c`, main checkout) | the 16 three-byte forms | 8,000 model errors ("not in translated slice") |
| round 3 | the 6 (V)MOVMSK forms | 2,864 DIFFER, 136 agree (the swapped ModRM fields; every one of the 136 agreeing cases has ModRM.reg = ModRM.rm, where the swap is invisible unless the REX/VEX extension bits differ) |

Self-test: with every instruction byte replaced by NOP on the CPU, all 10,000 completing cases
differ from the model. So ACL2 master's MOVMSKPS/PD fix is confirmed on hardware, and the model's
ADCX/ADOX, which stage P5 will prove against, agree with this CPU on 4,000 random cases.

### Issue status on ACL2 master

| issue | rerun | changed by ACL2 master? |
|---|---|---|
| I-1b (model errors on a non-canonical RSP) | `issues/1-noncanonical-control-transfer/XRet.lean`: output identical to the vendored-model block of `repro.out` | no |
| I-6 (narrow rotate by count > width) | `test/c2-aluImm/RolI8Finding.lean` still checks; `rot816`, `s4` MODEL WRONG counts below | no |
| I-7 (VEX.256 store) | `vex/mem/run_vexmem.sh`, below | no |
| I-9 (misaligned `movaps`/`movdqa`) | `sse/mem/run_mem.sh`, `sse/arith/run_arith_mem.sh`, `s7/vec`, `t2/vec`, `t2/a32`, below | no |
| I-110, I-111 (`btc [m], r`) | `t4/issues/run.sh` (`i110.out`, `i111.out`) and `t4/run.sh`, below | no |
| I-140 (new) | `issues/140-three-byte-maps-translated/` | introduced by three-byte dispatch; resolved in the repository |

None of the functions behind these issues is among the 21 changed definitions: `rotate_and_shift`
changed only in `x86_rorx`/`x86_sarx_shlx_shrx`, and `move_vex` only in register-index plumbing.
The reruns agree with that.

### Per-file sha256 (DESIGN §4.4 item 4)

`doc/evidence/x86isa-input-sha256.txt` (the generated Lean, `RUN/regen-3b/lean7/out`) and
`doc/evidence/x86isa-vendored-sha256.txt` (`vendor/x86isa`) list the sha256 of all 78 files.
Each is exactly the `sha256sum` output that `scripts/import-model.sh` hashes, so
`sha256sum doc/evidence/x86isa-*-sha256.txt` prints `5bffcc0e…` and `386786d4…`, the two
aggregates in `vendor/x86isa/PROVENANCE`. To check the vendored tree:
`(cd vendor/x86isa && sha256sum -c ../../doc/evidence/x86isa-vendored-sha256.txt)`.

### The translator pin (I-3)

`vendor/translator/`:

* `PROVENANCE`: upstream commit `0c6c023`, ACL2 `7b6e9d0703`, the generated-Sail sha256, the
  ACL2 build commands, Sail 0.20.3;
* `local.patch`: `git diff 0c6c023..195688b` of the stage's translator worktree, sha256
  `f9d8f71f…`. It is the 2026 changes as found, plus scripts made location-independent, plus
  three-byte dispatch;
* `nothreebyte.patch`: the input of `b40d1c4`;
* `scripts-2026/`;
* `config.toml.in`.

`scripts/regen-model.sh ACL2_DIR WORKDIR` stops unless the ACL2 checkout is at the pinned commit
and `sail --version` is the pinned `Sail 0.20.3` (`ALLOW_UNPINNED=1` turns both into warnings).
It clones the translator, checks out the pin, applies the patch and starts an ACL2 server. It then translates, type-checks and generates the Lean, imports
into `WORKDIR/vendored`, and compares hashes and files with `vendor/x86isa`.

Run from a `git archive` of the stage's head on the stage's ACL2 build, with
`TRANSLATOR_UPSTREAM=/home/devops/riscv-fuzz/sail-x86-from-acl2`, a clean clone, it printed
(`RUN/logs/regen-clean3.log`):

```
sail sha256     75666166fddb7f5c76f048a60b0bdcbd8f615f80957450909f83c7caa1d247ae (vendor/translator/PROVENANCE: 75666166fddb7f5c76f048a60b0bdcbd8f615f80957450909f83c7caa1d247ae)
input sha256    5bffcc0e5e23fc754b9deaee2208ebf6d0c6bc1c4cd7c085e6d6b308ee0c33da (vendor/x86isa/PROVENANCE: 5bffcc0e5e23fc754b9deaee2208ebf6d0c6bc1c4cd7c085e6d6b308ee0c33da)
vendored sha256 386786d4363a125edf31f15b42fa6b2ac2dfff8ef00903570e957a7552ccd5d0 (vendor/x86isa/PROVENANCE: 386786d4363a125edf31f15b42fa6b2ac2dfff8ef00903570e957a7552ccd5d0)
REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte
```

After the pin checks were added (review round) the same run printed the same four lines again
(`RUN/logs/regen-clean-r1.log`), and on the old ACL2 checkout (`78cd95edcb`) the script stopped
with `error: ACL2 at 78cd95ed…, pinned 7b6e9d07… (set ALLOW_UNPINNED=1 to continue anyway)`
before cloning anything (`RUN/logs/regen-wrongpin-r1.log`). Only a local clone of the
translator was used as `TRANSLATOR_UPSTREAM`; the default GitHub URL was not exercised.

The ACL2 build itself is not part of the script's default path; `BUILD_ACL2=1` runs the two
build commands of PROVENANCE. The run did not exercise that path. The stage built ACL2 once by
hand with exactly those commands (`RUN/logs/acl2-make.log`, `cert.log`).

### Docs outside this stage's sections that are stale (for the coordinator)

CONTEXT limits this stage's DESIGN/README edits to §4.4, §7 I-3 and its own bullet. These
sentences elsewhere now disagree with the model:

* DESIGN.md:24 (pins table): the model is still "ACL2 `78cd95e` → translator (**uncommitted**,
  §4.4)" with input sha256 `68e4d98b…`; now ACL2 `7b6e9d0703`, `vendor/translator/`, input
  `5bffcc0e…`.
* DESIGN.md:321: "76 modules in `Out/`"; now 77 (`ls vendor/x86isa/Out | wc -l`).
* DESIGN.md:504: PSHUFB "x86isa model-errors (REGEN item 18)"; it still model-errors, but
  because ACL2 has no PSHUFB ("Opcode Unimplemented"), not because of item 18.
* README.md:477: lists legacy three-byte-opcode instructions among those the model does not
  implement; MOVBE, ADCX and ADOX now execute.
* Round 4 exceptions to statement byte-identity: the 27 statements that gain `.Mode_64bit`
  ("What the port touched") are a third kind, besides CONTEXT's (a) and (b).

### Not done

* No new forms were proved (adcx/adox are stage P5).
* The I-140 counterexample (the two deleted lemmas are false) is executed evidence: the
  `smoke3` block of `test/ModelSmoke.lean` in the gate and `issues/140-…/after.out`; there is no
  Lean theorem that MOVBE takes no error arm. Proving one means evaluating
  `first_three_byte_opcode_execute` on concrete bytes in the kernel or symbolically through the
  fetch and ModRM lemmas, roughly the cost of one P5 `adcx` front lemma.
* Nothing was reported upstream: neither the MOVMSKPD/S fix nor anything else (the user's
  decision).
* The ACL2 image was built with SBCL 2.6.11 (`~/.local/sbcl`), the Lisp of the existing image,
  not `/usr/bin/sbcl` 2.2.9 as the task text says.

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

## Stage P2 as landed (`btc [m], r` at address size 64)

**Scope.** `btc [b + ix + e], r` (`0F BB /r`, a memory destination with a register bit offset)
at address size 64, widths 16, 32 and 64, with a register base: 3 cells, batch `S_p2BtcMR`
(appended to `S_A`, so covered by `headline_ext` and `headline_extX`). These are the 3 cells
stage T4 left out (EXTEND-3, "Stage T4 as landed"). They belong to an operation only upstream
Kraken has, so they are not §1.7 residue cells.

**The model and Kraken access different bytes (I-110). Where Kraken has a step, the memory still
agrees.** The model (`x86_btc_0f_bb`, `vendor/x86isa/Out/Bit.lean:285`) reads and writes the
one byte at `ea + floor(off / 8)`. Kraken (`.btc`, `.mem a, .regOrMem (.reg _)`) loads and stores
the `w`-bit word at `ea + floor(off / w) * (w / 8)`, with bit `off mod w` toggled. Here `off` is
the offset register at the operand width, read as signed. Kraken steps only when all `w/8` bytes
are in `dmem`. `MemAgree` then makes them canonical and present in the model memory. The model's
byte is one of them: `btc_byte_addr` proves its address is the word address plus `btcBit / 8`.
`btc_byte_range` proves that canonicity implies the model's signed-range check, so the model
raises no EFFECTIVE-ADDRESS-ERROR. The model therefore completes, and
`Model.P2.wrN_one_btc` proves that its one-byte store gives the same memory as Kraken's word
store of the toggled word. The other bytes of the word are unchanged on both sides. CF is the old
bit on both sides (`btc_byte_bit`: `off mod 8 = (off mod w) mod 8`). Kraken's ZF is kept, the
model's is unchanged, and Kraken leaves the other flags undefined. The model is more permissive
only where Kraken fails: a word that straddles into an unmapped page. There Kraken's step is
`False` and the refinement holds vacuously. So **no admitted disagreement was found and no
issue was opened (I-180.. unused)**. I-110 stays open as a model defect against the CPU (its
README has a Stage P2 note).

**Proof.** The proof is generic in `w` (W16, W32 or W64) and over `UserMode64`. No CR4 or XCR0
constant is unfolded.
- `Model/Forms/P2/BtcMR.lean`: `rmw_btc_bb_run` runs `two_byte_opcode_execute … 0xBB` to the
  one-byte store and the `btFlags` update. `wrN_one_btc` is the byte-to-word reconciliation.
- `Sim/Forms/P2/BtcMRK.lean`: Kraken's step (`btcmr_all`), plus the address, bit and range lemmas.
- `Sim/Forms/P2/BtcMR.lean`: `instrSim_btcMR w` (`InstrSimFor Enc.enc (BtcMR w)`) and
  `instrSim_p2BtcMR`. The offset register's value moves between `BitVec (8 * wsz w)` and
  `BitVec w.bits` with `BitVec.cast`.
- `Sim/Forms/P2/{Classify,Sound}.lean`: the Boolean classifier `p2BtcMRB` and its soundness proof.
- `Ext/P2BtcMR.lean`: the `S_ext` embedding, a three-instruction program and `p2BtcMRB_rejects`.
  The rejected forms are W8, a memory offset, address size 32, no base, a `rip` base, the imm8 form
  and a register destination.

**Guard narrowing (the one statement whose text changed; the definitions `upstreamOpM` and `S_A`
grew as described here and under "Scope", which changes the meaning of every statement that
mentions `upstreamOpB`, `S_A`, `S_ext` or `S_extX` without changing its text).** The arms
`.regular .W64 .W16/.W32/.W64 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _)))` were added
to `upstreamOpM`'s `false` list, next to T4's imm8 arms. `Reg w` at W16, W32 and W64 has only the
constructor `.low`, so the arms are exactly the proved cells. Two statements became false and were
replaced by narrower true statements:
- `btc_mem_reg_not_extX` keeps its name. It said `∀ m r, ¬ S_extX (… (.btc (.mem m) (.regOrMem r)))`
  and now says `∀ m m', ¬ S_extX (… (.btc (.mem m) (.regOrMem (.mem m'))))`.
- The same change was made in the matching conjunct of `not_extX_upstream_ops`, which still has
  its other conjuncts unchanged.

Nothing else lost its exclusion. Address size 32 (`btc_mem_aw_not_extX`; I-111), no register base
(`btc_mem_nobase_not_extX`) and W8 (the `w = .W8` conjunct) are each still excluded by their own
unchanged conjunct. The narrowed `btc_mem_reg_not_extX` is now implied by the existing conjunct
`∀ d m, ¬ S_extX (… (.btc d (.regOrMem (.mem m))))`. It is kept so that the theorem's name and the
number of conjuncts stay the same. The text of every other pre-existing statement is
byte-identical. To check, `git diff cb9cf48 -- '*.lean' | grep -E '^-.*(theorem|∀)'` prints
exactly the two old statement lines. The broader `git diff cb9cf48 --diff-filter=M | grep '^-' |
grep -v '^---'` also lists: docstring and Markdown lines (module docstrings of `Ext/T4BtcM.lean`,
`Ext/UpstreamOps.lean` and `Ext/UpstreamOps/Guard.lean`, the `t3_not_upstreamOp` docstring in
`Ext/UpstreamOps/A.lean`, the old docstring of `btc_mem_reg_not_extX`, and the "Handling"
paragraph of `issues/110-*/README.md`); the two proof lines of `btc_mem_reg_not_extX`
(`intro m r h` and the `cases aw <;> cases w <;> cases r …` line); and three tail lines rewritten
by appends: `bitCountAny32_not_upstreamOp]` (`Ext/UpstreamOps/A.lean`), `feat_bitCountAny32]`
(`Features/Sets.lean`) and the last `… (.imm _)) => false` arm of `upstreamOpM`
(`Ext/UpstreamOps/Guard.lean`), each followed by the new entries.

**Hardware (`test/hw/r4-P2/`, written before the proof).** `gen.py` writes `cases.tsv` with 520
cases (494 before the proof; 26 added in review round 1, appended after the original rows).
`run.sh` reuses stage T4's `RunT4.lean` and `summarize.py`. The run was on this CPU only (AMD
EPYC 9254; there is no Intel run), with `test/hw/r4-P2/run.sh WORKDIR 16` (16 shards, the
default), and the output is in `run.out`, `cmp.jsonl.gz` and `mutate.out`. A second run with the
same command reproduced all three files byte for byte.
- The families are fixed offsets including ±2^(w-1) (`p2mr`), seeded random offsets (`p2rnd`),
  addressing shapes (`p2sh`), page-crossing words (`p2pg`), a canonical high base wrapping
  (`p2wrap`), straddles into an unmapped page (`p2um`) and non-canonical addresses (`p2nc`).
  Added in round 1: words that end on the last mapped byte before an unmapped page or start on
  the first mapped byte after one, at every width (`p2edge`, 18), and a non-canonical base whose
  word is canonical and mapped (`p2ncb`, 2 at W32 and 6 at W64; impossible at W16, whose
  ±2^15-bit offsets reach only ±4 KiB, and no page that close to the non-canonical range can be
  mapped).
- 476 cases agree and 44 are MODEL WRONG.
- All 395 in-range vectors agree, with CPU, Kraken and model all completing.
- In all 125 probe vectors the CPU faults and Kraken fails.
  - 81 of these agree, because the model also faults.
  - 44 are I-110 cases (`p2um`: 4 at W16, 12 at W32, 28 at W64), where the model completes.
- The mutation self-test caught every mutated vector: stores 395/395, and one flipped defined
  flag (CF, ZF or DF in rotation) 395/395. The CF/ZF/DF split (128/124/143 in `mutate.out`)
  follows the row order, which depends on the shard count; with another SHARDS value only the
  totals reproduce.
- Counts:
  - `grep -vc '^#' test/hw/r4-P2/cases.tsv` = 520.
  - The `classes` line of `run.out` gives `{"agree": 476, "MODEL WRONG": 44}`.
  - The per-family table of `run.out` gives the rest.

**Witness.** `headline_ext_p2BtcMR_witness` (`Ext/P2BtcMRWitness.lean`) runs Kraken through
`headline_ext` on three instructions:
- `btc word [rsi], cx` with cx = −1, which lands in the word below `rsi`;
- `btc dword [rsi+4], edx` with edx = 33, which lands in the next dword;
- `btc qword [rsi+r8*2], rbx` with rbx = −52.

The bytes are `66 0f bb 0e | 0f bb 56 04 | 4a 0f bb 1c 46`, checked with GNU `as`/`objdump`
(`test/hw/r4-P2/wit/w.s`, `w.objdump`). The final memory was computed independently from the SDM
rule by `test/hw/r4-P2/wit/w.py`, with output in `w.out`.

**Counts.**
- Cells (EXTEND-ABC §1.7): 3 new.
  - Command: `grep -c '^def btcMR.*B : Instr' KrakenRefinement/Sim/Forms/P2/Classify.lean` = 3.
  - All 3 are under `RefinementFor` (`headline_ext`, `headline_extX`).
  - They are not §1.7 residue cells, so the residue count does not change.
- `Axioms.lean` checks 25 new declarations, all with axioms among `propext`, `Classical.choice`
  and `Quot.sound`. The 25 are the `#check_std_axioms` lines after the "Round 4, stage P2"
  comment in `test/headline/Axioms.lean`.
- Hardware vectors: 520, as above.
- G-enc: the encoder is unchanged, so there are no new rows. Its `0F BB /r` arm was already
  covered by G-enc.

**Files.**
- New:
  - `KrakenRefinement/Model/Forms/P2/BtcMR.lean`;
  - `KrakenRefinement/Sim/Forms/P2/{BtcMRK,BtcMR,Classify,Sound}.lean`;
  - `KrakenRefinement/Ext/{P2BtcMR,P2BtcMRWitness}.lean`;
  - `test/hw/r4-P2/{gen.py,cases.tsv,run.sh,run.out,cmp.jsonl.gz,mutate.out}`;
  - `test/hw/r4-P2/wit/{w.s,w.objdump,w.py,w.out}`.
- Appended to:
  - `Ext/Set.lean` (`S_A`), `HeadlineExt.lean`, `Ext/SetX.lean` and `Ext/UpstreamOps/A.lean`;
  - `Features/{A,Sets}.lean`, `test/headline/Axioms.lean` and `KrakenRefinement.lean`.
- Changed: the guard in `Ext/UpstreamOps/Guard.lean` and `Ext/UpstreamOps.lean`, as above.
- Docs: this section, the README Round 4 bullet, and notes in `issues/110-*/README.md` and
  `issues/111-*/README.md`.

**Not done.**
- `btc [m], r` at address size 32 (I-111: the model does not wrap the byte address at 32 bits,
  so the form is false there).
- `btc` with a memory offset, with no register base or a `rip` base, and at 8 bits. Each stays
  excluded by its own conjunct of `not_extX_upstream_ops`, and `p2BtcMRB_rejects` shows that the
  classifier rejects them.
- I-110 itself is not fixed. Fixing it is a model change, which belongs to stages U1 and P4.

**Left for the coordinator.** Present-tense text outside this stage's doc remit still says
`btc [m], r` is unproved or in no set:
- `README.md`, issue table row I-110: "`btc [m], r` is in no set";
- `doc/DESIGN.md` §4.3 "Encoder arms for unproved forms" (lines 1306-1307): the `btc [m], r` arm
  "stays outside every set";
- `doc/DESIGN.md` §7 I-110: "`btc [m], r` is not proved ... and stays out of every set";
- `doc/PORT-KRAKEN-MAIN.md:46`: "the forms still named in `not_extX_upstream_ops` (among them
  `btc [m], r` ...)".
After P2, `btc [m], r` at address size 64, widths 16, 32 and 64, with a register base is in
`S_A`; the forms still excluded are address size 32 (I-111), no or `rip` base, 8 bits and a
memory offset.
