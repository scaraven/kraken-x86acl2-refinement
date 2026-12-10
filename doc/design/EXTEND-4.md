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
