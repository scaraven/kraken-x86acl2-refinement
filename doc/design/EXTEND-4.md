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

The per-batch bounds are not claimed minimal; the tightness evidence is the five proved
`*_attained` theorems for the set-level bounds.

What this says about the extension sets: `S_ext` needs only BMI1, LZCNT and POPCNT (the
bit-count batches `S_bitCount`, `S_addrAny`, `S_bitCountAny32`); BMI2 enters with `S_C` (in
`S_extX` only). A program `headline_extX` covers needs at most BMI1, LZCNT, POPCNT, BMI2, AVX,
AVX2 (`features_extX_low` with `usesHighVex_of_encodable`); an `S_extX` instruction with a VEX
operation on xmm/ymm16-31 would also need AVX512F and AVX512VL, but it is not `Encodable` under
`Enc.encX`, so no headline theorem covers it. A program `headline_extM` covers needs at most every
feature here but ADX (`features_extM`, no hypothesis needed), AVX512F/AVX512VL coming from the
EVEX operations of `S_D` on any register. ADX is needed by no proved instruction (true at this
stage; see the note below). DESIGN §3.8 points here.
(Stage P5 changed this: `adcx`/`adox` are in `S_ext` and need ADX; the table above is regenerated
with `python3 -I test/features/table.py`; see "Stage P5 as landed".)
(Integration note, 2026-12-11: the table above was regenerated again at the integration head
with `python3 -I test/features/table.py`. Stages P1 (`feat_p1`, `feat_p1a32`), P2
(`feat_p2BtcMR`), P4 (`feat_rmwShiftNAll`, `feat_rot816X`, `feat_vexStoreY`,
`feat_vexStoreY_low`) and P3 (`feat_sseShufM`, `feat_shaM`, `feat_vexMovMem`,
`feat_vexMovMem_low`, `feat_evexMovMem`, `feat_evexArithMem`) each appended rows, 13 in all, so it
has 93 rows. No set-level bound changed after P5: the new batches need no feature outside the
bounds already proved.)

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
(Integration note, 2026-12-11: these counts are the stage's own. At the integration head, after
P5, P1, P2, P4 and P3 appended batches, the same commands give 105 theorems in `A`, `BC`, `D`,
`Sets` (68 per-batch: `S_A` 38, `S_B` 4, `S_sse` 1, `S_C` 11, `S_D` 14; 12 per-batch `_low`; 1
`feat_xmss3a20`; 12 `features_*` bounds; the 5 `*_attained`; `vpaddd_xmm16_extX`; P5's
`adcx_ext_adx` and 5 `*_adx_attained`), 3 in `Defs.lean` and 4 in `Enc.lean`, 112 in all; 123
`#check_std_axioms KrakenRefinement.Features.` lines in `Axioms.lean` naming 112 distinct
theorems, all of them (the set-level bounds are re-audited by the stages that grew them:
`features_extM` 5 times, `features_D` 4); `test/features/table.py` prints 93 rows. The batch
counts are the disjuncts of `S_A`, `S_B`, `S_C`, `S_D` (`sed -n '/^def S_A/,/^$/p'
KrakenRefinement/Ext/Set.lean | grep -o '∨' | wc -l`, and the same for the others).)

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

## Stage S as landed (the fixed state is Linux's CR4.OSXSAVE/XCR0; I-131 closed)

User decision (2026-12-10): the main statements may change so that the pinned machine state is
the one a Linux process sees. The headline statements (`headline`, `headline_ext`,
`headline_extX`, `headline_extM`) keep their text byte for byte; what they mean changes through
`userInitVal` (inside `UserMode64`, inside `R`) and, for `headline_extM`, through `faultM`.
No new cells. No Kraken defect. One new model issue (I-160).

### Where the XCR0 value comes from

`test/hw/r4-S/xgetbv.c` (run by `test/hw/r4-S/run.sh`, output in `run.out`) on the reference host
(AMD EPYC 9254, Linux 7.0.0-42-generic): `XCR0 = 0x2e7` (x87, SSE, AVX, opmask, ZMM_Hi256,
Hi16_ZMM, PKRU), equal to the supported mask CPUID.(0DH,0):EAX; CPUID.01H:ECX.OSXSAVE = 1 (so
CR4.OSXSAVE = 1). The task expected 0xE7 or 0x2E7; the measured value is used. A host whose
kernel enables other state (e.g. no AVX-512 state, XCR0 = 0x7) is a different instance; the
theorems do not speak about it (DESIGN §3.3).

### Before and after (every changed definition, verbatim)

`KrakenRefinement/Statement/Defs.lean`, `userInitVal`, one arm (all other arms unchanged):

```lean
-- before (cb9cf48)
  -- CR0 = PE MP ET NE WP AM PG; CR4 = PAE OSFXSR OSXMMEXCPT
  | .ctrs => #v[0x8005_0033, 0, 0, 0, 0x620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
-- after
  -- CR0 = PE MP ET NE WP AM PG; CR4 = PAE OSFXSR OSXMMEXCPT OSXSAVE; ctrs[16] = XCR0 = 0x2E7
  -- (x87 SSE AVX opmask ZMM_Hi256 Hi16_ZMM PKRU: `xgetbv` on the reference host, DESIGN §3.3)
  | .ctrs => #v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7]
```

`KrakenRefinement/Manual/Exec.lean`, `faultM` (and the new `xcr0Need`; `execM` now passes
`cr[16]`):

```lean
-- before
def faultM (d : MDec) (cr0 cr4 : BitVec 64) : Bool :=
  -- #NM: CR0.TS (bit 3)
  cr0.getLsbD 3 ||
  -- #UD (legacy SSE only): CR0.EM (bit 2) = 1 or CR4.OSFXSR (bit 9) = 0
  (d.enc = .legacy && (cr0.getLsbD 2 || !cr4.getLsbD 9)) ||
  -- #UD: CPUID feature flag 0
  feature_flags_fn (features d) == 0
-- after
def xcr0Need (d : MDec) : BitVec 64 :=
  match d.enc with
  | .legacy => 0
  | .vex => 0x06
  | .evex => 0xE7

def faultM (d : MDec) (cr0 cr4 xcr0 : BitVec 64) : Bool :=
  -- #NM: CR0.TS (bit 3)
  cr0.getLsbD 3 ||
  -- #UD (legacy SSE only): CR0.EM (bit 2) = 1 or CR4.OSFXSR (bit 9) = 0
  (d.enc = .legacy && (cr0.getLsbD 2 || !cr4.getLsbD 9)) ||
  -- #UD (VEX/EVEX only): CR4.OSXSAVE (bit 18) = 0 or XCR0 lacks a required state component
  (d.enc != .legacy && (!cr4.getLsbD 18 || xcr0 &&& xcr0Need d != xcr0Need d)) ||
  -- #UD: CPUID feature flag 0
  feature_flags_fn (features d) == 0
```

Sources of the masks: the VEX exception classes of SDM Vol. 2A §2.5 (Types 4, 5, 7: §2.5.4,
§2.5.5, §2.5.7, Tables 2-21, 2-22, 2-24) list "#UD If XCR0[2:1] ≠ '11b'. If CR4.OSXSAVE[bit
18]=0.", so the VEX mask is bits 2:1 (0x06); Table 2-39 writes "xxxxx111b" for VEX, which also
names bit 0, but XCR0 bit 0 is architecturally always 1 (XSETBV with bit 0 = 0 raises #GP), so
the two masks agree on every reachable XCR0. The EVEX classes of §2.8 (E1,
E4, E9NF) list "#UD If CR4.OSXSAVE[bit 18]=0" and "State requirement, Table 2-39 not met", and
Table 2-39 (§2.7.11.1, rev. 093 `325462-093US`) requires XCR0[7:0] = 111xx111b for EVEX at
every vector length. The independent reference's fault table (sdm-ref/README.md) says the same.

Changed statements (the lemmas that spell the pin out):

```lean
-- KrakenRefinement/Model/Mode.lean, before / after
theorem _root_.KrakenRefinement.UserMode64.ctrs : σ.regs.get? .ctrs =
    some #v[0x8005_0033, 0, 0, 0, 0x620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
theorem _root_.KrakenRefinement.UserMode64.ctrs : σ.regs.get? .ctrs =
    some #v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7] :=
-- KrakenRefinement/Manual/Sim/Common.lean, before / after
theorem faultM_user (d : MDec) : faultM d 0x8005_0033#64 0x620#64 = false := by
theorem faultM_user (d : MDec) : faultM d 0x8005_0033#64 0x4_0620#64 0x2E7#64 = false := by
```

Removed: `Manual.osxsave_gap` (it stated OSXSAVE = 0, XCR0 = 0 and no fault: false now;
replaced by `pinned_xsave_enabled`, and its `Axioms.lean` line by a comment), and the
proof-internal `faultM_user'` of `Manual/Sim/VmovGpr.lean` (replaced by `faultM_user_ctrs`).
Every other existing declaration header is unchanged; checked mechanically by a script comparing
declaration headers of every file changed since `cb9cf48` (output: the 4 CHANGED entries
`userInitVal`, `faultM`, `UserMode64.ctrs`, `faultM_user`; the 2 REMOVED; the rest ADDED). The
proof of `Model.Sse.chk_exc_legacy_run` (statement unchanged) now goes through the new
`chk_exc_legacy_run_of_ctrs`, which takes the `ctrs` value as a hypothesis.

### Relation to the old statements

* `Model.XsavePin.ctrs_pin_diff`: `userInitVal .ctrs = (ctrsR3.set 4 (ctrsR3[4] ||| 1 <<< 18)).set
  16 0x2E7`, where `ctrsR3` is the round-3 value: exactly two entries change.
* Of the model's `ctrs` readers (`test/hw/r4-S/ctrs_census.out`: all 9 definitions of the model
  that read `ctrs`; CR4.OSXSAVE only in `two_byte_opcode_execute`, for five XSAVE-family cells of
  0F 01 and 0F AE; `ctrs[16]` never at a literal index), two are on the proved paths: `chk_exc_fn`
  (CR0.TS, CR0.EM, CR4.OSFXSR) and `alignment_checking_enabled_p` (CR0.AM). The others are off
  them: the x87 escapes of `one_byte_opcode_execute`, the inline checks of
  `two_byte_opcode_execute` (EMMS, FXSAVE/FXRSTOR, MOVQ2DQ/MOVDQ2Q, a 0F 01 /3 register cell (rm = 111), XSAVE family, UMIP
  and FSGSBASE cells), paging, MOV CRn and `__SetConfig`. The lemma family
  `chk_exc_fn_pin_agree` (every context, type, feature list, prefix and opcode) and
  `alignment_checking_enabled_p_pin_agree` proves these two have the same outcome under both
  pins. That the model step of every proved form is therefore the same under both pins rests on
  the census (a regex scan) and on execution (below), **not on a theorem**: no lemma states that
  no other reader is reached. It is why no per-form proof changed (the only proof edits are in `Sse/Decode.lean`, `Manual/Sim/Common.lean`
  and `Manual/Sim/VmovGpr.lean`, where the literal appeared). A whole-step equation for every
  instruction is not stated: the model step does read CR4.OSXSAVE (XSAVE family), so it is false
  in general, and a per-form version would restate every form's step lemma.
  `test/hw/r4-S/PinCheck.lean` checks it by execution: 16 model forms (8 VEX vector forms: moves,
  `vpaddd`, `vzeroupper`; 5 VEX GPR forms: BMI1/BMI2; 3 legacy SSE), 200 states each, identical
  model outcomes under four CR4/XCR0 values.
* Manual semantics: `faultM_old_pin`: under the round-3 pin `faultM d = (d.enc != .legacy)`, i.e.
  the 6 legacy cells behave as before and the 20 VEX/EVEX cells now fault there; under the new pin
  none faults (`faultM_user`). So every `xstepM` step proved in round 3 is the same step now.

### The checks are live (non-vacuity)

* `Manual.faultM_osxsave0` (CR4.OSXSAVE = 0, VEX/EVEX: fault), `faultM_xcr0` (XCR0 lacks a needed
  bit: fault), `execM_osxsave0` (the handler throws), `xstepM_osxsave0` (an intercepted VEX/EVEX
  instruction on which the model fails has no `xstepM` step), `vmovdqu32_xsave_faults` (the bytes
  `62 F1 7E 48 6F C1` decode to an EVEX `vmovdqu32` that faults with CR4 = 0x620/XCR0 = 0 and with
  XCR0 = 0x7, and does not with the pin).
* Closed instance (`Manual.OldPin`, pass 2): `xstepM_evex_pin` shows, for every `UserMode64` state
  at the bytes of an EVEX `S_D` form (an `EvexSpec`), that `xstepM` steps, and that on the same
  state with the round-3 `ctrs` (`XsavePin.withCtrs σ ctrsR3`: CR4.OSXSAVE = 0, XCR0 = 0) it has
  no step. `headline_extM_e_old_pin` instantiates it at the start state of the EVEX witness
  (`R`-related to `startE`, first instruction `vmovdqu32 %xmm2, %xmm17`, `62 E1 7E 08 6F CA`), so
  the hypotheses of `xstepM_osxsave0` are met by a real state and the #UD is reached. Because the
  round-3 state is not `UserMode64`, the model's fetch and EVEX prefix scan are restated over
  `FetchPins` (the six registers they read; `ctrs` is not among them), as private copies of the
  lemmas in `Model/Fetch.lean` and `Manual/Sim/EvexDispatch.lean`.
* The model has no such check: `Model.XsavePin.chk_exc_legacy_run_r3` (the exception check of the
  model's VEX forms passes with OSXSAVE = 0, XCR0 = 0), issue I-160. The task's planned negative
  fact "the model raises #UD on a vmovdqu under OSXSAVE = 0" is false; it is recorded as I-160,
  not forced. `xstepM` inherits the omission for the VEX forms the model executes (it takes the
  model's step first): PinCheck's model-vex rows.
* Witnesses with VEX/EVEX steps still go through under the new pin (full build):
  `Ext.headline_extX_vex_witness` (`headline_extX`), `Manual.headline_extM_d_witness` (VEX
  `vmovd`/`vmovq`/`vpsrld`, `headline_extM`) and `Manual.headline_extM_e_witness` (EVEX).
  `headline` and `headline_ext` have no VEX form in their sets.

### Tests (counts)

All on the reference host, at the stage's head, `WORK` in the run directory.

* `test/hw/r4-S/run.sh WORK 200 > test/hw/r4-S/run.out`: `xgetbv` as above; the census is
  unchanged; PinCheck, 49 forms x 200 states x 4 variants: model-vex (VEX vector forms) 8 forms
  1,600 cases, model-vex-gpr (BMI1/BMI2, Type 13) 5 / 1,000, model-legacy 3 / 600, manual-legacy
  6 forms (6 cells) / 1,200, manual-vex 8 forms (7 cells) / 1,600, manual-evex 19 forms (13
  cells) / 3,800, **0 deviations**; the 33 manual byte strings cover all 26 cells of `S_D`
  (`check.py` prints "manual cells 26", counting the cell named by each row's name prefix, not a
  decoded instruction; a disassembly of all 33 strings, compared by hand with the 26 rows of
  `test/hw/u2/run_u2.out`, confirms each name matches its bytes; the extra strings are the second opcode of `vmovq` xmm
  <- xmm and the 7F store-form encodings of the six EVEX move cells) (self-test: 1,600 reported); FaultGrid vs `test/u2/ref/faults.py` (the SDM
  fault table of the independent reference's README, transcribed): 32 decoded forms x 4 CR0 x 4
  CR4 x 257 XCR0 = 131,584 points, **0 disagreements** (self-test without the EVEX XCR0
  condition: 19,152 reported).
* Rerun, model side under the new pin, each output identical to the recorded one (`diff`,
  ignoring the CPU-name line and a trailing `exit=0` in the recorded `test/u2/ref/run.out`):
  `test/hw/u2/run_u2.sh` (26,000 cases: CPU = Kraken = xstepM, model fails on all; no-op
  self-test 24,740 differ), `test/u2/ref/run.sh` (330,000 cases vs the Python reference, 0
  disagreements; self-test 33/33), `test/hw/vex/run.sh` (82 agree), `test/hw/vex/run_padd.sh`
  (56 agree, model = Kraken 56), `test/hw/vex/run_mulx.sh` (140 agree, model = Kraken 140),
  `test/hw/vex/mem/run_vexmem.sh` (324 agree, 108 I-7), `test/hw/s1/run_bmi2.sh` (1,040 agree,
  model = Kraken 1,040), `test/hw/s5/mulx/run.sh` (216 agree, model = Kraken 216),
  `test/hw/s5/vpaddd/run.sh` (324 agree), `test/hw/s7/vec/run.sh` (170 agree, 30 gp-I9),
  `test/hw/t2/vec/run.sh` (528 agree, 84 gp-I9, 28 I-7), `test/hw/t2/a32/run.sh` (VEX and
  BMI2 memory forms at address size 32: 690 agree, 90 gp-I9, 20 I-7, 0 FAIL; self-test 710 FAIL;
  added in fix round 1). Not rerun: the legacy SSE suites (`test/hw/sse/`, `sse/arith`,
  `sse/mem`; no VEX/EVEX form), `test/hw/s1/run.sh` (scalar), `test/hw/u2/align/` (Kraken vs
  CPU only, no model side) and `test/hw/r4-U1/run.sh` (VEX `vmovmskps`/`vmovmskpd`; its model side,
  `ModelRaw.lean`, builds its own state with CR4 |= 0x600, not `userState`, so the pin does not reach it). The CPU side always ran with Linux's
  state, so nothing changed there; the model side reads neither OSXSAVE nor XCR0 (I-160), and the
  manual side now checks both and passes under the pin.

### Other control bits

DESIGN §3.3 lists every control bit the model or `faultM` reads, with its reader and its Linux
value. CR0 (`0x80050033`: TS = EM = 0, AM = 1), CR4.OSFXSR and now CR4.OSXSAVE and XCR0 are
Linux's. The CR4 bits read only off the proved paths (UMIP, FSGSBASE, DE, PCE, SMEP, SMAP; PGE,
PKE, PCIDE, which nobody reads) stay 0: a user process cannot read CR4, so their values would be
inferred rather than measured, and none of them changes a step of a proved form.

### Docs outside this stage's sections that are stale (for the coordinator)

* README.md "Bugs found" table, row I-131: still says OPEN; it is closed (DESIGN §7). I-160 has no
  row. README.md round-3 bullet (lines 295-297): "decision needed: I-131 ... `R` pins both to 0",
  now historical.
* doc/DESIGN.md §5.5/§5.6 cite the SATISFIABILITY / SATISFIABILITY-2 lockstep runs as evidence
  for the frozen `R`; those runs used the round-3 pin (CR4 = `0x620`, XCR0 unchecked;
  `doc/evidence/SATISFIABILITY-2.md:44`) and were not repeated. §3.3 now says so; §5.5/§5.6 need
  the same sentence (`Lockstep3`'s `buildσ` uses the current `userState` and is in the gate).
* doc/design/EXTEND-3.md (lines 103-106, 1302-1305, 1389, 1448-1451) and EXTEND-ABC.md (lines
  1107-1114) mention `osxsave_gap` / CR4 = 0x620 as current; historical text, left unchanged.
* `satisfiability/` (round-1/2 harness, not built by the gate) hard-codes CR4 = 0x620 in its
  `UserMode64` checker (`XDriver.lean:140`, `Lockstep.lean:201, 1013`); outside this stage's files.
* `test/ModelSmoke.lean` and `test/hw/r4-U1/ModelRaw.lean` build their own start state
  (`initialise_64_bit_mode`, CR4 |= 0x600): unaffected and still valid (the model ignores
  OSXSAVE/XCR0 on their paths).

### Not done

* No whole-step "old = new" theorem for every instruction (see above; false in general).
* The CR4 bits Linux sets but no proved path reads are not pinned to Linux's values (see above).
* Known debt (fix round 1): `Manual/OldPin.lean` has private lemmas (about 75 lines) that copy
  the proofs of existing fetch/EVEX-dispatch lemmas with `FetchPins` for `UserMode64`:
  `x86_operation_mode_run'` (of `Model/Mode.lean`), `rme08_fetch_run'` and
  `get_prefixes_opcode_run'` (of `Model/Fetch.lean`), `pre_62_run'` (the byte-62 prefix scan,
  after `pre_none_run`) and `xstep_none_evex'` (of `Manual/Sim/EvexDispatch.lean`, which also
  inlines `fde_evex_run`). They can drift from the originals when the model is regenerated. The
  cure keeps every statement: state the `FetchPins` versions next to the originals and derive the
  `UserMode64` ones through `FetchPins.of_userMode`,
  as `chk_exc_legacy_run` is derived from `chk_exc_legacy_run_of_ctrs`. Not done here because
  `Model/Mode.lean` and `Model/Fetch.lean` sit low in the import graph (a rebuild of most of the
  proofs) and nothing proved depends on it.
## Stage P1 as landed (`push imm`, `push [m]`, `pop [m]` at W64 and W16)

EXTEND-3 "Known gaps" and T3 "Not done" left 6 cells of the §1.7 `push`/`pop` row: `push imm`,
`push [m]` and `pop [m]`, each at W64 and W16. Stage P1 proves all 6 as batch `S_p1`
(`KrakenRefinement/Sim/Forms/PushPop/Batch.lean`), appended to `S_A`, so they are under
`headline_ext` (and, through `S_ext ⊆ S_extX`, `headline_extX`).

### What was checked before the proofs

- **Kraken** (scaraven/kraken@f714b538). `.push src` evaluates `src` with the old registers,
  then sets `rsp := rsp - w.bytes`, then stores. `.pop dst` loads at `rsp`, sets
  `rsp := rsp + w.bytes`, then writes `dst`; for a memory `dst` the address is computed from the
  updated registers. An immediate is `(e.interp! p).toBitVec.truncate w`.
- **Encoder** (unchanged, no G-enc rows). `push imm`: `6A ib` when the value fits a signed byte,
  else `68 id` (W64; the value must fit a signed 32-bit); W16 adds `66`, takes `6A ib` also for
  0xff80..0xffff and otherwise `66 68 iw`; the `immLong` hint forces `68`. `push [m]`:
  `[66] [REX] FF /6`; `pop [m]`: `[66] [REX] 8F /0`; every operand of `memMod` at address size 64
  and 32 (`67`).
- **Model** (`vendor/x86isa/Out/PushAndPop.lean`, unchanged). `x86_push_i` reads the immediate
  sign-extended (`rime_size`), `x86_push_ev` reads the operand before `write_sptr`, `x86_pop_ev`
  reads at the old rsp, writes rsp, and computes the effective address again in the new state.
- **CPU** (SDM POP: "If the destination operand uses rsp as a base register, the value is
  computed after the increment"). All three agree on the aliasing cases; see below.

### Hardware vectors (`test/hw/r4-P1/`, written first)

`gen.py` writes `cases.tsv` (119 rows) and `cases-immlong.tsv` (8 rows, run with
`HW_HINT=immLong`); `run.sh` runs both through lockstep3's runner, compares CPU, Kraken and model
(`hw.py`) and writes `run.out`, `cmp.jsonl.gz` and `mutate.out`. **127 vectors, all agree**:

| form | rows | | form | rows |
|---|---|---|---|---|
| `push imm` W64 (`6A`/`68`) | 12 | | `push imm` W16 (`66 6A`/`66 68`) | 11 |
| `push imm` W64 under `immLong` | 4 | | `push imm` W16 under `immLong` | 4 |
| `push qword [m]` | 24 | | `push word [m]` | 24 |
| `pop qword [m]` | 24 | | `pop word [m]` | 24 |

Command: `tail -12 test/hw/r4-P1/run.out` (the per-form table and `total 127 {'agree': 127}`).
Each memory form has 24 rows: the 10 address-size-64 modes of S7 (base+disp without and with REX,
base+index+disp without and with REX, zero disp, rip-relative, absolute, index only ×1, ×8 with
REX.X, ×2 with REX.X), 5 address-size-32 modes (on the GOT slot), 7 stack-aliasing rows (`d(%rsp)`
with d = 0, 8, -8, -2, 2, 0x10 and `0x10(%rsp,%rax,8)`), 1 stack-aliasing row at address size 32
(`a32esp`: esp base, with a disp32 that wraps the 32-bit sum onto the GOT slot), and one row with
all flags set. The aliasing
rows test the order explicitly: `popm64-stk0` (`8f 04 24`, `pop qword [rsp]`) writes the popped
value at the incremented rsp, and `pushm64-stk8` (`ff 74 24 08`) reads at the old rsp + 8; the
CPU, Kraken and the model agree on all 32 aliasing rows (8 per memory form). At address size 32,
`popm64-a32esp` (`67 8f 84 24 00 1e 61 35`, `pop qword [esp + 0x35611e00]`) stores at
low32(rsp0 + 8 + d) = 0x600000; the address before the increment (0x5ffff8) is unmapped, so the row
fails unless the address uses the incremented rsp. Mutation self-test (`mutate.out`): 123 of 123
store mutations caught (4 rows are not applicable: in `stkm8`/`stkm2` the push or pop stores the
bytes it read back into the same slot, so the store changes nothing), 127 of 127 flag and 127 of
127 `rsp` mutations caught.

**No disagreement, no new issue.** P1's issue range (I-170..) is unused; `issues/` is unchanged.
Nothing needed excluding: the aliasing order is the same on all three sides, so it is proved,
not excluded by a side condition.

### Proofs

| cell | predicate | model lemma (`Model/Forms/PushPop/`) | simulation (`Sim/Forms/PushPop/`) |
|---|---|---|---|
| `push imm` W64 | `PushI64` (any address size) | `pushi64_exec_run` | `instrSim_pushI64` |
| `push imm` W16 | `PushI16` (any address size) | `pushi16_exec_run` | `instrSim_pushI16` |
| `push qword [m]` | `PushM64Any` (address size 64, any operand) | `pushm64_exec_run` | `instrSim_pushM64Any` |
| `push word [m]` | `PushM16Any` (address size 64, any operand) | `pushm16_exec_run` | `instrSim_pushM16Any` |
| `pop qword [m]` | `PopM64Any` (address size 64, any operand) | `popm64_exec_run` | `instrSim_popM64Any` |
| `pop word [m]` | `PopM16Any` (address size 64, any operand) | `popm16_exec_run` | `instrSim_popM16Any` |

- The memory forms use S7's any-operand machinery (`enc_gshape`, `operand_any`, `decode_one`).
  `pop [m]` decodes its operand twice: the model computes the effective address in the state after
  `rsp` is written. `opAtG_same` moves the second computation to the first decode's ModRM/SIB
  bytes, and `operand_any` applied to the state with the new `rsp` gives the same address as
  Kraken's `krAddrAny` over the updated registers.
- `push imm`: `enc_pushi64`/`enc_pushi16` split the encoder's two encodings; the model's
  `rime_size` read is sign-extended, then truncated to 32 bits and cut to the operand size
  (`pushi64_val`, `pushi16_val`).
- The new `rsp` is canonical by `CanonSucc` (I-1b), which Kraken's step already requires of its
  post state; no new hypothesis. The proofs use `UserMode64` only through `userMode64_rip_gpr`
  (new wrapper `userMode64_gprSet`), not through its CR4/XCR0 constants.
- Shared files, append-only: `Ext/Set.lean` (`∨ Sim.PushPop.S_p1 i`), `HeadlineExt.lean`
  (`| exact Sim.PushPop.instrSim_p1`), `Ext/SetX.lean` (`notVex_p1`), `Ext/UpstreamOps/A.lean`
  (`p1_not_upstreamOp`), `Features/A.lean` and `Features/Sets.lean` (`feat_p1`: no feature beyond
  x86-64-v1), `test/headline/Axioms.lean`, `KrakenRefinement.lean`. No guard needed narrowing: no
  existing `¬ S_ext …` statement names a `push imm`, `push [m]` or `pop [m]` form, and every
  existing statement is byte-identical.
- Classifier `p1B` with `p1B_sound`; `Ext/P1.lean`: `p1_le_ext` (by `ext_embed`),
  `p1Prog_classified`, `p1B_rejects` (address size 32, widths 32 and 8, `push r64`, `push r16`,
  `pop r16`).
- **Witness** (`Ext/P1Witness.lean`): `p1Host` lays out 8 directives (bytes checked against the
  encoder by `p1Image_check` and the same as GNU `as --64`), and one Kraken step per cell, each
  through `headline_ext` (`headline_ext_pushI64_witness` … `headline_ext_popM16_witness`), with a
  post that is false at the start state, so the model run has at least one step. Two of them are
  the aliasing cases: `push qword [rsp + 8]` reads at the old rsp + 8, and `pop qword [rsp]` stores
  at the new rsp.

### Counts (EXTEND-ABC §1.7)

- Cells: **6 new** under `RefinementFor` (`headline_ext`). Command:
  `grep -A3 '^def S_p1' KrakenRefinement/Sim/Forms/PushPop/Batch.lean | grep -oE '\b(PushI|PushM|PopM)(64|16)(Any)?\b' | sort -u | wc -l`
  → 6. The §1.7 `push`/`pop` row (10 cells) is now complete: `PushR`, `PopR` (planned set), `push
  r16`, `pop r16` (T3), and these 6. The §1.7 residue goes from 25 (EXTEND-3 "Totals") to **19**:
  the 8- and 16-bit rotates by `cl` (16; I-6), `bswap r16` (1), the ymm stores (2; I-7).
  (Integration note, 2026-12-11: stage P4 then proved the 16 rotates and the 2 ymm stores, so
  after round 4 the residue is **1**, `bswap r16`, which Kraken leaves `undefined`; "Round 4 as
  integrated" below.)
- (cell, mode) variants: `push imm` is proved at every address size (the address size does not
  change its encoding or meaning); the 4 memory cells also at address size 32 (pass 2, below).
- Hardware vectors: 127 (above).

### Pass 2: the memory cells at address size 32 (batch `S_p1a32`)

Batch `S_p1a32` (`KrakenRefinement/Sim/Forms/PushPop/Batch32.lean`), appended to `S_A` after
`S_p1`: `push [m]` and `pop [m]` at W64 and W16 at address size 32 (`67 [66] [REX] FF /6`,
`67 [66] [REX] 8F /0`), with a base register (with or without an index) or no base (absolute,
index only). A `rip` base is in no predicate (eip-relative has no encoding; `memMod .W32` refuses
it). These are (cell, mode) variants of the 4 memory cells above, not new §1.7 cells.

| variant | predicate | model lemma (`Model/Forms/PushPop/M67.lean`) | simulation (`Sim/Forms/PushPop/M32.lean`) |
|---|---|---|---|
| `push qword [m]`, address size 32 | `PushM64A32` | `pushm64_67_exec_run` | `instrSim_pushM64A32` |
| `push word [m]`, address size 32 | `PushM16A32` | `pushm16_67_exec_run` | `instrSim_pushM16A32` |
| `pop qword [m]`, address size 32 | `PopM64A32` | `popm64_67_exec_run` | `instrSim_popM64A32` |
| `pop word [m]`, address size 32 | `PopM16A32` | `popm16_67_exec_run` | `instrSim_popM16A32` |

- Only the operand's address is at 32 bits: Kraken's `krAddrAny32` (its `AddrExpr.interp` at
  `.W32`, zero-extended), the model's effective address at `p4 = true`. The stack pointer moves
  by 8 or 2 at 64 bits on both sides (Kraken uses `get64 .rsp`; the model's `read_sptr`/`write_sptr`
  ignore the address size in 64-bit mode), as on the CPU (the 24 address-size-32 rows above, 4 of
  them esp-based).
- The model lemmas are those of address size 64 with `adr = 67`, `select_segment_register_pf67`
  and `p4 = true`. The simulations swap in S7 pass 4's `enc_gshape32`, `operand_any32` and
  `decode_one32`; `pop [m]` applies `operand_any32` in both register states, and `ea32_same`
  (`opAtG_same` at `p4 = true`) moves the second run to the first decode's ModRM/SIB bytes.
- Shared files, append-only: `Ext/Set.lean` (`∨ Sim.PushPop.S_p1a32 i`), `HeadlineExt.lean`
  (`| exact Sim.PushPop.instrSim_p1a32`), `Ext/SetX.lean` (`notVex_p1a32`),
  `Ext/UpstreamOps/A.lean` (`p1a32_not_upstreamOp`), `Features/A.lean` and `Features/Sets.lean`
  (`feat_p1a32`), `test/headline/Axioms.lean`, `KrakenRefinement.lean`. No guard needed narrowing.
- Classifier `p1a32B` (base-less and base-register patterns, so `rip` is rejected) with
  `p1a32B_sound`; `Ext/P1A32.lean`: `p1a32_le_ext`, `p1a32Prog_classified`, `p1a32B_rejects`
  (`rip` base at address size 32, address size 16, width 32, the address-size-64 forms, `push imm`,
  register forms).
- **Witness** (`Ext/P1A32Witness.lean`): `p1a32Host` lays out 4 directives (bytes checked by
  `p1a32Image_check`, the same as GNU `as --64` with `addr32` on the absolute operand), one Kraken
  step per variant through `headline_ext` (`headline_ext_pushM64A32_witness` …
  `headline_ext_popM16A32_witness`), each post false at the start state. `push qword [ebx + 8]`
  starts with rbx = 0xffffffff00600000 and `pop word [ecx*2 + 0x600000]` with rcx = 0x100000005,
  so both drop the upper half of the register; `pop qword [esp]` stores at the incremented rsp.
- Count: `grep -A2 '^def S_p1a32' KrakenRefinement/Sim/Forms/PushPop/Batch32.lean | grep -oE '\b(PushM|PopM)(64|16)A32\b' | sort -u | wc -l`
  → 4 variants; each covers 2 §1.7 modes at address size 32 (base register, base-less), so 8
  (cell, mode) variants.

### Not done

- Address size 16 (no Kraken encoding) is out, as everywhere.
- Witnesses step one encoding per cell: `push imm` is stepped as `6A ib` at W64 and `66 68 iw` at
  W16; the `68 id` (W64) and `66 6A ib` (W16, including 0xff80..0xffff) encodings are covered by
  the proof and the hardware rows, and their bytes by `p1Image_check`, but not by a stepped witness.
- Stale texts of other stages, left for the coordinator: EXTEND-3 "Known gaps" and T3 "Not done"
  still list these 6 cells as gaps. (The module docstring of `Ext/T3.lean` is updated here.)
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
## Stage P5 as landed (`adcx`, `adox`)

Stage U1 made the model execute the legacy three-byte maps; this stage proves Kraken's `adcx`
and `adox` against it and adds them to `S_ext` as the batch `S_adx`, appended to `S_A`
(`KR/Ext/Set.lean`, `KR/HeadlineExt.lean`). U1 lists no other Kraken operation as newly
provable ("Kraken operations this makes provable", above), so `adcx`/`adox` are the whole stage.
No hardware disagreement, no model or Kraken defect, no new issue.

### Cells

Counted as EXTEND-ABC §1.7 counts cells (operation × width × operand kind): **8 cells**,
`adcx`/`adox` × W32/W64 × register/memory source, all proved. The list is the eight predicates
`AdcxRR64 AdcxRR32 AdoxRR64 AdoxRR32` (`Sim/Forms/Adx/Reg.lean`) and `AdcxRM64Any AdcxRM32Any
AdoxRM64Any AdoxRM32Any` (`Sim/Forms/Adx/Mem.lean`); `grep -h "^def Ad[co]x"
KrakenRefinement/Sim/Forms/Adx/*.lean | wc -l` gives 8. A register cell covers every
destination and source register (equal ones included) and every address-size tag (the operand
bytes carry no `67`); a memory cell covers every operand the encoder emits at address size 64:
base, base + index, index only, scale, displacement, `rip`-relative and absolute
(`enc_gshape`/`operand_any`, `Sim/Lib/AddrAny.lean`). W8/W16 have no encoding (the encoder
refuses them, `KR/Encoder/Core.lean:554-561`; `adx_narrow_unencodable` checks four sample
forms).

### Semantics compared

* Model: `x86_fetch_decode_execute` → legacy prefix scan (`66` or `F3`, optional REX) →
  `0F` → `two_byte_opcode_execute` → `38` (no ModRM) → `three_byte_opcode_decode_and_execute`
  → `first_three_byte_opcode_execute` with mandatory prefix `66`/`F3` and opcode `F6` → the lock
  check and `feature_flags_fn [":ADX"]` (1) → `x86_adcx_adox` (`Out/ArithAndLogic.lean:91`):
  operand size from REX.W only (8 or 4), source by `x86_operand_from_modr_m_and_sib_bytes`,
  `gpr_adcx_adox_spec_8/_4`, the result written by `write_rgfi_size` (a 32-bit result
  zero-extended), CF (`adcx`) or OF (`adox`) written, no other flag touched, no undefined flag.
  Lemmas: `decode_adx`, `threebyte_F6_run`, `dispatch_adcx_run`/`dispatch_adox_run`
  (`Model/Forms/Adx/Decode.lean`), `adx64_exec_run`/`adx32_exec_run`
  (`Model/Forms/Adx/Exec.lean`), each generic over the source read (`hrd`), so one lemma serves
  register and memory sources.
* Kraken (`Semantics.lean`, `.adcx`/`.adox`): `v := src + dst + cf`, the carry-out
  `v.unsigned != src.unsigned + dst.unsigned + cf`, every other flag kept
  (`Sim/Forms/Adx/Kraken.lean`, eight `*_instrEffect` lemmas).
* Values: `adc_res_comm` (the model adds destination first), `adx_carry` (the carry-out Booleans
  agree), `rflagsMerge_cf`/`rflagsMerge_of` (the model's RFLAGS write changes only bit 0 or bit
  11), `adxIn_cf`/`adxIn_of` (the carry-in is the `FlagsAgree` bit).

The proofs do not unfold `UserMode64`: they use its accessor lemmas (`hR.mode`, `hR.pc`,
`hR.flags`, `hR.regs`, `hR.dmem`) and the existing decode library, as the concurrency note asks.

### Hardware first (`test/hw/r4-P5/`)

`gen.py` → `cases.tsv`, 768 cases = 2 operations × 2 widths × 16 presets × 12 kinds: 10
in-scope kinds (`rr`, `same`, and the eight address-size-64 memory modes `(%rsi)`, `0x10(%rsi)`,
`0x7f0(%r13)`, `0x8(%rsi,%r9,4)`, `F@GOTPCREL(%rip)`, `0x600000`, `0x10(,%rbx,1)`,
`-0x8(,%r13,8)`) and 2 address-size-32 probe kinds, 12 in all, each under all 16 presets of CF,
ZF, SF and OF. The run's coverage has two couplings. The register choice follows the preset:
the destination is `r10`/`r10d` (REX.R) exactly when OF = 1 and the `rr` source is
`r11`/`r11d` (REX.B) exactly when CF = 1, so each `rr` register combination runs under one CF/OF
state only (4 of the 16 presets). The value pair (`PAIRS`) is selected by the ZF/SF bits:
carry only with the carry-in, always, never, and a zero result (the last only at W32 with
carry-in 0; at W64 that pair sums to 0xFFFFFFFF00000000). The pair's source value is used only
by `rr` and the six heap modes; for `same` the source is the destination, for `rip`, `abs` and
both probes it is the GOT slot's value. The proofs cover every register and value; the
couplings only limit what the hardware run shows on its own. `run.sh` (model, Kraken and
this AMD EPYC 9254 through the ptrace runner) → `run.out`: `{"agree": 768}`, 640 `-in` and 128
probes; every cell agrees at all 16 presets; no case is missing. `mutate.out`: every flag
mutation is caught (768), every applicable register mutation is caught (708; 60 not applicable),
stores do not apply (no store). An earlier run had 32 COMMON-MODE vectors on the W64 address-size-32
base probe `0x3(%edi)`, an 8-byte read that leaves the 8-byte GOT slot (the data-region limit of
the runner); the probe now uses `(%edi)` at W64. These counts were taken before any proof.

### Sets, guards, features

* `S_adx` (`Sim/Forms/Adx.lean`), `instrSim_adx` by `instrSim_or`; Boolean classifier `adxB`
  (`Sim/Forms/Adx/Classify.lean`, imports only Kraken) and `adxB_sound`; `Ext/Adx.lean`:
  `adx_le_ext`, `progIn_ext_of_adx`, `adxProg` (40 instructions, every cell five times),
  `adxProg_classified`, `adxProg_encodes`, `adxB_rejects` (W8/W16, memory at address size 32 and
  16, `adc`), `adx_narrow_unencodable` (four sample W8/W16 forms have no encoding), and
  `adx_aw32_encodable` (a memory source at address size 32 has an encoding and is not in the
  batch).
* Appends: `S_A` disjunct, `instrSim_A` arm, `notVex_adx` (and its `ext_not_vex` entry,
  `KR/Ext/SetX.lean`), `adx_not_upstreamOp` (and its `A_not_upstreamOp` entry), `feat_adx`
  (`Features/A.lean`), root imports, `test/headline/Axioms.lean`.
* Upstream-operation guard: nothing to narrow. `adcx`/`adox` are operations of the fork 6930e39c
  (`doc/evidence/fork/Syntax-fork.lean:209-210`), not operations upstream Kraken added, so
  `upstreamOpB` was never true on them (`grep -n adcx KrakenRefinement/Ext/UpstreamOps/*.lean` is
  empty); the guard `not_extX_upstream_ops` is unchanged and still holds
  (`adx_not_upstreamOp` by `upstream_guard`).
* ADX: `featuresNeeded` already mapped `adcx`/`adox` to ADX (`Features/Defs.lean`, stage F).
  Adding `S_adx` to `S_A` made five set-level bounds false, so ADX was appended to them:
  `features_A`, `features_ext`, `features_extX`, `features_extX_low`, `features_extM`. These are
  the stage's only statement changes, guard theorems that became false because a set grew (CONTEXT
  exception (a)); each list gains `.adx` at its end and nothing else changes (`git diff cb9cf48 --
  '*.lean' | grep '^-' | grep -v '^---'` shows only these five statement lines, four
  docstring lines and three list ends). `adcx_ext_adx` (`adcx rax, rbx` is in `S_ext`, has
  `usesHighVex = false` and needs exactly ADX) and `features_ext_adx_attained`,
  `features_extX_adx_attained`, `features_extX_low_adx_attained`,
  `features_extM_low_adx_attained`, `features_extM_adx_attained` prove every feature of the grown
  bounds attained (the `_low` ones with `usesHighVex i = false`; the five earlier `*_attained`
  theorems keep their statements and cover every feature but ADX, and their docstrings now say
  so). Stage F's table above is regenerated by
  `python3 -I test/features/table.py` (one new row, five changed rows); DESIGN §3.8 has an ADX
  paragraph.

### Witness (`Ext/AdxWitness.lean`)

`headline_ext_adx_witness`: four directives at 0x401000, one per operation × width × source kind
(`adcx rax, rbx`; `adox r9d, ecx`; `adcx rdx, [0x600000]`; `adox esi, [rbx + 0x600007]`), whose
32 encoder bytes (`adxImage_check`) equal GNU `as` 2.42 output (`test/hw/r4-P5/witness-as.out`).
The Kraken run `adx_run` tracks registers and status flags: over the five states (before
directive 0 to after directive 3, `adxSt 0..4`) CF is 0, 1, 1, 0, 0 and OF is 1, 1, 1, 1, 0, and
PF/AF/ZF/SF stay. So `adcx` runs with carry-in 0 and 1, `adox` with carry-in 1 twice, each with
carry-out set once and clear once; `adox` with carry-in 0 is not in the witness (the hardware run
and the proof cover it); the model run exists by `headline_ext`, and the witness rules
out a zero-step run. The theorem and a concrete `SailChoice` instance are in
`test/headline/Axioms.lean`.

### EXTEND-ABC §1.6

Its "Where the D gaps are" paragraph already called the `adcx`/`adox` gap a translator-slice gap,
not an ACL2 gap; it said no step reaches `x86_adcx_adox`, which U1 made false. One parenthetical
and one table note now say that U1 closed the gap and P5 proved the cells.

### Checks

The gate (`timeout 7200 lake build`; `test/headline/Axioms.lean`, only the three standard axioms;
`lake build Lockstep3 HwVec ModelSmoke`) passes. New lines in Axioms.lean: 72
`#check_std_axioms` and 3 `#check_axioms_le … [propext]` lines under "Round 4 stage P5".

### Not done

* Memory sources at address size 32 (`67`): encodable (`adx_aw32_encodable`), the hardware
  probes agree (128 cases: base and base-less, every operation, width and preset), but not
  proved. This is a second operand mode of the 4 memory cells, not new cells. Cost: a
  `decode_adx` with the `67` prefix and the address-size-32 operand lemmas of
  `Sim/Forms/BitCount32/`, roughly `Mem.lean` plus one decode lemma.
* The hardware vectors ran on this AMD CPU only; no Intel CPU was tested.
## Stage P4 as landed (the I-6 and I-7 translator fixes; `S_rot816X`, `S_rmwShiftNAll`, `S_vexStoreY`)

Stage U1's regeneration at ACL2 master left I-6 and I-7 in place (hardware "before" runs below).
Both defects are in the Sail translator, not in ACL2, so stage P4 fixed them there, as a patch
that `scripts/regen-model.sh` reproduces, and proved the cells they blocked. `vendor/x86isa` was
not edited by hand.

| commit | what |
|---|---|
| `014d3fa` | `vendor/x86isa` regenerated with translator commit `f174cbd` (input sha256 `a0868a9a…`, vendored `334c1d3d…`); `vendor/translator/local.patch`, both `PROVENANCE` files, the per-file sha256 lists |
| `57b17a1` | the proofs ported to the fixed model; the 19 statements that described the old defects removed (below) |
| `094e2ad` | the new simulations: `S_rot816X`, `S_rmwShiftNAll`, `S_vexStoreY`, their classifiers, the hardware vectors `test/hw/r4-P4/{rot,ymm}` |
| `6b2228e` | the three batches appended to `S_A`, `S_B`, `S_C`; witnesses; feature and upstream-operation guards; the two narrowed I-7 guards |
| `42ed7d3` | translator commit `1834cfa` (REGEN-2026-NOTES item 21 reworded; no change to the generated Sail); patch and provenance refreshed |
| review round 1 | translator commit `43eafd7` (item 21 names PUSH Ev as well; no change to the generated Sail); patch (sha256 `95343b06…`) and provenance refreshed |

The last commit (documentation, issues, this section, `test/hw/r4-P4/count.py`, the stale
docstrings) follows these.

### The two fixes (TCB items P4-a and P4-b of DESIGN §4.4)

**I-6 → I-200: `rotate_left_bits` / `rotate_right_bits` rotate by `mod(places, width)`**
(`translator/handwrittenSupport/prelude.sail`, REGEN-2026-NOTES item 20). The 2023 versions
shifted by `places` and by `width - places`; for `places > width` that is a shift by a negative
amount, not a rotation. x86isa rotates through `fast-rotate-left`/`-right`
(`books/projects/x86isa/machine/instructions/rotates-spec.lisp:101, 277-279, 468, 654`), which
are logically `rotate-left`/`rotate-right` and reduce `places` modulo the width
(`books/centaur/bitops/rotate.lisp:73-81`). Intel SDM Vol. 2B, RCL/RCR/ROL/ROR, Operation:
`tempCOUNT := (COUNT & COUNTMASK) MOD SIZE` (ROL/ROR), `(COUNT AND 1FH) MOD 9` / `MOD 17`
(RCL/RCR at 8 / 16 bits). With the 5-bit count mask only the 8- and 16-bit rotates reach
`places > width`; for `places ≤ width` the result is the same as before.

**I-7 → I-201: `wme-size`'s value is `bits(256)`** (`translator/config_patterns.py`,
`forced_argument_types`; item 21). It was forced to `bits(128)`. x86isa's guard is `(n256p val)`
at `nbytes = 32` (`books/projects/x86isa/machine/top-level-memory.lisp:1026, 1046`), and the
VEX.256 stores pass the full ymm value there. Intel SDM Vol. 2B, MOVUPS/MOVDQU/MOVAPS/MOVDQA,
Operation, VEX.256 store form: `DEST[255:0] := SRC[255:0]`. The other callers write at most 16
bytes and write the same bytes as before: most pass a value of at most 128 bits, now
zero-extended to 256. Three callers now pass bits above 128 that were truncated away before:
MOVS and ENTER's nested-frame copy pass `rme_size`'s 256-bit result unchanged, and PUSH Ev
(`x86_push_ev`, FF /6) passes its 512-bit operand truncated to 256 bits instead of 128 (found by
reading every `wme_size` hunk of the generated diff below). Each writes at most 8 bytes, and
`wme_size` writes only the low `nbytes` bytes of its value. Item 21 said "every other caller
passes a value of at most 128 bits"; commit `1834cfa` reworded it naming MOVS and ENTER, which
still missed PUSH Ev (review round 1, R2-2); commit `43eafd7` adds it.

The translator diff replaces 4 lines of `prelude.sail` by 6 and changes 1 line of `config_patterns.py` (`git -C
TRANSLATOR show f174cbd`; it is the tail of `vendor/translator/local.patch`). Issues
`issues/200-translator-rotate-mod-width/` and `issues/201-translator-wme-size-256/` hold
ready-to-post texts with the patch, the citations and reproducers. They are **not posted**. I-6
and I-7 are already filed upstream (rems-project/sail-x86-from-acl2#8 and #9, README "Bugs
found"), so the texts are worded as the fixes for those two.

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
`doc/evidence/model-postprocess.diff` (generated input against `vendor/x86isa`) is regenerated:
only the two assert line numbers, hunk offsets and timestamps moved; it still has 192 `+`/`-`
lines other than file headers.

### Reproduction

`scripts/regen-model.sh` from a `git archive` of `42ed7d3`, with the translator cloned from the
local `/home/devops/riscv-fuzz/sail-x86-from-acl2` (`TRANSLATOR_UPSTREAM`) and stage U1's ACL2
build (`7b6e9d0703`), printed (`RUN/logs/regen-clean2.log`; the same four lines at `6b2228e`,
`RUN/logs/regen-clean.log`):

```
sail sha256     b58f944036ff6b47a78f1e233a662e496eb3a9997efd1203177e349f38991375 (vendor/translator/PROVENANCE: b58f944036ff6b47a78f1e233a662e496eb3a9997efd1203177e349f38991375)
input sha256    a0868a9a56de5b09db50e54ed90b56dd0e7d8946cfa1a48b2e4e47a5522fff37 (vendor/x86isa/PROVENANCE: a0868a9a56de5b09db50e54ed90b56dd0e7d8946cfa1a48b2e4e47a5522fff37)
vendored sha256 334c1d3df3814d0f806fbef227efaaefb9cbabe3bd2a3f34569062cf571dd4dd (vendor/x86isa/PROVENANCE: 334c1d3df3814d0f806fbef227efaaefb9cbabe3bd2a3f34569062cf571dd4dd)
REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte
```

Review round 1 (translator `43eafd7`, `local.patch` sha256 `95343b06…`, documentation only): the
same command from a `git archive` of `ea6871d` printed the same three sha256 lines and
"REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte", exit 0 (`RUN/logs/regen-clean3.log`).

### Hardware vectors, before and after (`test/hw/r4-P4/`; AMD EPYC 9254, Zen 4)

"Before" is the model of the base `cb9cf48` (stage U1's), run from a copy of the base
(`RUN/base`); "after" is this stage's model. Kraken is the same in both.

* **Rotates** (`rot/`: `gen.py` writes `cases.tsv`, `run.sh` runs model, Kraken and the CPU
  through the ptrace runner). `rol`/`ror`/`rcl`/`rcr` × 8/16 bits × register/memory (`8(%rdi)`) ×
  `imm8`/`cl`: 32 cells, every masked count 0..31 and the count bytes 32, 33, 40, 41, 48, 49, 63,
  64, 255, two values each, 2,624 vectors. Tag `in`: masked count within the rotation width;
  `out`: above it.
  * before (`run-before.out`): `in` 1,216 agree; `out` 1,356 MODEL WRONG and 52 agree (the
    old shift happened to give the rotation). Kraken equals the CPU in every vector.
  * after (`run.out`): 2,624 agree.
  * `mutate.out`: `hw.py compare --mutate store|flag` on the after run classes every mutated
    vector MODEL WRONG (1,112 store mutations, 2,624 flag mutations), so the comparison is not
    vacuous.
* **Rotates on memory at the other addressing modes** (`rotmodes/`, added in a second pass;
  `gen.py`, `run.sh` as `rot/`). The memory cells of `S_rmwShiftNAll` at the ten operand shapes of
  `test/hw/t5/gen.py`: rip-relative, base-less absolute and three base-less indexed shapes at
  address size 64, and the five address-size-32 shapes (`a32b`, `a32i`, `a32n`, `a32x`, `a32xx`).
  `a32b` is `(%edi)` (T5's 64-bit shape), not T5's `0x3(%edi)`: bytes 3.. of the GOT slot are
  zero, so rotations there were trivial and the old model agreed on most of them (both runs below
  use `(%edi)`).
  `rol`/`ror`/`rcl`/`rcr` × 8/16 bits × `imm8`/`cl` × 10 modes, count 3 (`in`) and the counts
  9, 10, 13, 17, 18, 24, 31, 41, 63, 255 whose masked value is above the width (`out`), CF 0 and 1:
  2,640 vectors (320 `in`, 2,320 `out`).
  * before (`run-before.out`, the base's model from `RUN/base`): `in` 320 agree; `out` 1,962
    MODEL WRONG and 358 agree. Kraken equals the CPU in every vector. Each of the 160 (mode ×
    op × width × count kind) pairs has at least one MODEL WRONG `out` vector, so every pair
    separates the fixed model from the old one (per mode 190-204 MODEL WRONG of 232 `out`).
  * after (`run.out`): 2,640 agree; every (op × width × count kind) cell has an agreeing `out`
    vector at each of the ten modes.
  * `mutate.out`: 2,480 store mutations and 2,640 flag mutations, every one caught (the 160
    store-not-applicable vectors leave memory unchanged).
  * Limit: no vector has masked count 1 (the `in` count is 3, the `out` counts at least 9), so OF
    is undefined in every vector of this suite and the flag self-test never mutates OF. OF at count
    1 on these operand shapes rests on T5's run and on `rot/` (register and `8(%rdi)`).
* **VEX.256 stores** (`ymm/run.sh` reruns the three suites with ymm-store vectors and counts their
  ymm-store rows per class):

  | suite | ymm stores before | after |
  |---|---|---|
  | `test/hw/vex/mem` (E15, `vmovups`/`vmovdqu`) | 108 `I-7` | 108 agree |
  | `test/hw/t2/vec` (T2, `vmovaps`/`vmovdqa`, address size 64) | 28 `I-7`, 28 `gp-I9` | 28 agree, 28 `gp-I9` |
  | `test/hw/t2/a32` (T2, address size 32) | 20 `I-7`, 20 `gp-I9` | 20 agree, 20 `gp-I9` |

  `I-7` is the checkers' class for CPU = Kraken while the model writes the low 16 bytes and 16
  zero bytes. `gp-I9` is a misaligned `vmovaps`/`vmovdqa`: CPU #GP, Kraken `gp_unaligned` (its
  step is `False`, so the simulation holds vacuously), the model completes (I-9, unchanged). The
  suites' totals after: `vex/mem` 432 agree; `t2/vec` 556 agree, 84 `gp-I9`; `t2/a32` 710 agree,
  90 `gp-I9`; 0 FAIL in each, and each self-test still fails every case.
**Full rerun.** Every suite under `test/hw` (45 of them, `r4-P4` excluded) was rerun against
this model with U1's runner (`RUN/hwrerun.sh`, outputs `RUN/hwall/`), and its summary lines
compared with U1's run on the old model (`RUN/hwcmp.py` -> `RUN/logs/hwcmp.txt`, committed as
`test/hw/r4-P4/hwcmp.txt` with the per-suite exit codes). All 45 exited 0.
44 have a U1 baseline (`r4-U1` has none; its run reports 10,000 agree and 1,000 agree-#UD of
11,000, self-test failing every case). 38 are unchanged. Of these, 33 write output byte-identical
to the committed file; `t4/issues` rewrites `i110.out`/`i111.out` identically; `extmisc`'s output
equals `test/hw/s3/rerun-extmisc.out`, its stored run on the current model (its `run.out` is the
lean-sail v6 run kept as I-8's evidence, as `run.sh` says); `s6` and `s6/hint` differ only in
dictionary print order and `t1` only in its per-shard `vectors:` lines (another parallelism).
This run's `r4-U1` output also has gen.py's stderr line (stderr was captured), and the committed
file has the optional old-model section (`OLD_REPO` argument, not given here); the current-model
section is identical. The 6 that changed only moved from a
model disagreement to agreement:

| suite | before (U1) | after |
|---|---|---|
| `repro` | 6 `MODEL WRONG` (`rolb $9`, `rorb $9`, `rolw $17`, `rorw $255`, `rolb %cl`, `rorw %cl`) | 6 agree |
| `rot816` | 481 agree, 247 `MODEL WRONG` (all `-out`: `rol`/`ror`/`rcl`/`rcr` × 8/16) | 728 agree |
| `s4` | 1,442 agree, 90 `MODEL WRONG` (all `out`, narrow rotates) | 1,532 agree |
| `t2/a32` | 690 agree, 90 `gp-I9`, 20 `I-7` | 710 agree, 90 `gp-I9` |
| `t2/vec` | 528 agree, 84 `gp-I9`, 28 `I-7` | 556 agree, 84 `gp-I9` |
| `vex/mem` | 324 agree, 108 `I-7` | 432 agree |

No agree count fell; no suite outside the narrow rotates and the ymm
stores changed a summary line. The six suites' committed outputs (`repro/repro.out`,
`rot816/run.out` and `cmp.jsonl.gz`, `s4/run.out`, `cmp.jsonl.gz` and `mutate.out`,
`t2/vec/run.out`, `t2/a32/run.out`, `vex/mem/run_vexmem.out`) are replaced by this run's, so
each `run.sh` reproduces its stored file on this model. Labels that still described the defects as
current were reworded and the affected text regenerated from this run's stored work files (no
hardware rerun): `rot816/run.sh` calls the `-out` vectors "above-width (-out, in S_rot816X since the
I-6 fix)", no longer "excluded ... by coincidence of values"; `check_vexmem.py`'s summary and
docstring and `check_t2.py`'s docstring call `I-7` the pre-fix model's class, now expected empty;
`repro/native.c` labels its hard-coded model column "pre-fix model" (`repro.out` rerun).

### What is proved

Three batches, each with a classifier (light: Kraken only) and its soundness theorem, an
embedding into the extended set, a classified and encoded test program, a rejects test, a witness
through the headline, feature bounds and an upstream-operation guard (recipes of
`Ext/UpstreamOps.lean` and `Features/`).

| batch (appended to) | forms | predicate / simulation |
|---|---|---|
| `Sim.Rot816X.S_rot816X` (`S_B`) | `rol`/`ror`/`rcl`/`rcr` of `r8` (low bytes) or `r16`, by any `imm8` or by `cl`, any address size: 16 forms | `Sim/Forms/Rot816X/Forms.lean`; `instrSim_rot816X` |
| `Sim.Rmw.S_rmwShiftNAll` (`S_A`) | the 8/16-bit group 2 on memory with any count; address size 64 with any operand, 32 with a base register or none | `SopMNAnyP AnyCount`, `SopMNAny32P AnyCount` (`Sim/Forms/RmwShiftNAll.lean`); `instrSim_rmwShiftNAll` |
| `Sim.VexStoreY.S_vexStoreY` (`S_C`) | `vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m], ymm`; address size 64 with any operand, 32 with a base register or none | `VexMovStoreYAny`, `VexMovAStoreYAny`, `VexMovStoreY32`, `VexMovAStoreY32` (`Sim/Forms/VexStoreY/Rows*.lean`); `instrSim_vexStoreY` |

How:

* **Rotates on registers.** `Model/Forms/Rot816/SpecAll.lean`: the model's rotate specs at every
  count (`rol_bits8_all` … `rcr_bits16_all` from `Model/Lib/Rotate.lean`, and the `*_spec_ge2_all`
  lemmas without E7's count bound). `Sim/Forms/Rot816/SimAll.lean`: E7's eight simulations without
  their bound hypothesis (`*_sim_all`). `Rot816X/Forms.lean` assembles the 16 forms, the imm8 ones
  from E7's start lemma, the `cl` ones from `NarrowShift.Start`'s.
* **Rotates on memory.** T5's two narrow group-2 simulations are now stated through a
  bound-generic theorem: `instrSim_sopMNAnyB` / `instrSim_sopMNAny32B` take a count predicate `N`,
  a bound `B` with `hN : N c → masked count ≤ B` and the agreement `SAgreeNB B o w`
  (`Sim/Forms/Rmw/ShiftAgreeNB.lean`, `SAgreeN o w = SAgreeNB (nBound o w) o w` by `rfl`).
  `instrSim_sopMNAny` and `instrSim_sopMNAny32` keep their statements and are now one-line
  instances. `sagreeNB_all` proves the agreement at bound 31 for all seven operations from the
  fixed specs; `S_rmwShiftNAll` uses it with `AnyCount`.
* **VEX.256 stores.** `Model/Forms/Vex/StoreY.lean` (address size 64) and `StoreY67.lean`
  (address size 32): `vmov_b_mem_run_y`, `vmova_b_mem_run_y` and the `_y67` twins, the model's
  store handler at VEX.L = 1, ending in `wrN 32 σ.mem ea (ymmVal Z reg)`. `Sim/Forms/VexStoreY/Bridge.lean`:
  the 32-byte versions of the 16-byte store bridge (`storeAvx_all256`, `MemAgree.store32`,
  `R.of_store32`, `sim_store32_rip`). For `vmovaps`/`vmovdqa` Kraken checks 32-byte alignment; a
  misaligned address makes its step `False`, the aligned case is the same proof.

**Witnesses** (each applies the headline to a Kraken run whose step is not `False`):

* `Ext/Rot816XWitness.lean`: `headline_ext_rolcl8_witness` (`rol al, cl`, cl = 9, al 0x81 → 0x03)
  and `headline_ext_ror8x_witness` (`ror bl, 9`, bl 0x01 → 0x80), both at counts above the width;
* `Ext/RmwShiftNAllWitness.lean`: `headline_ext_rolClMem_witness` (`rol byte [rsi], cl`, cl = 9,
  stores 2 over 1);
* `Ext/VexStoreYWitness.lean`: `headline_extX_vexStoreY_witness` (`vmovups [rsi], ymm2`, zmm2 with
  `deadbeef` at bits 300-331 and bytes `01..20` low, over 32 bytes `ee`: all 32 bytes become
  `01..20`);
* `Ext/VexStoreYAWitness.lean`: `headline_extX_vexStoreYA_witness`, the same
  store by the aligned `vmovaps [rsi], ymm2` (`c5 fc 29 16`; Kraken's step checks alignment and
  0x600000 is 32-aligned), and `headline_extX_vexStoreYD_witness`, by `vmovdqa [esi], ymm2` at
  address size 32 (`67 c5 fd 7f 16`), so the aligned and the address-size-32 rows each have a
  kernel-checked run whose Kraken step is not `False`.

The test programs `rot816XProg` (16 forms), `rmwShiftNAllProg` (7) and `vexStoreYProg` (8) are
checked against their classifiers and the encoder (`*_classified`, `*_encodes`) and the rejects
lemmas check the neighbours left out (`rot816XB_rejects`: memory destinations, `ah`/`bh`, 32-bit
forms; `rmwShiftNAllB_rejects`: a `rip` base at address size 32, address size 16, registers, 32-
and 64-bit widths, the shifts; `vexStoreYB_rejects`: a `rip` base at address size 32, address
size 16, a memory source, xmm and zmm stores, the load direction).

**Upstream operations.** `vmovaps`/`vmovdqa` are operations upstream Kraken added after the fork,
so `upstreamOpB` must not flag the proved ymm stores: `upstreamOpM` gains
`.avx .W64 .W256 (.vmovaps|.vmovdqa (.mem _) (.avx (.ymm _)))` among its `false` arms and
`a32ProvedB` the four address-size-32 ymm-store arms (no base, base register).
`vexStoreY_not_upstreamOp` is by cases (as `xchg_not_upstreamOp`: `upstream_guard` does not split
the `Option.map` base); `rot816X_not_upstreamOp` and `rmwShiftNAll_not_upstreamOp` are by
`upstream_guard`.

**Features.** `feat_rot816X`, `feat_rmwShiftNAll`: `⊆ []`; `feat_vexStoreY`:
`⊆ [.avx, .avx512f, .avx512vl]`, `feat_vexStoreY_low`: `⊆ [.avx]`. The set-level bounds
(`features_C`, `features_C_low`, `features_ext*`) are unchanged.

The proofs use the state predicate only through the lemmas the existing store and rotate proofs
use (`UserMode64`'s `app_view`, `seg_hidden_attrs`, `log_register_writes` fields in the new
model lemmas); none reads its CR4 or XCR0 fields.

### Counts (EXTEND-ABC §1.7)

Command: `python3 -I test/hw/r4-P4/count.py` (output `test/hw/r4-P4/count.out`). It reads the
three classifiers' pattern lines (each classifier has a soundness theorem) and maps each to its
cell; "extended" marks a cell the base proved at some counts (E7's `S_rot816`, S4's `S_rmwShiftN`,
T5's `S_rmwShiftNAny{,32}`: a literal count within the rotation bound).

* **New cells: 20.** `S_rot816X` 8 (the narrow rotates of a register by `cl`), `S_rmwShiftNAll` 8
  (the narrow rotates of memory by `cl`), `S_vexStoreY` 4 (`vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa
  [m256], ymm`). In §1.7's table these are the 8 "narrow rotates by `cl`" of the shifts row, 8 of
  its 56 memory cells, and the 2 `[m256], ymm` stores of the `vmovups vmovdqu` row; `vmovaps` /
  `vmovdqa` are group E operations (§1.6).
* **Cells extended to every count: 16**, the narrow rotates by `imm8` on a register (8) and on
  memory (8), which were proved only within the bound.
* **Address size 32: 40 (cell, mode) variants** (base register, no base), 24 of them new (the
  rotates by `cl` on memory 16, the ymm stores 8) and 16 the `imm8` memory rotates extended to
  every count. The address-size-64 memory cells are proved with every operand (rip-relative and
  base-less included).

### Statement changes

`RUN/tools/stmtdiff.py . cb9cf48 HEAD` (stage U1's tool, `run-U1/tools/stmtdiff.py`; output
`RUN/logs/stmtdiff.txt`): base 10,316 declarations, head 10,543; changed 8, missing 19, added 246.

* **Changed 8.** The set definitions `S_A`, `S_B`, `S_C` (one appended disjunct each); the
  Boolean guards `upstreamOpM` and `a32ProvedB` (arms added, above); and three guard theorems whose
  old statement became false because a set grew, each replaced by a narrower true one:
  * `not_extX_ymm_store` (`Ext/VexI7.lean`): was "no W256 `vmovups`/`vmovdqu` with a memory
    destination is in `S_extX`"; now the same conclusion under the hypothesis
    `(∃ m', src = .mem m') ∨ (aw ≠ .W64 ∧ (aw ≠ .W32 ∨ m.base = some .rip))`: a memory source
    stays excluded at every address size, a ymm source at address size 16 or 8 and with a `rip`
    base at 32.
  * `not_extX_vmova_out` and `not_extX_upstream_ops`: their first two conjuncts (the `vmovaps` /
    `vmovdqa` stores at W256) gain the same two hypotheses. The other conjuncts are unchanged.
    The narrowed conjuncts are now implied by the address-size conjuncts next to them; they are
    kept so that the conjunct count and order stay the same.
* **Missing 19: statements that described the defects and are false for the fixed model**
  (commit `57b17a1`): the 16 `*_allOnes_ne` / `*_exact_iff` of `Sim/Forms/Rot816/Excluded.lean`
  (the bound of `S_rot816` was exact: the all-ones operand differed at every larger count),
  `store_ignores_upper` and `i7_store_step` (`Model/Forms/Vex/StoreI7.lean`: the store step
  dropped the upper 128 bits), and `model_rol8_9` (`test/c2-aluImm/RolI8Finding.lean`: the model
  gave 0 for `rol al, 9` on 0x80). They were removed; the eight `*_exact_iff` have no counterpart
  (none is possible). The fixed behaviour is stated by the 16 bound-free rotate lemmas `*_all`
  (`Model/Forms/Rot816/SpecAll.lean`), by `vmov_b_mem_run_y`/`vmova_b_mem_run_y`
  (`Model/Forms/Vex/StoreY.lean`: the store step writes all 32 bytes), and by
  `model_rol8_9_fixed`. Their `Axioms.lean` lines went with them.
* **Byte-identical but now coerced.** The store run lemmas whose statement passes a 128-bit value
  to `wme_size` (e.g. the xmm stores, `MovStore`, `Push`) are textually unchanged; since
  `wme_size` takes `BitVec 256`, the elaborated statement has a `setWidth 256` coercion there.
  Their callers rewrite it with `zeroExtend128_256` (`Model/Mem64.lean`). No headline, witness or
  `instrSim_*` statement changed.
* **Added 246**: the new modules' declarations, the 3 `_not_upstreamOp` and 4 `feat_` lemmas,
  `notVex_rot816X`, `notVex_rmwShiftNAll`, `instrSim_sopMNAnyB`/`32B`, `SopMNAnyP`/`32P`, and the
  replacements above.

Proof-only changes to existing files: `RmwAny/ShiftN.lean` and `RmwAny32/ShiftN.lean` (the
bound-generic theorem). Both files' headers say they are generated by T5's tools; they had
already been edited by hand before this stage and are edited by hand again (the tools are a
record, not rerun).

### Shared files (appends, and the guard narrowing above)

`Ext/Set.lean`, `Ext/SetX.lean`, `HeadlineExt.lean`, `HeadlineExtX.lean` (imports, disjuncts,
`instrSim` cases, `notVex_*` appended to `ext_not_vex`); `Ext/UpstreamOps/{A,BC}.lean` (lemmas and
list entries); `Features/{A,BC,Sets}.lean`; `test/headline/Axioms.lean` (146 lines appended, plus
the 25 imports, plus three `example` sections that instantiate the witnesses with the trivial
choice source); `KrakenRefinement.lean` (24 imports). `Ext/UpstreamOps/Guard.lean` and
`Ext/UpstreamOps.lean`, `Ext/VexI7.lean` change as described. No encoder file changed, so there
are no new G-enc rows.

### Gate

The current head's results are the last paragraph of this section; the two paragraphs before it
are superseded and kept as the record of the earlier commits.

Superseded: the stage's check command, at `6b2228e` (`RUN/build-full.out`, `axioms-full.out`, `lockstep.out`):

* `lake build`: "Build completed successfully (2047 jobs)";
* `lake env lean test/headline/Axioms.lean`: 2,533 `ok` lines (the base's 2,387 plus 146), each
  `[propext, Classical.choice, Quot.sound]` or fewer; nothing else after filtering;
* `lake build Lockstep3 HwVec ModelSmoke`: "Build completed successfully (253 jobs)".

Superseded: rerun at `2e80081` (after the docstring edits; `RUN/logs/final-build.out`, `final-axioms.out`,
`final-lockstep.out`): `lake build` "Build completed successfully (2047 jobs)"; Axioms 2,533 `ok`
lines, empty after filtering; `lake build Lockstep3 HwVec ModelSmoke` "Build completed
successfully (253 jobs)". The commit after it changes only this document. The statement diff
against `cb9cf48` (`run-U1/tools/stmtdiff.py`, `RUN/logs/stmtdiff-final.txt`) is unchanged from
`6b2228e`: 8 changed, 19 missing, 246 added.

Superseded: review round 1 (`0f003b8`; `RUN/logs/fix1-check.out`, `r1-axioms-full.out`): `lake build`
"Build completed successfully (2049 jobs)"; Axioms 2,554 `ok` lines (one fewer for the dropped
`store_value_full`, 22 more for `VexStoreYAWitness.lean`, plus its two `example` sections), empty
after filtering; `lake build Lockstep3 HwVec ModelSmoke` "Build completed successfully (253
jobs)". Statement diff (`RUN/logs/stmtdiff-r1.txt`): base 10,316, head 10,590; changed 8 (the
same eight, `not_extX_ymm_store` restated as above), missing 19 (the same), added 293.

Current head (review round 2, `288f0dc`, the last commit touching anything built;
`RUN/logs/r2-check.out`, `r2-axioms-full.out`): `lake build` "Build completed successfully (2049
jobs)"; `lake env lean test/headline/Axioms.lean`: 2,554 `ok` lines, empty after filtering;
`lake build Lockstep3 HwVec ModelSmoke` "Build completed successfully (253 jobs)" (the two
pre-existing module-system warnings). Statement diff against `cb9cf48`
(`RUN/logs/stmtdiff-r2.txt`): base 10,316, head 10,585; changed 8, missing 19 (both as listed
above), added 288.

### Not done, and limits

* **Hardware coverage of the new cells.** The rotate sweep `rot/` uses register destinations and
  one memory operand (`8(%rdi)`, address size 64); `rotmodes/` (second pass) covers the
  rip-relative, base-less and address-size-32 memory rotates at counts above the width, by `imm8`
  and by `cl`. Shapes with a base register at address size 64 other than `8(%rdi)` have no vector
  of their own above the width (T5 ran them within the bound). The ymm
  stores are covered at every operand shape the three suites have (nine address-size-64 modes in
  `vex/mem`, seven in `t2/vec`, the address-size-32 shapes of `t2/a32`).
* **Not admitted:** the ymm stores at address size 16 or rip-relative at address size 32 (the
  narrowed guards state this), and the high-byte rotates `ah`..`bh` (the decode lemmas cover the
  low bytes only).
* **Upstream:** the I-200/I-201 texts are not posted.
* **Docs outside this stage's sections that are now stale (for the coordinator):**
  * README "The extended instruction set", Coverage bullet: "Excluded on purpose because the model
    is wrong there: 8- and 16-bit rotates … (I-6) and the ymm stores … (I-7)";
  * README "Bugs found", rows I-6 and I-7 ("status"), and rows for I-200 / I-201 are not added;
  * README Round 4, stage U1 bullet: "Issues I-1b, I-6, I-7, … are unchanged at ACL2 master"
    (true of U1's model; P4 fixed I-6 and I-7);
  * EXTEND-ABC §1.7 and §3.3/§3.5, EXTEND-2 "Stage S4 as landed": the exclusions are described as
    current;
  * DESIGN §7, the entries I-6 and I-7 (they name `store_ignores_upper`, `i7_store_step` and the
    exactness lemmas, now removed), and the decision rows D-L and D-Q (static exclusion);
  * `doc/evidence/hw-model.md`: presents I-6 as the only live model mismatch and the old counts of
    the six suites above.

## Stage P3 as landed (memory operands of the hand-written instructions)

**At the head of the stage** (after passes 2 and 3 and review round 1): 31 cells, all proved, in
five new `S_D` batches (`SseShufM`, `ShaM`, `VexMovMem`, `EvexMovMem`, `EvexArithMem`), three
witnesses through `headline_extM`. G-enc: `test/genc/r4-P3/check.out` 566 agree,
`checkE.out` 675 agree and 1 `both-reject`, `checkI.out` 504 agree and 2 `both-reject` (each
under GNU as and LLVM MC); U2's `test/genc/u2/check.out` 2006 agree and 3
`enc-none,asm-accepts`. Hardware: 31,000 cases (`run_p3.out`, `run_p3e.out`, `run_p3i.out`),
`unexpected: 0` in each. Axioms.lean: 102 new `#check_std_axioms` lines (43 + 31 + 28; 90
distinct names, 81 not audited before the stage: a theorem is re-audited in each pass block that
changed it, and `features_extM`, `headline_extM` from before the stage are re-audited), three
imports, three `Concrete*` sections. FIPS 180-4 known answers through the memory forms:
`test/hw/r4-P3/sha/ShaKatMem.lean`. The numbers in the pass-1 and pass-2 parts below are those
of their pass where they say so.

Stage U2 proved the register forms of its hand-written instructions over `xstepM`
(`headline_extM`). Pass 1 of this stage adds their memory forms at address size 64: 10 cells,
three new batches of `S_D`, a witness through `headline_extM`. The U1 model implements none of these
forms: the plain model step fails on all 10,000 hardware cases (column `model-fails` of
`test/hw/r4-P3/run_p3.out`), so there was no ACL2 semantics to compare with. **No Kraken defect
and no new issue.** The only disagreement with this CPU is I-130, recorded below and in I-130's
README.

### Cells

Counted as EXTEND-ABC §1.7 counts cells (operation × width × operand kind): **10 cells, all
proved**.
* Six legacy SSE cells with an `m128` source and an xmm0-15 destination (batches `SseShufM` and
  `ShaM`, `Manual/Sim/LegacyMem.lean`): `pshufb`, `palignr`, `pblendw`, `sha256rnds2`,
  `sha256msg1`, `sha256msg2`.
* Four VEX cells (batch `VexMovMem`, `Manual/Sim/VmovMem.lean`): `vmovd xmm, m32`,
  `vmovq xmm, m64`, `vmovd m32, xmm`, `vmovq m64, xmm`.

The list is the ten per-cell theorems: `grep -cE "^theorem instrSimM_[A-Za-z0-9]+M : InstrSimForM
Enc.encX \(fun" KrakenRefinement/Manual/Sim/LegacyMem.lean KrakenRefinement/Manual/Sim/VmovMem.lean`
gives 6 and 4. Each memory cell covers every operand the encoder emits at address size 64:
* base, base + index, index only, every scale, `disp8`/`disp32`, `rip`-relative and absolute;
* every xmm0-15 register.

This is the S7 recipe (`operand_any`, `gshape_split`, `Sim/Lib/AddrAny.lean`). Address size 32
(`67`) is not proved; it is encodable, and the G-enc rows check its encoding.

Kraken has no other memory form of these operations:
* no VEX `pshufb`, `palignr` or `pblendw`;
* no `sha1*` (`grep -n "sha1" .lake/packages/Kraken/Kraken/X64/Syntax.lean` is empty);
* no memory form of `vmovq xmm, xmm` other than the `vmovIn`/`vmovOut` ones above.

The EVEX moves (pass 2) and the `vprord`/`vpsrld`/`vpternlogd` memory forms (pass 3) are in the
sections below.

### Semantics (SDM transcription, `Manual/DecodeMem.lean`, `Manual/ExecMem.lean`)

* **Decode.** `decodeMemM` matches the opcode-table rows of the SDM pages for the memory forms
  (ModRM.mod ≠ 11): legacy `66/NP [REX] 0F 38|3A op /r [ib]`, and VEX.128 `66.0F.W0 6E`/`.W1 6E`,
  `F3.0F 7E`, `66.0F.W0 7E`/`.W1 7E`, `66.0F D6`. It reads the fields up to ModRM and SIB. The
  register forms stay `decodeM`'s, so the two decoders never both match.
* **Interception.** `interceptMemM` intercepts with the same guards as `interceptM`
  (application view, 64-bit mode). `manualStep` tries it only when `interceptM` gives `none`, and
  `xstepM` uses `manualStep` only when the model's own step fails.
* **Execution.** `execMemM` (module docstring, items 1-6) reuses the model's accessors:
  * the #UD/#NM checks of the register forms (`faultM`), from Vol. 2A Table 2-21 (Type 4) and
    Table 2-22 (Type 5), which list the same conditions for memory operands;
  * `x86_effective_addr` for the address and the displacement length;
  * a #GP on a length above 15 or a non-canonical next `rip`;
  * the model's `rme08` for the immediate, read after the displacement;
  * `select_segment_register` with no prefix;
  * the model's `load_bytes_from_ea`/`store_bytes_to_ea` for the access.
* **Alignment.**
  * The legacy `m128` access checks 16-byte alignment (Table 2-21: #GP(0) on a misaligned
    operand, legacy SSE form).
  * `VMOVD`/`VMOVQ` require no alignment. The model's `check_alignment?` is its
    `alignment_checking_enabled_p`, which matches the SDM's #AC(0) condition of Table 2-22. It is
    false under `UserMode64` (`load_bytes_run_noac`, `store_bytes_run_noac`).
* **Results** (Operation sections):
  * the legacy forms use the SDM functions of `Manual/Sdm.lean` with the 16 loaded bytes as SRC
    (or SRC2), and keep bits 511:128 (`memOpResult`, `setLegacy`);
  * the `VMOVD`/`VMOVQ` loads zero bits MAXVL-1:32 (or 63) (`setZero`);
  * the stores write 4 or 8 little-endian bytes.
* **SHA functions.** They are U2's functions, already checked against FIPS 180-4 known answers
  (`test/u2/sha/ShaKat.lean`) and the U2 Python reference (`test/u2/ref/`). This stage adds no
  new SHA function. The memory path is checked against this CPU (hardware section below; the
  witness's `sha256msg1` value is this CPU's) and, since review round 1, by FIPS 180-4 known
  answers through the memory forms: `test/hw/r4-P3/sha/ShaKatMem.lean` runs U2's SHA-256
  sequence with every `pshufb`, `palignr`, `pblendw` and `sha256*` step one `op xmm1, [rdi]`
  instruction (encoder bytes, one Kraken step and one `xstepM` step, which must agree on xmm1)
  and checks the digests of "abc", the 448-bit message and the empty message.

### Statements changed

* **`xstepM_of_not_intercepted`** (`Manual/Step.lean`) gains the hypothesis
  `hm : interceptMemM σ = none`. Without it the statement is false: on an intercepted memory
  form the model fails and `xstepM` now runs `execMemM`. The conclusion is unchanged. Only
  `test/headline/Axioms.lean` names this theorem (twice: U2's line and this stage's); no proof
  uses it (`grep -rn xstepM_of_not_intercepted KrakenRefinement test`).
* **Two guards** (`Manual/Witness.lean` `extMB_cases`, `Manual/WitnessLegacy.lean`
  `extMB_cases_legacy`) listed address-size-64 memory forms among the instructions `extMB`
  rejects. That became false when `S_D` grew (the CONTEXT exception for guard theorems):
  * those forms move to the accepted list;
  * the rejected list now holds the same forms at address size 32, which stay outside `S_D`;
  * nothing else in the two lists changed.
* **Definitions that grew:**
  * `S_D`: three disjuncts appended;
  * `dB`: three classifiers appended;
  * `u2Forms` (`Encoder/Vex.lean`): it takes the address size and has memory arms;
    `sseRM` falls back to U2's `sseRR` on every non-memory operand pair, so no register encoding
    changed.
* **Appends:** `instrSimM_D`, `dB_sound`, `D_u2Op`, `features_D`'s list, `Features/D.lean`
  (`feat_sseShufM`, `feat_shaM`, `feat_vexMovMem`, `feat_vexMovMem_low`), the root imports,
  `test/headline/Axioms.lean`.
* The text of every other existing statement is byte-identical. To check: `git diff 285a812 --
  '*.lean' | grep '^-' | grep -v '^---'` showed, at pass 1, only:
  * the old `u2Forms` arms;
  * the `xstepM_of_not_intercepted` header;
  * the two guards' list lines;
  * docstring lines;
  * the list ends and the `rcases` patterns of `SetD.lean` and `Features/Sets.lean`.

  At the head the same command also shows: the `vpsrld` line of `features` (`Manual/Exec.lean`,
  pass 3), the `avxForms` dispatch line for `vpternlogd` (`Encoder/Vex.lean`, pass 3),
  `manualStep`'s old `| none => none` and the old proof line of `xstepM_of_not_intercepted`
  (`Manual/Step.lean`), and the guard lines of `extMB_cases` and `extMB_cases_evexMem` narrowed
  in pass 3. No line of `test/headline/Axioms.lean` is removed (review round 1 restored three
  U2 lines that pass 2 had overwritten; see pass 2's "Checks").

### What the theorem covers and what it does not (I-130, stores into unmapped pages)

* **SHA with a misaligned operand.** Kraken's SHA arms load with `checkAlign = true` and fault.
  This AMD EPYC 9254 completes (I-130; `run_p3.out`: 300 `mis` cases `ok/fault/fault`). The
  manual semantics follows the SDM and Kraken (#GP). Where Kraken faults, its step is `False`,
  so each cell's simulation holds without saying anything. The proved content covers exactly the
  16-byte-aligned operands Kraken admits. The proofs take the alignment from Kraken's step
  (`loadAvx_all`) and hand it to `load_bytes16_run`. I-130 is unchanged (its README has a
  Stage P3 note).
* **pshufb/palignr/pblendw with a misaligned operand.** CPU, Kraken and the manual semantics
  all fault (300 `mis` cases `fault/fault/fault`).
* **A `vmovd`/`vmovq` store that straddles into an unmapped page.** The CPU and Kraken fault.
  The model with manual semantics completes, because the model's application view has no page
  faults on a store (its `wb` writes any canonical byte): 200 `end` cases
  `fault/fault/MANUAL-RUNS`. Kraken's step is `False` there, so nothing is claimed. This is the
  model's application-view idealisation (DESIGN §3), not a property of the new semantics. Loads
  that straddle fault on all three (200 cases).

### Hardware vectors (`test/hw/r4-P3/`, written before the proofs)

* **Run.** `run_p3.sh WORK > run_p3.out`, on the AMD EPYC 9254. `EmitP3.lean` draws 1,000 cases
  per form (10 forms):
  * eight operand shapes, round-robin, all 16 base registers;
  * `disp32` and `vex3` hints mixed in;
  * every immediate in the first 256 cases of an immediate form;
  * every tenth case a probe: misaligned (`mis`) for the aligned forms; for the others, an
    access straddling the end of the data region into an unmapped page (`end`).

  For each case it records Kraken's result, `xstepM`'s result and whether the plain model fails.
  `p3_hw.c` runs the same bytes from the same state on the CPU, and `check_p3.py` compares.
* **Result:** `unexpected: 0`.
  * 9,000 `in` cases are `ok/ok/ok` (equal register and region hashes; the manual semantics
    reaches exactly Kraken's registers, region, rip and rflags).
  * The probes are as in the previous section.
  * The plain model fails on all 10,000.
* **Self-test.** The CPU run without the instruction (`P3_NOOP=1`) matches Kraken on 215 of the
  9,000 `in` cases: `palignr` 114, `pshufb` 95, `pblendw` 6. This is consistent with no-op inputs
  (an all-zero destination, which the start-state generator gives one register in eight, or a
  `pblendw` immediate of 0), but it was not checked case by case.
* **G-enc** (`test/genc/r4-P3/`, `check.out`): 566 rows. At pass 1, under both GNU as and LLVM
  MC, 560 agreed and 6 were `enc-none,asm-accepts`: the EVEX move and
  `vprord`/`vpternlogd`/`vpsrld` memory control rows, which the encoder refused at pass 1. Passes
  2 and 3 made the encoder emit them; at the head all 566 agree. The rows include the
  address-size-32 (`67`) rows and the `{disp32}`/`{vex3}` rows.
* **U2's G-enc rows rerun** (`test/genc/u2/check.out`): 4 of U2's 9 `enc-none,asm-accepts`
  control rows are memory forms the encoder emits since pass 1. At pass 1 the file read 2004
  agree, 5 `enc-none,asm-accepts` (the diff was those four rows and the totals); at the head,
  after pass 2's EVEX moves, 2006 agree and 3 `enc-none,asm-accepts`.

### Witness (`Manual/WitnessMem.lean`)

`headline_extM_m_witness` runs three instructions at 0x401000, one per new batch, then `ret`:
* `pshufb xmm1, [rsi]` (`66 0f 38 00 0e`);
* `sha256msg1 xmm11, [rsi]` (`44 0f 38 cc 1e`);
* `vmovq [rsi], xmm1` (`c5 f9 d6 0e`).

The bytes are GNU `as` output, and `mImage_checkX` proves the encoder emits them. The start
state is rsi = 0x600000, the 16-byte-aligned bytes `01 02 .. 10` there, and the vector registers
of `startL`. `m_steps` is the Kraken run to `mPost`. `m_post` proves that Kraken's functions give
this CPU's values (`test/hw/r4-P3/mw.c`, `mw.out`):
* xmm1 = `ff00112233445566778899aabbccddee`;
* xmm11 = `77c92313a0d64fa36296da462469859f`;
* stored bytes `ee dd cc bb aa 99 88 77`.

The model run exists by `headline_extM`, and the witness rules out a zero-step run. A concrete
`SailChoice` instance is in `test/headline/Axioms.lean` (section `ConcreteP3`).

### Checks

The gate passes:
* `timeout 7200 lake build`;
* `test/headline/Axioms.lean`, with only the three standard axioms;
* `lake build Lockstep3 HwVec ModelSmoke`.

New lines in Axioms.lean (pass 1): 43 `#check_std_axioms` under "Stage P3", one import, the
`ConcreteP3` section.

### Pass 2: the EVEX `vmovdqu32`/`vmovdqa32` memory forms

**12 more cells, all proved** (22 in the stage), counted as EXTEND-ABC §1.7 counts cells:
`vmovdqu32` and `vmovdqa32` × 128/256/512 bits × load (`m → reg`) and store (`reg → m`), every
register 0-31, every address-size-64 operand the encoder emits. They form one new `S_D` batch,
`EvexMovMem` (`Manual/Sim/EvexMem.lean`). Two generic theorems prove them,
`instrSimM_evexLoadM u w` and `instrSimM_evexStoreM u w`, for `u` (unaligned or aligned) and each
width `w`; `instrSimM_evexMovMem` combines the twelve instances. `grep -cE "^theorem
instrSimM_evex(Load|Store)M " KrakenRefinement/Manual/Sim/EvexMem.lean` gives 2, and
`EvexMovMem` lists the 12 forms.

* **`disp8*N`.** EVEX scales a one-byte displacement by the access size; the model's
  `x86_effective_addr` does not. The encoder therefore emits these forms with `memMod aw .long`:
  a base register always takes a 32-bit displacement, so ModRM.mod is never `01`. Both
  assemblers emit the same bytes under `{disp32}` (G-enc below). `decodeEvexMem` refuses
  mod = `01`, so a `disp8` EVEX form from another assembler is not intercepted, and the model
  step still fails on it. This is a restriction of the encoder, not of Kraken's semantics.
* **Decoder** (`decodeEvexMem`, `Manual/DecodeMem.lean`): `62`, map `0F`, `W0`, `vvvv = 1111`,
  `V̄' = 1`, no masking (`aaa = 0`, `z = 0`), `b = 0`, `L'L ≠ 11`, pp `F3` (`vmovdqu32`) or `66`
  (`vmovdqa32`), opcode `6F` (load) or `7F` (store). Register = `R'R` + ModRM.reg; index and base
  from `X`/`B` as in VEX.
* **Executor** (`execMemM`, `Manual/ExecMem.lean`): the load is `load_bytes_from_ea` of
  16/32/64 bytes, written zero-extended into the zmm register; the store is `store_bytes_to_ea`
  of the register's low 16/32/64 bytes. `vmovdqa32` passes `check_alignment = true`
  (SDM: Type E1, #GP for a misaligned operand); `vmovdqu32` passes the model's
  `alignment_checking_enabled_p` (false under `UserMode64`), the SDM's #AC condition. The model's
  accessors are used at 32 and 64 bytes: the Sail type comment lists at most 16, but the Lean
  functions are total and the proofs (`load_bytes_runW`, `store_bytes_runW`) run them at 16, 32
  and 64.
* **Kraken.** `loadAvx`/`storeAvx` with `checkAlign` true for `vmovdqa32`, false for
  `vmovdqu32`; a misaligned `vmovdqa32` access is Kraken's `gp_unaligned`, where the simulation
  holds without content. The cells take the alignment from Kraken's step (`loadAvxW_all`,
  `storeAvxW_all`), as in pass 1.
* **Store bridge for 32/64 bytes** (`Manual/Sim/EvexMemRun.lean`): `MemAgree.storeN64`,
  `R.of_storeN64`, `sim_storeN64_ripM` (stores of up to 64 bytes).
* **Hardware** (`test/hw/r4-P3/EmitP3E.lean`, `run_p3e.sh`, `run_p3e.out`; `p3_hw.c` and
  `check_p3.py` reused unchanged): 1,000 cases per form, 12,000 in all, written and run before
  the proofs. `unexpected: 0`.
  * 10,800 `in` cases `ok/ok/ok` (`vmovdqa32` operands aligned to the access size).
  * 600 `mis` probes for `vmovdqa32` `fault/fault/fault`: about half are 16-byte aligned but
    misaligned for 32 or 64 bytes, the rest odd.
  * 300 `end` loads of `vmovdqu32` straddling into an unmapped page `fault/fault/fault`; 300
    `end` stores `fault/fault/MANUAL-RUNS`, the same application-view idealisation as pass 1's
    `vmovq` stores (no page faults on a model store; Kraken's step is `False`, nothing is
    claimed).
  * The plain model fails on all 12,000. The no-op self-test matches Kraken on 0 cases.
* **G-enc** (`test/genc/r4-P3/RowsE.lean`, `checkE.out`): 676 rows over the 12 forms, every
  register 0-31, every operand shape, address sizes 64 and 32, `{disp32}`. GNU as and LLVM MC
  each, at pass 2: 672 agree, 1 `both-reject` (memory to memory), 3 `enc-none,asm-accepts` (the
  `vprord`/`vpternlogd`/`vpsrld` memory controls); at the head (after pass 3) 675 agree, 1
  `both-reject`. Reruns: pass 1's `check.out` at pass 2 563 agree and
  3 `enc-none,asm-accepts` (its 3 EVEX move controls now agree), at the head 566 agree; U2's `test/genc/u2/check.out`
  now 2006 agree and 3 `enc-none,asm-accepts` (2 EVEX memory controls now agree).
* **Definitions that grew:** `u2Forms.evexMov` gains the two memory arms (`Enc.evexMemForms`;
  before, a memory operand gave `none`, so no existing encoding changed); `decodeMemM`'s `62`
  branch calls `decodeEvexMem` (it returned `none`); `execMemM` gains four arms; `S_D` and `dB`
  one disjunct each. Appends: `instrSimM_D`, `dB_sound`, `D_u2Op`, `features_D`'s list,
  `feat_evexMovMem` (AVX512F, AVX512VL), the root import, Axioms.lean. No existing theorem
  statement changed, and no guard needed narrowing (no `extMB` reject list held an EVEX memory
  move): `git diff d631447 -- '*.lean' | grep '^-' | grep -v '^---'` shows only docstring lines,
  `decodeMemM`'s old `62` line, and the list ends and `rcases` patterns of `SetD.lean` and
  `Features/Sets.lean`.
* **Witness** (`Manual/WitnessEvexMem.lean`): `headline_extM_em_witness` runs
  `vmovdqu32 xmm17, [rsi]` (`62 e1 7e 08 6f 8e 00 00 00 00`) and `vmovdqa32 [rsi], xmm1`
  (`62 f1 7d 08 7f 8e 00 00 00 00`), then `ret`, from zmm17 all ones, rsi = 0x600000 and the
  aligned bytes `01 .. 10`. `em_post` gives this CPU's values (`test/hw/r4-P3/ew.c`, `ew.out`,
  assembled with `{disp32}`): zmm17 = `100f0e0d0c0b0a090807060504030201` zero-extended to 512
  bits, data `ff ee dd .. 11 00`. `extMB_cases_evexMem` checks that `extMB` accepts the 12 forms
  and rejects their address-size-32 neighbours and the `vprord`/`vpsrld`/`vpternlogd` memory
  forms.
* **Checks:** the gate passes; 31 new `#check_std_axioms` lines under "Stage P3, pass 2", one
  import, section `ConcreteP3EM`. (This said 34 until review round 1: pass 2's rename of its
  witness names from `e*` to `em*` had also rewritten the three U2 lines `Manual.e_post`,
  `Manual.e_steps`, `Manual.headline_extM_e_witness` into duplicates of pass 2's own lines,
  dropping the U2 witness from the audit. Review round 1 restored them byte-identical to the
  base.)

### Pass 3: the EVEX `vprord`, `vpsrld`, `vpternlogd` memory forms

**9 more cells, all proved** (31 in the stage), counted as EXTEND-ABC §1.7 counts cells:
`vprord`, `vpsrld` (by an immediate) and `vpternlogd` × 128/256/512 bits, a memory last source
(`m128`/`m256`/`m512`, no broadcast), every register 0-31, every address-size-64 operand the
encoder emits. They form one new `S_D` batch, `EvexArithMem` (`Manual/Sim/EvexMemI.lean`). One
generic theorem proves them, `instrSimM_evexArithM o w` for the operation `o : ArithK` and the
width `w`; `instrSimM_evexArithMem` combines the nine instances. `grep -cE "^theorem
instrSimM_evexArithM " KrakenRefinement/Manual/Sim/EvexMemI.lean` gives 1, and `EvexArithMem`
lists the 9 forms.

* **Encoder** (`Enc.evexMemFormsI`, `Enc.evexMemHeadV`, `Encoder/Vex.lean`): `vprord`
  `EVEX.66.0F.W0 72 /0 ib`, `vpsrld` `72 /2 ib` (EVEX at every width: VEX has no memory form of
  the immediate shift), `vpternlogd` `EVEX.66.0F3A.W0 25 /r ib`; the destination (`vprord`,
  `vpsrld`) or the first source (`vpternlogd`) in `EVEX.V̄'vvvv`; a 32-bit displacement after
  every base register, as in pass 2 (no `disp8*N`). Before, these memory operands gave `none`,
  so no existing encoding changed (pass 1's and pass 2's G-enc reruns below).
* **Decoder** (`decodeEvexMemI`, `Manual/DecodeMem.lean`): `62`, pp `66`, W0, `z = 0`, `b = 0`,
  `aaa = 0`, `L'L ≠ 11`, ModRM.mod `00` or `10`; map `0F` opcode `72` with ModRM.reg 0 or 2, or
  map `0F3A` opcode `25`; `vvvv` = `V̄'vvvv` inverted. `decodeMemM`'s `62` branch tries it only
  where `decodeEvexMem` finds no move. On the `/0`, `/2` forms it requires EVEX.R̄ = R̄' = 1, the
  encoder's bytes (since review round 1; before, as in U2's register decoder, they were not
  checked). Other values are not intercepted, so `xstepM` gives them no semantics: no hardware
  vector covers them.
* **`MemDec` gains a field** `vvvv : BitVec 5 := 0`. The positional `MemDec.mk` terms in the
  statements of passes 1 and 2 (`decodeLegacyMem_eq`, `decode_legMem`, `decodeVexMemBody_eq`,
  `decode_vexMem`, `decode_evexMem`) gain the trailing `0`; these are proof-help lemmas of this
  stage, not base statements, and nothing else in them changed.
* **Executor** (`execMemM`, `Manual/ExecMem.lean`): `load_bytes_from_ea` of `4·KL` bytes without
  the alignment check (the pages cite Exceptions Type E4, whose only alignment row is #AC, so
  `check_alignment?` is `alignment_checking_enabled_p` as for `VMOVDQU32`), then the SDM
  functions of the register forms (`prordImm`, `psrldImm`, `pternlogd`, `Manual/Sdm.lean`) with
  the loaded value as the source (SRC3 for `vpternlogd`), the immediate read after the
  displacement with the model's `rme08`, the result zero-extended (`setZero`).
* **`features`** (`Manual/Exec.lean`): EVEX `vpsrld` below 512 bits now lists `:AVX512VL` as
  well, as the SDM's opcode table does (U2 had only the 512-bit EVEX form). The model's
  `feature_flags_fn` is 1 for every feature, so this changes no fault.
* **Kraken.** `src.interp` with `checkAlign` false (`loadAvx`), then `mapLanes`/`ternaryLogic`;
  `evexArith_instrEffect` states it, and `arith_bridge` connects it to the manual result through
  U2's `prord_eq`, `psrld_eq`, `ternaryLogic_eq_pternlogd`.
* **Hardware** (`test/hw/r4-P3/EmitP3I.lean`, `run_p3i.sh`, `run_p3i.out`; `p3_hw.c` and
  `check_p3.py` reused unchanged): 1,000 cases per form, 9,000 in all, written and run before the
  proofs. `unexpected: 0`.
  * 8,100 `in` cases `ok/ok/ok` (any alignment; every immediate 0-255 in the first 256 cases of
    each form).
  * 900 `end` probes (the access straddles into the unmapped page) `fault/fault/fault`.
  * The plain model fails on all 9,000.
  * No-op self-test: the CPU without the instruction matches Kraken on 377 of the 8,100 `in`
    cases: `vpsrld` 315, all with an immediate of 32 or more (the result is zero, so the case
    matches when the destination was already zero, which the start-state generator gives one
    register in eight), `vpternlogd` 62 over various immediates (a destination and first source
    of all zeros or all ones make many immediates return the destination; not checked case by
    case), `vprord` 0.
* **G-enc** (`test/genc/r4-P3/RowsI.lean`, `checkI.out`): 506 rows over the 9 forms, every
  register 0-31 in both register fields, every operand shape, address sizes 64 and 32,
  immediates 0, 1, 7, 31, 32, 33, 0x80, 0x96, 0xca, 0xff, `{disp32}`. GNU as and LLVM MC each:
  504 agree, 2 `both-reject` (a memory second source of `vpternlogd`, a memory destination of
  `vprord`). Reruns: pass 1's `check.out` now 566 agree (its 3 `enc-none,asm-accepts` controls,
  the memory forms of these operations, now agree); pass 2's `checkE.out` now 675 agree and 1
  `both-reject` (its 3 controls likewise); U2's `test/genc/u2/check.out` is unchanged.
* **Guards that became false** (the CONTEXT exception (a)): `extMB_cases` (`Manual/Witness.lean`)
  rejected `vpsrld xmm/ymm, [rdi], 3` at address size 64, and `extMB_cases_evexMem`
  (`Manual/WitnessEvexMem.lean`) rejected `vprord`, `vpsrld zmm` and `vpternlogd` with a memory
  source at address size 64. Those forms move to the accepted lists; the rejected lists now hold
  the same forms at address size 32, which no `S_D` batch contains. Nothing else changed.
* **Definitions that grew:** `u2Forms` (three memory arms), `decodeMemM` (the `62` fallback),
  `execMemM` (three arms), `MemDec` (one field), `features` (`vpsrld`), `S_D`, `dB` (one
  disjunct each). Appends: `instrSimM_D`, `dB_sound`, `D_u2Op`, `features_D`'s list,
  `feat_evexArithMem` (AVX512F, AVX512VL), the root import, Axioms.lean.
* **Witness** (`Manual/WitnessEvexMemI.lean`): `headline_extM_im_witness` runs
  `vpternlogd xmm1, xmm2, [rsi], 0x96` (`62 f3 6d 08 25 8e 00 00 00 00 96`),
  `vprord xmm17, [rsi], 8` (`62 f1 75 00 72 86 00 00 00 00 08`, `V̄' = 0`) and
  `vpsrld xmm3, [rsi], 4` (`62 f1 65 08 72 96 00 00 00 00 04`), then `ret`, from the `startL`
  registers (bits 511:128 set) with zmm17 all ones, rsi = 0x600000 and the bytes `01 .. 10`.
  `im_post` gives this CPU's values (`test/hw/r4-P3/iw.c`, `iw.out`, assembled with
  `{disp32}`): zmm1 = `ceb392d182a0d6c08b335cb3daeaba86`, zmm17 =
  `0d100f0e090c0b0a0508070601040302`, zmm3 = `0100f0e000c0b0a00080706000403020`, each
  zero-extended to 512 bits.
* **Checks:** the gate passes; 28 new `#check_std_axioms` lines under "Stage P3, pass 3", one
  import, section `ConcreteP3IM`.

### Not done

* **EVEX `disp8*N`** forms (ModRM.mod = `01`): not emitted by the encoder and not intercepted
  (pass 2).
* **Broadcast** (`EVEX.b = 1`, `m32bcst`) forms of `vprord`, `vpsrld` and `vpternlogd`: Kraken's
  syntax has no broadcast operand; not intercepted.
* **Address size 32** (`67`) for the 31 cells: encodable, G-enc rows agree, not proved. Needs a
  `p4 = true` `execMemM` path and the address-size-32 operand lemmas (`Sim/Lib/AddrAny32.lean`).
  Estimate: about a day.
* **Independent Python reference.** No new one was written for the memory path (neither for
  the data path nor a decoder comparison over random bytes). The data functions are U2's
  (Python-checked) and FIPS known answers now run through the memory forms (`ShaKatMem.lean`).
  Addressing, alignment and access are compared with the CPU on encoder bytes only, so the
  decoder's behaviour on byte patterns the encoder never emits (reserved EVEX bits and the like)
  has no second reference. A Python decoder over random bytes, compared with `decodeMemM`, would
  take about half a day.
* The hardware ran on this AMD CPU only; no Intel CPU was tested.

## Round 4 as integrated

Integration branch `r4-int`. It starts from main `6b9744c` (round 3) and its head is the commit
that adds this section; the last commit that changes anything built is `7869f07`. The counts
below were taken at `7869f07` and checked again at the head. The coordinator wrote this section
and the reconciliation notes marked "Integration note" or "Round 4" in the other documents.

### Merge order and hand fixes

| step | commits | what the coordinator did by hand |
|---|---|---|
| U1 | `b40d1c4` … `882a984` (on the branch directly) | nothing |
| F | merge `3ab1478`, then `cb9cf48` | the union merge kept both stages' document titles in this file; `cb9cf48` drops one (conflicts only in `README.md`, this file and `test/headline/Axioms.lean`) |
| S | `258d049` … `cbca0e2` (on the branch directly, from `cb9cf48`) | nothing |
| P1, P2, P5 | merges `6ac13f4`, `1f2f5de`, `ddd1107`, then `285a812` | the union merge left the proof lists of `A_not_upstreamOp` (`Ext/UpstreamOps/A.lean`) and `features_A` (`Features/Sets.lean`) with one `]` per stage. `285a812` joins them into one list and restores the `feat_guard` proof lines of `feat_p1a32` and `feat_p2BtcMR` (`Features/A.lean`), which the merge had dropped. No statement changed |
| P4 | merge `e4e9a5b` (P4 was based on `cb9cf48`), then `bfc51ef` | P4's fix P4-b (I-7) makes `wme_size` take `BitVec 256`, and P1's push/pop and P2's `btc` model proofs had been written for the 128-bit `wme_size`. `bfc51ef` adds five lemmas: `wme_size8_run256`, `wme_size2_run256`, `bits256_setWidth` and `trunc256_setWidth` in `Model/Forms/PushPop/PushM.lean`, and `ofInt256_loghead8` in `Model/Forms/P2/BtcMR.lean`. It rewrites with them (and with P4's `zeroExtend128_256`) in `PushPop/{PushI,PushM,PopM,M67}.lean` and `P2/BtcMR.lean`. It also resolves the guard docstrings of `Ext/UpstreamOps.lean` by hand joins the list tails of `ext_not_vex`, `A_not_upstreamOp` and `features_A`, and restores the `feat_guard` proof line of `feat_adx`. Statement diff `e4e9a5b` → `bfc51ef`: 0 changed, 0 missing, 5 added (the five lemmas) |
| P3 | merge `7869f07` (P3 was based on `285a812`) | conflicts only in the root `KrakenRefinement.lean`, `README.md`, this file and `Axioms.lean`, resolved by union. No Lean change was needed: P3's memory path does not go through the proofs P4 changed |
| docs | this commit | the reconciliation listed in the next subsection; no `.lean` file changed |

### Reconciliation of the stages' "for the coordinator" lists

Every item of the lists in U1, S, P1, P2 and P4 was checked against the code before any text
changed. Historical text is kept; a short note marks what round 4 changed.
- README: the issue table rows for I-6, I-7, I-110, I-130 and I-131; new rows for I-160, I-200
  and I-201; the round-3 I-131 and U2 bullets; the Coverage bullet; the U1 bullet; Model scope;
  Trusted base; a paragraph on the pinned state under the headline; a summary at the top of
  "Round 4".
- DESIGN:
  - the pins table (model provenance), the status line and the module count (77);
  - the PSHUFB row of §2.3;
  - §3.8 (ADX and P3's memory cells in the feature assumptions), §4.3 (the `btc [m], r` arm) and
    §4.4 (ADX among the assumed features);
  - §5.5/§5.6 (those runs used the round-3 pin), §6.6 (a row EXT-4) and §6.8 (the removed I-6/I-7
    lemmas);
  - §7: I-6, I-7, I-110 and I-130 updated; new entries I-140, I-200 and I-201;
  - §8: D-L and D-Q superseded.
- EXTEND-3, EXTEND-ABC, EXTEND-2 and PORT-KRAKEN-MAIN: "(proved in round 4, EXTEND-4 Stage X)"
  notes where they call a form unproved or excluded.
- `doc/evidence/hw-model.md`: an update block. Its main run was made on the model before the I-6
  fix and not repeated after it.
- The Lean docstrings named in the lists were already current at `7869f07` and are unchanged:
  `Ext/T3.lean` (P1 updated it), `Ext/T4BtcM.lean` (P2) and `Features/Defs.lean` (S).
- DESIGN's PSHUFB row (U1's item "DESIGN.md:504") got a note only: PSHUFB still model-errors,
  now because ACL2 has no PSHUFB. DESIGN §4.4 had already been updated by U1 and P4.

### Statement changes against round 3

Command: `python3 -I RUN/tools/stmtdiff.py . 6b9744c HEAD`, stage U1's tool, which compares every
theorem header and def/structure text under `KR/`, `KrakenRefinement.lean` and `test/`. It finds
10,090 declarations at the base and 11,366 at the head: 23 changed, 23 missing, 1,299 added.
Separately, 27 changed only by `.Mode_64bit` being inserted. Every changed or missing declaration,
by the stage that justified it:

| stage | changed (C) / missing (M) | reason |
|---|---|---|
| U1 | the 27 `.Mode_64bit` statements (`KR/Model/Forms/{MemSrc,Vex}`, `Model/Lib/Vex*.lean`, `KR/Sim/Forms/{AddrAny,AddrAny32X,MemSrc,Vex,VexA}`) | the VEX helpers take the processor mode; at `.Mode_64bit` each says what it said |
| U1 | M `dispatch_three_byte_error`, `xstep_none_legacy` | false once the three-byte maps are translated (I-140); replaced by `three_byte_error`, `xstep_none_legacy3` |
| S | C `userInitVal`, `UserMode64.ctrs`, `faultM`, `execM`, `faultM_user`; M `osxsave_gap`, `faultM_user'` | the pin (CR4 `0x620` → `0x40620`, XCR0 `0` → `0x2E7`) and the modelled #UD, by user decision (CONTEXT exception (b)) |
| P1, P2, P5, P4 | C `S_A` | appended disjuncts `S_p1`, `S_p1a32`, `S_p2BtcMR`, `S_adx`, `S_rmwShiftNAll` |
| P4 | C `S_B`, `S_C` | appended `S_rot816X`, `S_vexStoreY` |
| P2 | C `btc_mem_reg_not_extX`; C `not_extX_upstream_ops` (its `btc [m], r` conjunct); C `upstreamOpM` (arms) | guards made false by set growth, narrowed (exception (a)) |
| P4 | C `not_extX_ymm_store`, `not_extX_vmova_out`; C `not_extX_upstream_ops` (its two ymm-store conjuncts); C `upstreamOpM`, `a32ProvedB` (arms) | the same; the ymm stores |
| P4 | M the 16 `*_allOnes_ne`/`*_exact_iff` of `Sim/Forms/Rot816/Excluded.lean`, `store_ignores_upper`, `i7_store_step`, `model_rol8_9` | statements of the defects I-6/I-7, false for the fixed model; the fixed behaviour is `*_all`, `vmov_b_mem_run_y`, `vmova_b_mem_run_y`, `model_rol8_9_fixed` |
| P3 | C `S_D`, `dB`, `u2Forms` (address size and memory arms), `avxForms` (the `vpternlogd` dispatch line), `features` (EVEX `vpsrld` below 512 bits lists AVX512VL), `manualStep` (tries `interceptMemM`) | definitions that grew; no register encoding changed |
| P3 | C `xstepM_of_not_intercepted` (gains `interceptMemM σ = none`); C `extMB_cases`, `extMB_cases_legacy` | false without the change once `S_D` grew; only `Axioms.lean` names the first |

Declarations born in round 4 and changed later in the round, so not visible against `6b9744c`
(`stmtdiff.py . cb9cf48 HEAD`: 28 changed, 21 missing):
- P5's five feature bounds `features_A`, `features_ext`, `features_extX`, `features_extX_low` and
  `features_extM` each gain `.adx` (exception (a)). They were born in stage F.
- P3's positional `MemDec.mk` terms, stage-internal.
- Stage P4 notes that the store run lemmas passing a 128-bit value to `wme_size` are textually
  unchanged but now elaborate with a `setWidth 256` coercion.

**The four headline statements are byte-identical.** `git grep -h -E '^theorem
(headline|headline_ext|headline_extX|headline_extM) ' <rev> -- 'KrakenRefinement/*.lean' |
md5sum` gives `7ed498f77e57870c5050e572f60ce90e` at both `6b9744c` and `HEAD`. `RefinementFor`,
`RefinementForM`, `R` and `UserMode64` keep their text. What the theorems mean changed only
through `userInitVal` (stage S) and the grown sets.

### New cells, per stage (counted as EXTEND-ABC §1.7)

| stage | cells | under | other | command |
|---|---|---|---|---|
| U1, F, S | 0 | | | |
| P1 | 6 | `headline_ext` | 8 (cell, mode) variants at address size 32 (`S_p1a32`: 4 predicates × base register / no base) | `grep -A3 '^def S_p1' KrakenRefinement/Sim/Forms/PushPop/Batch.lean \| grep -oE '\b(PushI\|PushM\|PopM)(64\|16)(Any)?\b' \| sort -u \| wc -l` → 6; `grep -A2 '^def S_p1a32' KrakenRefinement/Sim/Forms/PushPop/Batch32.lean \| grep -oE '\b(PushM\|PopM)(64\|16)A32\b' \| sort -u \| wc -l` → 4 |
| P2 | 3 | `headline_ext` | not §1.7 residue (an upstream-only operation) | `grep -c '^def btcMR.*B : Instr' KrakenRefinement/Sim/Forms/P2/Classify.lean` → 3 |
| P5 | 8 | `headline_ext` | | `grep -h "^def Ad[co]x" KrakenRefinement/Sim/Forms/Adx/*.lean \| wc -l` → 8 |
| P4 | 20 | `headline_ext` (16 rotates), `headline_extX` (4 ymm stores) | 16 cells extended to every count; 40 address-size-32 variants, 24 of them new | `python3 -I test/hw/r4-P4/count.py` (equal to the committed `count.out`) |
| P3 | 31 | `headline_extM` (over `xstepM`) | | `grep -cE "^theorem instrSimM_[A-Za-z0-9]+M : InstrSimForM Enc.encX \(fun" KrakenRefinement/Manual/Sim/LegacyMem.lean KrakenRefinement/Manual/Sim/VmovMem.lean` → 6 + 4; `sed -n '/^def EvexMovMem/,/^$/p' KrakenRefinement/Manual/Sim/EvexMem.lean \| grep -c 'i = '` → 12; `sed -n '/^def EvexArithMem/,/^$/p' KrakenRefinement/Manual/Sim/EvexMemI.lean \| grep -c 'i = '` → 9 |
| **total** | **68** | 37 under `RefinementFor`, 31 under `RefinementForM` | 32 new (cell, mode) variants; 16 cells extended | |

The §1.7 residue went from 25 (EXTEND-3) to 19 after P1 and to **1** after P4 (16 rotates by
`cl`, 2 ymm stores). The one left is `bswap r16`, which Kraken leaves `undefined` and the encoder
refuses (`Sim/Forms/ExtMisc/Bswap.lean`).

### Issues

- **Opened:**
  - I-140 (U1): two U2 statements false with the three-byte maps; resolved in the repository.
  - I-160 (S): the model has no VEX/EVEX #UD for OSXSAVE/XCR0; open, and harmless under the pin.
  - I-200 and I-201 (P4): the translator fixes for I-6 and I-7. Fixed locally; upstream texts
    ready and not posted.
- **Closed:** I-3 (U1, the translator is pinned) and I-131 (S, user decision). I-6 and I-7 are
  fixed locally by I-200/I-201. Their upstream issues (rems-project/sail-x86-from-acl2#8, #9)
  stay open.
- **Unchanged:** I-1b, I-9, I-110 and I-111, also at ACL2 `7b6e9d0703`. I-110 no longer blocks
  `btc [m], r` at address size 64 (P2). I-130 is reconfirmed by P3: 300 misaligned SHA cases.
- **Unused id ranges:** I-150.. (F), I-170.. (P1), I-180.. (P2), I-190.. (P3), I-210.. (P5).
- **No Kraken defect was found in round 4.**

### Hardware vectors added this round

New one-instruction vectors run on this CPU (AMD EPYC 9254, Zen 4) against Kraken and the model
(U1: the model only, raw bytes; P3: `xstepM`):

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
grep -h 'classes by tag' test/hw/r4-P4/{rot,rotmodes}/run.out; grep -hP '^TOTAL\t\t' test/hw/r4-P3/run_p3*.out`.
For P3 the first `TOTAL` line of each file is the run; the second is the no-op self-test.

The following are not counted above:
- Stage S's checks without the CPU: PinCheck, 9,800 model/manual cases under four CR4/XCR0
  values, and FaultGrid, 131,584 points against the SDM fault table (`test/hw/r4-S/run.out`).
- Stage P4's reruns of existing suites: the 156 VEX.256 store vectors (`test/hw/r4-P4/ymm/`) and
  45 suites (`test/hw/r4-P4/hwcmp.txt`).
- Stage F's probe output (`test/hw/intel-probe/amd-epyc-9254.out`).

**Rerun at the integration.** P1's and P2's suites were written on the model before P4's
`wme_size` change, so the coordinator reran both on the integrated model. The commands were
`test/hw/r4-P1/run.sh WORK` and `test/hw/r4-P2/run.sh WORK 8`.
- P1: the output equals the committed `run.out` apart from the CPU-name line, and `mutate.out`
  is identical.
- P2: with 8 shards in place of 16, the output has the same lines in another order, and the same
  classes (`{"agree": 476, "MODEL WRONG": 44}`).

The suites of S, P5 and P3 were then rerun on the integrated model (head `3317342`) with their
scripts (`test/hw/r4-P5/run.sh`, `test/hw/r4-S/run.sh`, `test/hw/r4-P3/run_p3{,e,i}.sh`): all five
exit 0, and each output is identical to the committed `.out` file apart from lines naming the CPU or
timings (`diff` after `grep -v -i 'cpu\|model name\|elapsed\|seconds'`).

### Gate (at `7869f07`, this worktree)

- `timeout 7200 lake build`: "Build completed successfully (2155 jobs)".
- `timeout 1800 lake env lean test/headline/Axioms.lean`: 2,884 `ok` lines, one per
  `#check_std_axioms`/`#check_axioms_le` line (2,247 at `6b9744c`), and 12 `#print axioms`
  results. Every axiom list is a subset of `[propext, Classical.choice, Quot.sound]`: 2,200 with
  all three, 319 `[propext, Quot.sound]`, 337 `[propext]`, 28 `[]`.
- `timeout 3600 lake build Lockstep3 HwVec ModelSmoke`: "Build completed successfully (253 jobs)",
  with the two known module-system warnings.

The build was cached, so the gate took a few minutes.

### Known gaps / not done (from every stage's Not-done list)

- **Intel runs.** `bsr r32` with a zero source (DESIGN §3.8, named idealisation) and I-130 need a
  run of `test/hw/intel-probe/` on an Intel CPU. *Done on 2026-12-11* on an Intel Core i7-12650H
  (`test/hw/intel-probe/intel-i7-12650h.out`): `bsr r32` with a zero source keeps the destination,
  as on AMD, and the misaligned SHA forms raise #GP, as Kraken says. Every hardware vector of round 4 ran on one AMD
  Zen 4 only. No CPU-feature value was checked on hardware (F).
- **I-160** stays open. The model raises no OSXSAVE/XCR0 #UD; `xstepM` inherits that for the VEX
  forms the model executes. It is harmless under the pin.
- **Upstream reports** are drafted and not posted, by user decision:
  - I-200 and I-201 (the fixes for sail-x86-from-acl2#8 and #9);
  - the MOVMSKPD/S fix ACL2 master made (U1);
  - I-160 (not filed).
- **Address size 16** is out everywhere; Kraken has no encoding for it.
- **Address size 32** is not proved for:
  - P3's 31 cells (encodable, and the G-enc rows agree; about a day of work);
  - P5's four memory cells (128 hardware probes agree; about `Mem.lean` plus a decode lemma);
  - `btc [m], r` (false, I-111);
  - the ymm stores with a `rip` base (no encoding).
- **EVEX forms (P3).** `disp8*N` (ModRM.mod = 01) is neither emitted nor intercepted.
  Broadcast `m32bcst` is not in Kraken's syntax. No independent Python reference checks the
  memory path's decoder on bytes the encoder never emits (about half a day).
- **`btc` (P2).** A memory offset, no base or a `rip` base, and 8 bits stay excluded. I-110
  itself is not fixed.
- **P4.**
  - The high-byte rotates `ah`..`bh` are not admitted.
  - Base-register shapes at address size 64 other than `8(%rdi)` have no hardware vector above
    the rotation width.
  - No `rotmodes/` vector has masked count 1, so OF at count 1 rests on `rot/` and T5.
- **Witnesses (P1).** Each witness steps one encoding per cell: `68 id` at W64 and `66 6A ib`
  at W16 are covered by the proof and the hardware but are not stepped.
- **I-140.** The counterexample is executed only (ModelSmoke `smoke3`, `issues/140-…/after.out`).
  No Lean theorem says that MOVBE takes no error arm.
- **Stage S.**
  - There is no whole-step "old pin = new pin" theorem; it is false in general, and the
    agreement rests on the `ctrs` census and on PinCheck.
  - The CR4 bits Linux sets but no proved path reads are left 0.
  - `Manual/OldPin.lean` has about 75 lines of private copies of fetch/EVEX-dispatch lemmas over
    `FetchPins`.
  - The SATISFIABILITY runs of DESIGN §5.5/§5.6 and the `satisfiability/` checkers still use
    CR4 = `0x620`.
- **Evidence not repeated on the fixed model.** `doc/evidence/hw-model.md`'s main run (42,525
  vectors, 436 I-6 MODEL WRONG) was repeated on U1's model but not after P4. (The suites of S, P5
  and P3 were rerun after P4 and agree; above.)
- **F.** `featuresNeeded` is transcribed from the SDM, not derived from the encoder's bytes, and
  the per-batch bounds are not proved minimal (the set-level bounds are proved attained).
- **U1.** The default GitHub URL of `scripts/regen-model.sh` and its `BUILD_ACL2=1` path were not
  exercised. ACL2 was built with SBCL 2.6.11, not `/usr/bin/sbcl`.
- **Docstrings.** Several Lean module docstrings of round-1 to round-3 batches still say that
  "the ymm stores stay out (I-7)" or that narrow rotates keep a count side condition "(I-6)", for
  example `Sim/Forms/AddrAny/VexMove.lean`, `Sim/Forms/RmwAny.lean` and
  `Ext/AddrAny32XWitness.lean`. They stay true of their own batch, but no longer of the sets.
  They were left unchanged (no `.lean` edit in the reconciliation).
