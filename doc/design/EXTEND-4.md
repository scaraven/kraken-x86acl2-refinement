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
