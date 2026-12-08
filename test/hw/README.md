# Model vs CPU (doc/evidence/hw-model.md)

Runs the x86isa model, Kraken and this machine's CPU on the same one-instruction inputs. The
inputs are the states lockstep3 visits plus a shift/rotate sweep. Each vector is classified as
agree, MODEL WRONG, KRAKEN WRONG, COMMON-MODE (the model and Kraken agree, the CPU differs) or
other.

| file | what |
|---|---|
| `HwVec/Emit.lean` | lockstep3's `Opts.onStep` hook. It writes one JSON vector per step: the pre-state, the `Enc.enc` bytes, the model under four choice sources, the model's undefined bits, and Kraken's `step1` leaves (library `HwVec`, not a default target) |
| `RunHw.lean` | vectors from lockstep3's random (`forms`) and directed (`directed`) programs, and the `sweep` (shift/rotate counts; the zero-count immediate-shift cells) |
| `../lockstep3/RunXmss.lean` | leanXMSS vectors with `HW_VEC_OUT` (and `HW_STRIDE`) |
| `RunCases.lean` | vectors for listed one-instruction cases (`repro/cases.tsv`, `movmi32/cases.tsv`, `extmisc/cases.tsv`); an optional fifth column writes memory bytes (`Needs.memVals`) |
| `RunXmss3a20.lean` | leanVM 3a2085219b's programs on `verifyHost`: lockstep3's three-way check, or hardware vectors with `HW_VEC_OUT` (see its header) |
| `e1/` | stage E1 (EXTEND-ABC §6): `adc`/`sbb` and the `Reg32` forms, each at CF = 0 and 1, and `cmov` r32 taken and skipped for nine condition codes; `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (151 vectors, all agree) |
| `movmi32/` | the `MovMI32` cases (`movl $imm32, disp(%reg)`, the 3a2085219b form outside `S_xmss`), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (`run.sh` writes it as `WORKDIR/cmp.jsonl.gz`; the stored one was gzipped by hand from `WORKDIR/movmi32-cmp.jsonl` before that line existed, same content) |
| `unary2/` | stage E2's cases (`neg`, `dec`, `mul`, one-operand `imul` on r64/r32; EXTEND-ABC "Stage E2 as landed"), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 29 vectors, all agree, PF AF ZF SF masked for `mul`/`imul` as model-undefined |
| `extmisc/` | stage E4's cases (`movsx`/`movsxd` from registers and from memory holding the sign-boundary values, `cld`/`std`, `nop N` for N = 1, 2, 3, 9, 12, 15, `jmp`/`call` indirect, `bswap`, `bt`/`bts`; EXTEND-ABC "Stage E4 as landed"), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 54 vectors: 47 agree (including `jmp`/`call [m]` with a canonical target written into the slot), 4 KRAKEN WRONG (`jmp`/`call [m]` to a non-canonical target read from random memory, the I-1 class), 3 MODEL WRONG (`bts`, I-8); PF AF SF OF masked for `bt`/`bts` |
| `results3a20/` | the 3a2085219b runs: `jobs.sh WORKDIR` writes `jobs.out`, `done.txt` (the six lean jobs' exit codes), `lockstep-xmss_verify.jsonl` (the three `ls-xv-*.jsonl` rows), `hw-rows.jsonl` (the three `hw-*.rows.jsonl` rows), `cmp.jsonl.gz` and `summary.txt` (`summarize.py WORKDIR > summary.txt`). In the stored run `jobs.sh` did not yet have its last five lines or the `exec` redirect: `jobs.out` was its captured output followed by `finished` (so it does not list `done.txt`), the two `.jsonl` files were concatenated by hand in the order the script now uses (checked byte-identical against the work directory), `summary.txt` is `summarize.py`'s output on that directory (byte-identical), and `done.txt` was copied from it (six `exit 0`) |
| `shift2/` | stage E3's cases (`sar`, `ror`, `rol`, `shl`, `shr`, `rcl`, `rcr`, `shld`, `shrd` on r64/r32; EXTEND-ABC "Stage E3 as landed"), `gen.py` (writes `cases.tsv`), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 1110 vectors, all agree |
| `rot816/` | stage E7's cases (`rol`, `ror`, `rcl`, `rcr` on r8/r16 with literal counts on both sides of the bound; EXTEND-ABC "Stage E7 as landed"), `gen.py` (writes `cases.tsv`; case names end `-in` or `-out` for admitted or excluded counts), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 728 vectors: the 448 `-in` all agree, the 280 `-out` are 247 MODEL WRONG (I-6) and 33 agree by coincidence |
| `narrow/` | stage E8's cases (`add or and sub xor cmp test` r,r and `inc dec not neg` r at W8/W16, incl. `ah ch dh bh`; EXTEND-ABC "Stage E8 as landed"), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 44 vectors, all agree, AF masked for the logic operations as model-undefined |
| `addr32/` | stage E5's cases (`S_addr32`: `lea`, loads, stores, immediate stores, `movzx`, and `xor`/`cmp` with a memory operand at address size 32, the 67 prefix; EXTEND-ABC "Stage E5 as landed"), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 37 vectors, all agree, AF masked for `xor` as model-undefined. The memory cases use lockstep3's GOT slot (0x600000, the one mapped data region below 2^32; `RunCases.lean`'s fifth field `got`), reached directly, through an index and through a 32-bit wrap |
| `sse/` | stage E10's cases (`movups`, `movaps`, `movdqu`, `movdqa` between xmm registers, load and store opcodes, six register pairs; EXTEND-ABC "Stage E10 as landed"), `Emit.lean` (the `Enc.encodeAtX` bytes, and Kraken's `Instr.interp` executed on the same start registers), `sse_hw.c` (its own runner: seeds zmm0-15 on AVX-512F hardware, else ymm0-15, runs the bytes, reads them back), `check.py` (CPU against Kraken's executed result, and Kraken's result against the restated effect; `--mutate` self-test), `run.sh WORKDIR > run.out`; 48 vectors, all agree on bits 0-511; the model is not executed; address size 64 only |
| `narrowri/` | stage E11's cases (`add or and sub xor cmp test` r,imm at W8/W16: accumulator forms `04 0C 24 2C 34 3C A8` and `66 05 .. A9`, `80 /d`, `66 81 /d`, `66 83 /d` (byte values -128, -1, 1, 127, and 0xFF80, 0xFFF0 from the positive range), `F6`/`F7 /0`, incl. `ah ch dh bh` and REX registers; EXTEND-ABC "Stage E11 as landed"), `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 43 vectors, all agree, AF masked for the logic operations as model-undefined |
| `bt/` | stage E11's `bt` cases (`bt r64/r32, r` and `bt r64/r32, imm8`, offsets below, at and above the width, REX.B/REX.R registers), run on the CPU before the proof; `run.sh WORKDIR > run.out`, `cmp.jsonl.gz` (written by `run.sh`); 19 vectors, all agree, PF AF SF OF masked as model-undefined; the forms are proved as `S_bt` (EXTEND-ABC "Stage E11 as landed") |
| `runner.c` | runs vectors on the CPU: fork, `MAP_FIXED_NOREPLACE` pages, ptrace single-step, read back |
| `hw.py` | `mkinput` (runner input), `compare` (classes; `--mutate flag\|store\|rip` for the self-test), `undef` (the CPU's values of model-undefined flags) |
| `summarize.py` | the tables in `results/summary.md` |
| `run.sh` | the whole run: `test/hw/run.sh W llvm.json 44` |
| `repro/` | the I-6 reproducers (`cases.tsv`, `native.c` without ptrace), the COMMON-MODE reproducer and fault-path vectors (`faults.tsv`), `repro.sh`, `repro.out`; `singlestep-probe.in`/`.out` (runner input showing what single-stepping does to `pushfq` and `rep stosb`) |
| `results/` | `cmp.jsonl.gz` (one row per vector), `hw-results.txt.gz` (raw runner output), `summary.md`, `undef.md`, `mut-*.json`, `classes.json`, `times.txt`, `jobs.txt`, `runner-maps.txt` |

Everything above except `movmi32/`, `RunXmss3a20.lean` and `results3a20/` is about the ae850bda
programs (`vendor/leanxmss`, the stand-in ELF layout); those three are about 3a2085219b
(`doc/evidence/hw-model.md`, "The 3a2085219b generation").

The vectors themselves (513 MB) are not stored. They are deterministic: rerunning the seeds and
jobs of `results/jobs.txt` reproduces them. The leanXMSS jobs run at the repository root, because
`RunXmss.lean` now imports the vendored programs (`vendor/leanxmss`). `test/lockstep3/setup.sh`'s
separate project no longer builds next to that library: both provide the same module names.
