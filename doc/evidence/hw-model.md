# The x86isa model against this machine's CPU, with Kraken as a third witness

Bug class closed here: **common-mode errors**, where Kraken and the model agree and the hardware
differs. The refinement proof compares only Kraken with the model, so it cannot see this class.
This stage runs the model, Kraken and the CPU on the same one-instruction inputs. It is testing
evidence only: no file under `KrakenRefinement/` changed, and nothing the headline depends on.

CPU: AMD EPYC 9254 24-Core Processor (Zen 4), microcode 0xa101148, Linux 7.0.0-42-generic. Run
of 2026-12-08. Code: `test/hw/`. Stored results: `test/hw/results/`.

**Round 4 update (2026-12-11).** The results below are those of the model of 2026-12-08. Round 4
regenerated the model twice:
- Stage U1 regenerated it at ACL2 `7b6e9d0703`. The main run below was repeated on that model with
  the same classes, row by row (doc/design/EXTEND-4.md, "Stage U1 as landed").
- Stage P4 then fixed I-6 (and I-7) in the pinned translator (issues I-200, I-201). The main run
  of this file was **not** repeated on the fixed model. Its 436 MODEL WRONG vectors are therefore
  the record of the defect, not the current model's behaviour.
- The suites P4 did rerun now agree:
  - `test/hw/repro/repro.out`: the 6 reproducers;
  - `test/hw/rot816/`: 728 of 728, previously 247 MODEL WRONG;
  - `test/hw/s4/`: 1,532 of 1,532, previously 90 MODEL WRONG;
  - `test/hw/r4-P4/rot/` and `rotmodes/`: 2,624 and 2,640 vectors, all agree.
- I-6 is no longer a live mismatch of the vendored model.

**Generation.** Everything in this file up to "The 3a2085219b generation" is about leanVM PR #990
at ae850bda: its census forms and its eight functions at the stand-in ELF layout. The composed
theorems (`doc/evidence/compose.md`) are about the PR's head 3a2085219b. The evidence for that
generation is the later, smaller run described in "The 3a2085219b generation".

## Result

| suite | vectors | agree | MODEL WRONG | KRAKEN WRONG | COMMON-MODE | other | setup failure |
|---|---|---|---|---|---|---|---|
| forms (lockstep3's random programs, 90 census forms) | 11,809 | 11,808 | 0 | 0 | 1 | 0 | 0 |
| directed (lockstep3's flag-class programs, 44 forms) | 6,385 | 6,385 | 0 | 0 | 0 | 0 | 0 |
| sweep (shift and rotate counts, zero-count cells) | 9,528 | 9,092 | 436 | 0 | 0 | 0 | 0 |
| xmss (lockstep3's leanXMSS states, sampled) | 14,803 | 14,803 | 0 | 0 | 0 | 0 | 0 |
| **all** | **42,525** | **42,088** | **436** | **0** | **1** | **0** | **0** |

- **No common-mode error was found.** The one COMMON-MODE vector is an artefact of page
  granularity, not a semantic disagreement (see below).
- **All 436 MODEL WRONG vectors are issue I-6.** Each is an 8- or 16-bit `rol`/`ror` whose
  masked count (`count & 31`) is larger than the operand width. In every one of them Kraken
  equals the hardware. I-6 was known from Lean (DESIGN §7). It is now confirmed on hardware and
  extends to `ror`, to 16-bit operands and to `%cl` counts. Write-up:
  `issues/6-model-narrow-rotate/`.
- No KRAKEN WRONG vector and no "other" vector. No 8/16-bit rotate is in the census or in
  `S_xmss`, so I-6 does not reach the headline. Nor is one in `S_xmss3a20 = S_xmss ∨ MovMI32`
  (`MovMI32` is a 32-bit store of an immediate), so I-6 does not reach `headline_990` or the
  composed theorems either.
- The CPU faulted on no vector of the run, so fault behaviour is not checked by it. Five
  separate fault-path vectors (`test/hw/repro/faults.tsv`, which also holds the COMMON-MODE
  reproducer) show that loads from an unmapped page fail in all three, and that stores to an
  unmapped page succeed in the model while the CPU faults (see "Consequence for the trusted
  base"). They are 64- and 32-bit `mov` only (#PF): no push/pop/call/ret, no #GP, no code fetch.

## What one vector is

`HwVec.hook` (`test/hw/HwVec/Emit.lean`) is installed as lockstep3's new per-step hook
`Opts.onStep`. It writes one JSON line for every step lockstep3 executes. A line holds:

- the pre-state: Kraken's state `s` at that step. That is the 16 GPRs, rip, rflags (`rflagsOf`:
  0x202 plus CF PF AF ZF SF OF DF) and every byte of `L`, the dmem addresses R names, as
  contiguous regions;
- the instruction bytes at rip, taken from `codeList Enc.enc hints` (the verified encoder's bytes);
- the model's result of `runN n (buildσ cl L s c)` under four choice sources: trivial, all-ones
  and two seeded random. Here `n` is 1, or the number of NOPs of a padding directive. Results are
  written as changes from `s`, together with lockstep3's `frameB`;
- `model_undef`: the rflags bits, GPRs, rip and bytes on which the four results differ. These are
  the model's undefined bits on this input;
- Kraken's `step1` outcome set: `leafList` over lockstep3's word candidates (0, all-ones and the
  trivial-source model GPR values), `anyFail`, and `word_undef`. `word_undef` says whether the
  tree has a word-valued `undefined`, in which case the leaves are only a sample. No vector had
  one.

A run walks under the trivial choice source only. Lockstep3's own checks run at every step,
but `RunHw.lean` discards their per-run verdicts. The only lockstep3 verdict this stage uses is
`frameB` of each model result: `hw.py` marks a vector `model_frame_false` when it is false (the
model wrote a byte outside `L`). In the full run it is true in every vector.

## The hardware runner (`test/hw/runner.c`)

Build: `gcc -O2 -Wall -Wextra -o runner test/hw/runner.c` (gcc 13.3.0, PIE). For each vector:

1. **Fork.** The child calls `PTRACE_TRACEME` and maps every page that holds a byte of the
   vector at its exact address (`MAP_FIXED_NOREPLACE`). The page images hold the vector's bytes
   and 0xCC everywhere else. The child sets the protections (code pages R-X, data pages RW, a
   page with both RWX) and stops itself with `raise(SIGSTOP)`.
2. **Set the state.** The parent sets the 16 GPRs, rip and rflags with `PTRACE_SETREGS`, with
   `orig_rax = -1`. Without that, the kernel treats the stop as an interrupted system call, and a
   GPR value that looks like `-ERESTART*` would rewind rip. The parent reads the registers back:
   a GPR or rip that differs from the request, or any failed ptrace request, makes the vector a
   setup failure. In all 42,525 vectors the rflags the kernel accepted equal the requested ones.
3. **Step.** The parent issues `PTRACE_SINGLESTEP` `n` times. A stop with `SIGTRAP` and
   `si_code == TRAP_TRACE` is a completed step. Any other signal is recorded as a fault (signal
   number, `si_code`, `si_addr`), together with the registers at the fault.
4. **Read back.** The parent reads the GPRs, rip and rflags, and every mapped page with
   `process_vm_readv`. It reports each changed byte, then kills the child. A page it cannot
   read is reported (`X`), and `hw.py` makes such a vector a setup failure.

**Addresses.** The vectors use code at 0x401000 (generated programs) or 0x2015e0–0x205xxx
(the ae850bda stand-in ELF layout), data at 0x2001c8 (round constants) and 0x600000 (GOT), the
heap at 0x7ffe00001000 and the stack at 0x7ffecafed9f8–0x7ffecafee2f8. The 3a2085219b runs on
`verifyHost` use code at 0x2014b0–0x206803, `.rodata` at 0x200190, the GOT slots at 0x207808, an
argument buffer at 0x10000000 and the stack at 0x7fff00005800–0x7fff00007008. No address is relocated. Instead,
the runner re-executes itself once with `personality(ADDR_NO_RANDOMIZE)`, which needs no
privilege. Its own mappings then sit at the kernel's fixed non-randomised places
(`test/hw/results/runner-maps.txt`, from `runner -m`): the PIE image at 0x555555554000, libc, ld.so
and the vDSO at 0x7ffff7c00000–0x7ffff7fff000, the stack at 0x7ffffffde000–0x7ffffffff000, and
vsyscall. The nearest of these to a vector page is libc, about 4.7 GiB above the stack pages.
`MAP_FIXED_NOREPLACE` fails with EEXIST instead of replacing a mapping, and the runner reports
such a vector as a setup failure. There were 0 setup failures.
No real vector reaches the setup-failure paths (a non-canonical rip, for example, is accepted by
`PTRACE_SETREGS` and faults on the step). `hw.py`'s handling of them is shown on synthetic input
at the end of `repro.out`: an `X` line and a runner `setup` line each give class setup-failure,
and a model result without lockstep3's `frame` field is rejected. The runner's own detection
(a failed ptrace request, a register that does not read back) is not shown to fire.

**What single-stepping perturbs, and the mask.** During the step the kernel sets TF (rflags bit
8) and clears it again afterwards. A fault frame carries RF (bit 16): for example, a hand-written
faulting load read back rflags 0x10202 during development. The comparison therefore never looks at TF or RF. It
compares only the seven bits R relates: CF, PF, AF, ZF, SF, DF and OF. Separately, it checks
that no other rflags bit changed: `rflags_other_changed` never occurred. The child executes
nothing but the vector's instructions between the stop and the kill.

Two further effects of single-stepping do not touch any census form, but would matter for
forms outside it:

- `pushfq` stores the rflags image with TF set (`test/hw/repro/singlestep-probe.in`, runner input; output in `.out`: the stored bytes are 0x302 where rflags is 0x202);
- a `rep`-prefixed string instruction traps after each iteration, so one step executes one
  iteration (same probe: `rep stosb` with rcx = 3 stops with rcx = 2 and rip unchanged).

## Comparison (`test/hw/hw.py compare`)

- **model == hw**: both fault, or both step and agree on the 16 GPRs, rip, the seven flags
  except the model-undefined ones, and every byte of `L` that is not model-undefined.
- **Kraken == hw**: some leaf equals the hardware on the 16 GPRs, rip, the seven flags and `L`,
  or a Kraken failure leaf is reachable and the hardware faults.
- **model == Kraken**: some (choice source, leaf) pair is equal on all of the above.
- **Classes**: agree; MODEL WRONG (model ≠ hw, Kraken = hw); KRAKEN WRONG (Kraken ≠ hw,
  model = hw); COMMON-MODE (both ≠ hw, model = Kraken); other.
- **Bytes outside `L`**: a hardware write to a mapped byte outside `L` would be flagged
  (`hw_writes_outside_L`). It never occurred.

### Mutation self-test

`hw.py compare --mutate` perturbs every model result before comparing. The informative count
is over the 42,088 vectors that agree without mutation: a vector that is already MODEL WRONG
(the 436 I-6 vectors) would count as caught whatever the mutation did.

| mutation | baseline-agree vectors it applies to | caught |
|---|---|---|
| flip one defined flag; the flag rotates over the defined ones with the vector's index | 42,088 | 42,088 |
| — of these, CF / PF / AF / ZF / SF / DF / OF flipped | 6,466 / 6,596 / 4,224 / 6,505 / 6,494 / 6,595 / 5,208 | all |
| flip bit 0 of the first byte the model stores (vectors with a store) | 5,722 | 5,722 |
| rip + 1 | 42,088 | 42,088 |

Over all vectors (I-6 included) the mutations apply to 42,524, 5,722 and 42,524 vectors and
every one is non-agree. They do not apply to the one vector where every source faults, and the
store mutation does not apply to the 36,803 vectors without a store. Results:
`test/hw/results/mut-*.json`, table in `summary.md`.

## Non-agree vectors

### The COMMON-MODE vector: page granularity, not a semantic error

`forms-3/300`, `movq (%rsp,%r13,1), %rcx` with rsp = 0x7ffecafee1f8 and r13 = 0xfd. The load
covers 0x7ffecafee2f5–0x7ffecafee2fc, and `L`'s stack region ends at 0x7ffecafee2f8:

- the model fails ("Out of Memory Range"), because the byte is not in its app-view memory;
- Kraken reaches a failure leaf, because the byte is not in dmem;
- the CPU has the whole page mapped, and reads the filler.

This is lockstep3's known generator limitation: lockstep3 records the same form stopping at
step 0 for this reason, as "kraken step1 false" (`doc/evidence/lockstep3.md` (iii)). The model and Kraken agree that the
access is outside the memory the state owns. The hardware differs only because a process owns
memory in pages. No defect.

Reproducer: case `cm-load` of `test/hw/repro/faults.tsv` (the same instruction, r13 = 0xfd, the
same rsp and stack region), run by `repro.sh` through `RunCases.lean`, the runner and `hw.py`:
COMMON-MODE (`repro.out`). There is no standalone assembly test for it: what the CPU does here,
a load from a mapped page, is not in question. The disagreement is with the state's memory, which
only the vector pipeline builds.

### MODEL WRONG: issue I-6

(Model of 2026-12-08; fixed by round 4 stage P4, see the update at the top.)

| form | vectors | of these, CF also differs |
|---|---|---|
| `rol a64 w8 r8,cl` / `imm8:int` | 56 / 66 | 22 / 24 |
| `rol a64 w16 r16,cl` / `imm8:int` | 46 / 46 | 20 / 16 |
| `ror a64 w8 r8,cl` / `imm8:int` | 58 / 68 | 34 / 40 |
| `ror a64 w16 r16,cl` / `imm8:int` | 48 / 48 | 24 / 30 |

Among the 1,904 sweep vectors of 8/16-bit rotates:

- every one with masked count ≤ width agrees (1,316);
- of those with masked count > width, 436 are MODEL WRONG and 152 agree. In the 152, the
  operand value happens to give the same result: for example 0, or a count that is a multiple of
  the width.

**Minimal reproducers** (`test/hw/repro/cases.tsv`; every other GPR is 0; start CF, ZF, SF and
OF clear, PF and AF drawn by lockstep3's start-state generator):
`rolb $9,%al` (al=0x80), `rorb $9,%al` (al=1), `rolw $17,%ax` (ax=0x8000), `rorw $255,%ax`
(ax=1), `rolb %cl,%al` (al=0x80, cl=9), `rorw %cl,%ax` (ax=1, cl=31).

They are checked twice:

1. through `RunCases.lean`, the runner and `hw.py`: all 6 are MODEL WRONG;
2. natively by `test/hw/repro/native.c`, which runs each instruction directly with
   `popfq`/`pushfq` and no ptrace: exit status 0, so the CPU gives the expected value in all 6.

Output: `test/hw/repro/repro.out`, from `test/hw/repro/repro.sh`. On every reproducer the model
gives 0 and Kraken gives the rotation. For example, for `rolb $9,%al` with al=0x80 the model
gives al=0, CF=0, and the CPU and Kraken give al=1, CF=1.

## Coverage

**Census forms.** All 90 form keys of `test/census/results/forms-llvm.tsv` have vectors (the
census's 73 (mnemonic, shape) forms, split by operand size). None is missing. The per-form counts
are in `test/hw/results/summary.md`. 51 forms outside the census also have vectors: the sweep's
other widths and mnemonics, and `nop`.

**Operand sizes.** w8: 5,858, w16: 2,624, w32: 6,265, w64: 27,778 vectors.

**Flag input classes.** Sources of operand variety:

- the forms suite uses edge-biased values: 0, 1, the sign boundaries 0x7f/0x80, 0x7fff/0x8000,
  0x7fffffff/0x80000000 and 2^63−1/2^63, all-ones, and 2^64−2;
- the directed suite aims each program at a CF/ZF/SF/OF class (lockstep3 pass 2), with 2 start
  states per reachable class.

**Shift and rotate counts.** Covered for `shl shr sar rol ror` at 8/16/32/64 bits, and for
`shrd` at 64:

- by `%cl`: 0, 1, 2, w−1, w, w+1, 31, 32, 33, 63, 64, 65, 127, 128, 255, and 0x101 and 0x140,
  where rcx is above 255 but cl is 1 and 0x40;
- by immediate: 0, 1 (the D1 encoding), 2, w−1, w, w+1, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128,
  192, 255;
- each count on 7 values (0, 1, sign bit, all-ones, alternating bits, sign bit + 1, random)
  with all-clear and all-set start flags.

Table: `summary.md`.

**The 28 zero-count immediate-shift cells** that lockstep3 skipped. For the five census
`imm8:int` shift forms, with immediates that are 0 modulo the count mask (64, 128, 192 and 0 at
64 bits; multiples of 32 at 32 and 8 bits), under each of the 16 start classes: 512 vectors, all
agree. The CPU kept the start class in all 512, and all 16 classes occur for every form. The
model and Kraken agree.

**leanXMSS.** These are the states lockstep3 visits: 9 specs × 4 start states, at the same seeds,
layouts and step bounds as lockstep3 (3,000 Kraken steps for elf6, 1,000 for shift8). The sample:

- every step of memcpy, memset and update (2,423 vectors);
- every 4th step of layer_read (2,380);
- every 6th step of keccak_f, finalize and update_absorb (6,000);
- every 2nd step of xmss_verify and wots_leaf (4,000).

That is 14,803 of the 55,931 steps of these runs. All agree.

**Not exercised.** No census form is missing.

- `nopalign` is run as the NOP sequence the encoder emits: `n` single steps. Only paddings of one
  or two NOPs occur (n = 1 in 82 vectors, n = 2 in 34). 4 of the forms suite's 12 nopalign
  start-state runs produced no vectors: the generator stopped with "directive N is an instruction
  of size 0 (issue I-2)", a zero-size padding (`run1/log/forms-12.log`: "errors: 4"). That is
  why nopalign has 80 forms vectors where other forms have about 120. No other job reported an
  error.
- The leanXMSS sample skips 41,128 steps by stride.
- xmss_verify still runs on random inputs, not a KAT signature, as in lockstep3.

## The 3a2085219b generation (added 2026-12-08)

The run above is about the ae850bda programs. The composed theorems are about leanVM PR #990's head
3a2085219b, whose xmss_verify differs (wots_leaf and LayerSignature::read inlined, 771
instructions) and contains the one form added for it, `MovMI32` (`movl $imm32, disp(%rsp)`, twice;
the five callees are the same Kraken programs as at ae850bda). This later, smaller run covers part
of that gap, on the same CPU, with the same runner and comparison.

**`MovMI32` vectors** (`test/hw/movmi32/`: `cases.tsv`, `run.sh`, `run.out`, `cmp.jsonl.gz`;
through `RunCases.lean`). 13 one-instruction cases: the two xmss_verify instructions' displacement
and immediate (`$33554432, 1780(...)`, `$201326592, 1340(...)`) with `%r12` as base (the same SIB
encoding as `%rsp` plus REX.B; RunCases' tracked stack region does not reach `rsp + 1340`), `%rsp`
with displacement 0, 8, -16 and -2040 (disp32), bases rbx, rbp, r13 (mod 0 needs a disp8), r15 and
rax, immediates 0, -1 and 0x80000000, and two stores into an unmapped page (one crossing from the
heap page). Result: the 11 non-fault cases agree; the two fault cases are MODEL WRONG with
`model_frame_false` under all four sources, the same class and cause as `faults.tsv`'s
`f-store`/`f-xstore` below (the CPU faults, Kraken reaches a failure leaf, the model writes the
bytes outside `L`, so `Frame` fails).

**xmss_verify, memcpy and memset on `verifyHost`** (`test/hw/RunXmss3a20.lean`,
`test/hw/results3a20/`). The host is the composed theorems' `verifyHost` (the leanVM-recipe ELF
layout, default hints). The start state is `small`: the registers, GOT slots, `.rodata` and return
address of the composed witnesses' start states (`Programs3a20/Start.lean`), but 0x1808 stack
bytes instead of 32 KiB and a 0x700-byte zero argument buffer with pk, msg and sig back to back
(for memcpy, `buf2` moved to `buf + 0x400`). lockstep3's cost per step grows with the tracked
memory; with the witnesses' 41,192 bytes it was about 1.2 s a step. So these are not the states
`verify_reached` is about, only states of the same shape with zero inputs.

`test/hw/results3a20/jobs.sh` (stored output: `summary.txt`, `lockstep-xmss_verify.jsonl`,
`hw-rows.jsonl`, `cmp.jsonl.gz`, `jobs.out`, `done.txt`; how each was made: test/hw/README.md):

- **lockstep3, xmss_verify, first 9,000 Kraken steps**, under the trivial, all-ones and random
  choice sources: `R` at the start, 9,000 model steps, 0 failures, every step's checks (a) and (b)
  pass, 0 mirror and 0 block-eval differences (1,698 blocks), no `CanonSucc` failure. 43 forms
  occur, `MovMI32` once (the instruction at 0x204e71, `movl $201326592, 1340(%rsp)`, at step
  8,209). About 0.26 s per step per source.
- **hardware vectors at every step** of the same prefix (9,000) and of memcpy (52) and memset (45)
  to their return: all 9,097 agree, among them the `MovMI32` step at its ELF address with its ELF
  bytes.
- What the prefix executes: 533 steps in xmss_verify itself, 8,102 in memcpy (mostly two byte-wise
  copies of 1 KiB and 512 bytes), 185 in memset and 180 in Hasher::update. It does not reach
  keccak_f, Hasher::finalize or the second `MovMI32` instruction (0x20594c).

**What remains untested for 3a2085219b.** keccak_f and Hasher::finalize at their `verifyHost`
addresses, and Hasher::update beyond the prefix's 180 steps (their Kraken programs are the ae850bda
ones, tested above at the stand-in layout); xmss_verify beyond its first 9,000 steps, in particular
the second `MovMI32` instruction (0x20594c) in the real program (its form is covered by the vectors
above); a valid or KAT signature; the composed witnesses' exact start states over a long run.

## Values of the flags the model leaves undefined (AMD Zen 4)

In 15,504 vectors the model leaves at least one flag undefined. In every one of them, each
undefined bit's CPU value is produced by some choice source. In 11,901 of them, one single source
produces all the undefined bits together. The others need a combination that none of the four
sampled sources happened to produce, for example AF=1 with OF=0 after a shift. These are not bugs,
because the model leaves the bits free.

`hw.py undef` lists, for each (mnemonic, width, masked-count class, flag), the rules that hold in
every case (`test/hw/results/undef.md`; register destinations only). On this CPU:

- **AF**: always 1 after `shl`/`shr`/`sar`/`shrd` with a nonzero count. Always 0 after
  `and`/`or`/`xor`/`test`.
- **OF**, count > 1:
  - `shl`/`rol`: OF = msb(result) XOR CF, the count-1 formula;
  - `ror`/`shrd`: OF = msb(result) XOR msb−1(result);
  - `shr`/`sar`: OF = 0.
- **`imul r64, r64`**: SF, ZF, AF and PF are left unchanged (284 cases each).
- **CF** after 8/16-bit `shl`/`shr` by count ≥ width: the listed rule involves CF itself, so it
  is not informative.

These describe one CPU. Other x86 implementations may differ, which is why the architecture
leaves the bits undefined.

## Run time

On the 48-core host, idle at the start:

| stage | time |
|---|---|
| vectors (Lean, interpreted, 128 jobs on 44 processes) | 889 s wall |
| runner, 42,525 vectors | 20 s |
| comparison plus three mutation passes (Python, single-threaded) | 734 s |
| whole `run.sh` | 27 min 23 s wall, 441 CPU-min user |

**Determinism.**

- A rerun of sweep shard 5 wrote byte-identical vectors.
- A rerun of the runner on all 128 vector files gave byte-identical results (128 files, 0 differ).

## Consequence for the trusted base

The model (Claim G's reference, DESIGN §4.1) is now hardware-checked on this CPU, for these
inputs:

- every census form of the ae850bda programs;
- the shift/rotate count space above;
- 14,803 states of the ae850bda leanXMSS functions at the stand-in layout;
- for 3a2085219b, the 13 `MovMI32` vectors and the `verifyHost` vectors of "The 3a2085219b
  generation".

On all of them where the CPU steps, the model's defined results equal the CPU's (GPRs, rip,
seven flags, the bytes R names), apart from I-6 and the page-granularity vector (forms-3/300,
where the CPU steps and the model has no result). Kraken agrees with the CPU on every vector
except the page-granularity one. So no common-mode error exists on these inputs, and none of the
model's undefined bits is wrong (they are free).

**Fault behaviour is not hardware-checked by the run.** The CPU faulted on none of the 42,525
vectors. The model failed on one (and Kraken reached a failure leaf on the same one), the
page-granularity vector, where the CPU did not fault. Five vectors of
`test/hw/repro/faults.tsv` (`repro.out`; its sixth line, `cm-load`, is the COMMON-MODE
reproducer) exercise the fault path directly, with accesses to an unmapped page and accesses
that cross from the last heap page into an unmapped one. All five are 64- or 32-bit `mov` (#PF,
SEGV_MAPERR); push/pop/call/ret, #GP and code fetch are not exercised:

- loads (3 vectors): the CPU raises SIGSEGV at the first unmapped byte, the model fails with
  "Out of Memory Range", Kraken reaches a failure leaf: agree;
- stores (2 vectors): the CPU raises SIGSEGV and Kraken reaches a failure leaf, but the model
  **succeeds** and writes the bytes (`hw.py` class MODEL WRONG; lockstep3's `frameB` is false
  under every source, so the vector is marked `model_frame_false`).

The store result is a property of the model's memory as the harness builds it, not a new
instruction-semantics bug. The model's memory is the lean-sail `ExtHashMap Nat (BitVec 8)`:
`readByte` of a missing key throws `OutOfMemoryRange` (DESIGN, "Errors are exceptions"), while
a write inserts the key. The model has no notion of mapped pages, so neither its load failures
nor its store successes are x86 faults. A model step that writes outside `L` fails `Frame`,
which `StepSimFor` requires, so the store behaviour cannot make a step pass the proof's checks;
and on these vectors Kraken itself reaches a failure leaf. Nothing about the model's #PF/#GP
behaviour is checked here.

What this does not give:

- fault behaviour (above);

- other CPUs (one AMD Zen 4 only);
- inputs not run;
- memory-ordering, segment or privileged behaviour (user mode, single instruction);
- anything about the model's *undefined* choices beyond the fact that they include the CPU's
  values.

The proof's TCB is unchanged, because this is testing evidence.

## Reproducing

```
cd <repo>
test/hw/run.sh W llvm.json 44        # vectors, runner, compare, mutations (W/times.txt)
python3 test/hw/summarize.py W/cmp.jsonl.gz test/census/results/forms-llvm.tsv \
  W/mut-flag.json W/mut-store.json W/mut-rip.json > test/hw/results/summary.md
python3 test/hw/hw.py undef $(for v in W/vec/*.jsonl; do t=$(basename $v .jsonl); echo $t $v W/res/$t.txt; done)
test/hw/repro/repro.sh W/repro > test/hw/repro/repro.out
```

`llvm.json` is the output of `test/encoder-vs-elf/run.sh`. The run used the copy with sha256
94b017bd902ee4c25e026736371657274c48dde194c9f310f587a5e74e5cf8ea. The leanXMSS jobs now run at the
repository root (`test/lockstep3/RunXmss.lean` imports the vendored programs; see
`test/hw/README.md`). On memcpy:0 that reproduced the three rows of
`test/lockstep3/results/xmss.jsonl.gz`, which came from the older `setup.sh` project, exactly
(ignoring `ms`); the other xmss jobs matched lockstep3's step counts and stop reasons.
