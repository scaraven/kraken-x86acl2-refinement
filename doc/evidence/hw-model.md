# The x86isa model against this machine's CPU, with Kraken as a third witness

Bug class closed here: **common-mode errors**, where Kraken and the model agree and the hardware
differs. The refinement proof compares only Kraken with the model, so it cannot see this class.
This stage runs the model, Kraken and the CPU on the same one-instruction inputs. It is testing
evidence only: no file under `KrakenRefinement/` changed, and nothing the headline depends on.

CPU: AMD EPYC 9254 24-Core Processor (Zen 4), microcode 0xa101148, Linux 7.0.0-42-generic. Run
of 2026-12-08. Code: `test/hw/`. Stored results: `test/hw/results/`.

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
  `S_xmss`, so I-6 does not reach the headline.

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

A run walks under the trivial choice source only. Lockstep3's own checks still run at every step.

## The hardware runner (`test/hw/runner.c`)

Build: `gcc -O2 -Wall -Wextra -o runner test/hw/runner.c` (gcc 13.3.0, PIE). For each vector:

1. **Fork.** The child calls `PTRACE_TRACEME` and maps every page that holds a byte of the
   vector at its exact address (`MAP_FIXED_NOREPLACE`). The page images hold the vector's bytes
   and 0xCC everywhere else. The child sets the protections (code pages R-X, data pages RW, a
   page with both RWX) and stops itself with `raise(SIGSTOP)`.
2. **Set the state.** The parent sets the 16 GPRs, rip and rflags with `PTRACE_SETREGS`, with
   `orig_rax = -1`. Without that, the kernel treats the stop as an interrupted system call, and a
   GPR value that looks like `-ERESTART*` would rewind rip. The parent reads the registers back.
   In all 42,525 vectors the rflags the kernel accepted equal the requested ones.
3. **Step.** The parent issues `PTRACE_SINGLESTEP` `n` times. A stop with `SIGTRAP` and
   `si_code == TRAP_TRACE` is a completed step. Any other signal is recorded as a fault (signal
   number, `si_code`, `si_addr`), together with the registers at the fault.
4. **Read back.** The parent reads the GPRs, rip and rflags, and every mapped page with
   `process_vm_readv`. It reports each changed byte, then kills the child.

**Addresses.** The vectors use code at 0x401000 (generated programs) or 0x2015e0–0x205xxx
(leanXMSS ELF layout), data at 0x2001c8 (round constants) and 0x600000 (GOT), the heap at
0x7ffe00001000 and the stack at 0x7ffecafed9f8–0x7ffecafee2f8. No address is relocated. Instead,
the runner re-executes itself once with `personality(ADDR_NO_RANDOMIZE)`, which needs no
privilege. Its own mappings then sit at the kernel's fixed non-randomised places
(`test/hw/results/runner-maps.txt`, from `runner -m`): the PIE image at 0x555555554000, libc, ld.so
and the vDSO at 0x7ffff7c00000–0x7ffff7fff000, the stack at 0x7ffffffde000–0x7ffffffff000, and
vsyscall. The nearest of these to a vector page is libc, about 4.7 GiB above the stack pages.
`MAP_FIXED_NOREPLACE` fails with EEXIST instead of replacing a mapping, and the runner reports
such a vector as a setup failure. There were 0 setup failures.

**What single-stepping perturbs, and the mask.** During the step the kernel sets TF (rflags bit
8) and clears it again afterwards. A fault frame carries RF (bit 16): for example, a hand-written
faulting load read back rflags 0x10202 during development. The comparison therefore never looks at TF or RF. It
compares only the seven bits R relates: CF, PF, AF, ZF, SF, DF and OF. Separately, it checks
that no other rflags bit changed: `rflags_other_changed` never occurred. The child executes
nothing but the vector's instructions between the stop and the kill.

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

`hw.py compare --mutate` perturbs every model result before comparing:

| mutation | vectors it applies to | caught |
|---|---|---|
| flip the lowest defined flag among CF PF AF ZF SF DF OF | 42,524 | 42,524 |
| flip bit 0 of the first byte the model stores (vectors with a store) | 5,722 | 5,722 |
| rip + 1 | 42,524 | 42,524 |

The mutations do not apply to the one vector where every source faults, and the store mutation
does not apply to the 36,803 vectors without a store. Results: `test/hw/results/mut-*.json`.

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

### MODEL WRONG: issue I-6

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

**Minimal reproducers** (`test/hw/repro/cases.tsv`; every other GPR is 0; start flags clear):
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

- `nopalign` is run as the NOP sequence the encoder emits: `n` single steps.
- The leanXMSS sample skips 41,128 steps by stride.
- xmss_verify still runs on random inputs, not a KAT signature, as in lockstep3.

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

- every census form;
- the shift/rotate count space above;
- 14,803 states of the leanXMSS functions.

On all of them, the model's defined results equal the CPU's (GPRs, rip, seven flags, the bytes R
names), apart from I-6. The model faults exactly where the CPU faults, apart from the one
page-granularity vector. Kraken agrees with the CPU on every vector. So no common-mode error
exists on these inputs, and none of the model's undefined bits is wrong (they are free).

What this does not give:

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
`test/hw/README.md`).
