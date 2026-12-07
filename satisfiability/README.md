# Satisfiability harness: Kraken and x86isa in lockstep

Concrete evidence that the simulation relation `R` of the refinement project is satisfiable
by real programs, and an executable test of `step_sim`. One program is run in both models from
related start states, and the relation is checked at every Kraken step boundary.

There are two harnesses here:

- **Round 2 (current): `Lockstep.lean` + `run2.py` + `postcheck2.py`.** The target stack: the
  kevaundray Kraken fork 6930e39c and the vendored, choice-generic x86isa model, both inside this
  package (Lean v4.36.0). It checks the round-1 relation of `doc/DESIGN.md` §2–§3 as written.
- **Round 1 (kept, still runnable): `KDriver.lean` + `XDriver.lean` + `run.py` + `postcheck.py`.**
  Upstream Kraken 566929d1 and the v4.29 model, two processes, the round-0 relation sketch
  (per-bit mode clause at CPL 0, no Frame/SameDom). Described in the second half of this file.

## Round 2

### What is checked (decidable, every clause named in the output)

At every Kraken step boundary `(s, σ) → (s', σ')`:

| clause | DESIGN.md | how |
|---|---|---|
| `R.regs`, `R.zmms`, `R.flags`, `R.pc` | §3.1 | 16 GPRs, 32×512-bit zmm, rflags bits 0,2,4,6,7,11 and DF = bit 10, `rip = pc` and `Canonical pc` (`(a.setWidth 48).signExtend 64 = a`) |
| `R.dmem` | §3.1 | every dmem byte: canonical address and `σ.mem[a % 2^48] = v` |
| `R.code`, `R.disj` | §3.1 | every instruction byte at its layout address, and not in dom dmem |
| `UserMode64` | §3.3 | all 40 registers present; every `Pinned` register equal to the literal `userInit`; EFER (`msrs[0]`) = 0xD01; `seg_hidden_bases[0..3] = 0`; rflags bit 1 = 1, TF = AC = 0 |
| `Frame s σ σ'` | §3.1 | every memory key outside `memKey (dom s)` keeps its value or absence (key set tracked by size); every non-`Tracked` register unchanged; rflags outside `flagMask` = 0xCD5 unchanged |
| `SameDom s s'` | §2.1 | Kraken's dmem domain unchanged |
| `CanonSucc s'` | §2.1, D-A | canonical pc and rsp in the Kraken successor |
| `CodeFits` (static, part of `Encodable`) | §3.1 | every `byteAddr k j`, `j ≤ instrSize k` (one past the last byte included), canonical |

`userInit` is built literally (`L2.userInitRegs`): app_view; the eight other Booleans false;
CR0 = 0x8005_0033, CR4 = 0x620, other ctrs 0; EFER = 0xD01, other msrs 0; selectors
`0, 0x33, 0x2B, 0, 0, 0` (CPL 3); CS attributes `L=1 D=0 P=1 DPL=3 code/read` built with the
generated `_update_code_segment_descriptor_attributesbits_*` (= 0x2FA); other segment vectors,
`strs`, `ssr_*`, haltAddrReg 0; rflags 0x202. It does not call `sail_model_init`, so it does not
depend on the choice source. The witness σ₀ is `userInit` + the R-named values (`R_total`'s
construction): GPRs, zmms, flags, rip, instruction bytes, data-directive bytes, dmem bytes.

The Kraken step is `step1` under `Host` (fork `Kraken/X64/WP/Host.lean`): the harness builds
`Host.layout.apply Host.prog` from the assembled sizes and evaluates
`Executable.step exe s .done (Executable.labels exe gotSlot)`; an `example … := rfl` in
`Lockstep.lean` checks that this is what `step1 Host.exe` unfolds to. Labels are total in the
fork (an unknown label is −1; there is no `resolve_label` effect), and GOT slots come from the
`gotSlot` table: slot `i` of the program's GOT list is at `0x600000 + 8 i`, and dmem holds the
callee's label address there (what leanVM's `GotAt` assumes). Rodata (data directives) is in
dmem too, as the witness guard G2 requires.

Kraken's `undefined` is resolved by search (§5.3): Bool and StatusFlags are enumerated, words
are tried at 0, all-ones and every value in σ' (GPRs, zmms). A step is accepted if some
resolution gives an `s'` with R(s', σ'); no resolution is a mismatch. If any resolution makes a
Kraken effect fail (`unimplemented`, `nonmem_*`, `gp_unaligned`), `step1` is `False` there and
the run stops as "kraken error".

The model runs under three `SailChoice` instances: `trivial` (undefined = 0), `ones` (every
undefined bit 1; the model's undefined flags come from `undefined_nat`, bit 0) and `random`
(seeded splitmix64). Each program runs from its round-1 base state under all three, then from
random start states (20 for the small programs, 3 for those that run keccak_f), cycling through
the three sources. Random states draw all GPRs except rsp, all 32 zmms, the six flags, the
stack and heap contents, and program arguments (lengths, offsets, alignments, loop counts)
within each program's precondition. DF stays 0 (ABI).

Per-clause mutation self-test: from every base state, 64 mutations of `(s, σ)`, of the successor
`σ'` (Frame), of `s'` (SameDom, CanonSucc) and of the layout (CodeFits) are run through the
checker; each must be reported under its clause, and the unmutated or allowed ones must be clean.

### Files

| file | what |
|---|---|
| `Lockstep.lean` | Everything Lean: programs and start states, Kraken stepping under `Host`, the model under a chosen `SailChoice`, `userInit`, the checker, the search, the mutation self-test. `att` prints a program for GNU as; `run` does the lockstep runs and writes `<prog>.summary.json` and traces. It imports `Out.Main` rather than `Out`, because `Out` declares a top-level `main`; so it runs with `lake env lean --run` (interpreted; about 20 ms per step with all checks). |
| `run2.py` | Orchestrator: `att`, then `sym@GOTPCREL` → `__got_sym` (absolute symbol at the slot, `ld --defsym`), GNU `as`, `ld -Ttext 0x401000 --no-relax`, sizes from marker labels; then `run`. Runs programs in parallel. `--patch OFF:BYTE` patches code bytes (fault injection); `--kmut PREFIX` flips CF in Kraken's successor of every instruction starting with PREFIX; `--kmut @fix-undef` makes Kraken's `undefined` a constant 0 (as if Kraken fixed values the model leaves undefined). |
| `postcheck2.py` | Checks every run's final state against the intended result computed in Python from the run's own initial state (reference Keccak-f[1600] and the Hasher sponge for the corpus functions). |
| `extract_fns.py` | Cuts several functions plus their rodata out of a corpus `.s` into one Kraken-parseable program; undefined call targets (the panic paths) become `ud2` stubs (`.short 2831`). |
| `corpus-fns/corpus_hasher_update.s`, `corpus_hasher_finalize.s` | `keccak256::Hasher::update` + memcpy + keccak_f, and `Hasher::finalize` + memcpy + memset + keccak_f, from `../corpus/asm/signatures-faithful.s` (sha256 4cd020e3…, the same bytes as leanVM's `signatures-x86_64.s`). Both read GOT slots (`memcpy@GOTPCREL`, `memset@GOTPCREL`) and call through them; keccak_f reads 192 bytes of rodata. |
| `summarize2.py` | Aggregates a work directory into `summary2.json` and a table. |
| `results/` | Round 2: `summary2.json` (per program and totals), `postcheck2.json`, `run2.log`, `fault-injection2.json`, `i1-and-c10.json`. Round 1 (kept): `summary.json`, `postcheck.json`, `run.log`, `fault-injection-swap.trace.jsonl`. |

### Rerun

```sh
cd /home/devops/riscv-fuzz/kraken-refinement
timeout 1800 lake build Out Kraken.X64.PrintATT Kraken.X64.Parser Kraken.X64.WP.Host   # once
cd satisfiability
W=/path/to/scratch/full
timeout 5400 python3 run2.py --work $W --jobs 24 > $W.log      # all programs, ~15 min on 24 jobs
# (programs with <= 3 random states, the keccak_f ones, run one process per run: --split)
python3 postcheck2.py $W
python3 summarize2.py $W results/                              # results/summary2.json
# fault injection and Kraken mutations (each must be reported)
python3 run2.py --work $W-xor2add --nrandom 20 --patch 1:01 swap
python3 run2.py --work $W-kmut --nrandom 20 --kmut incl flags_mix
python3 run2.py --work $W-fix --nrandom 20 --kmut @fix-undef flags_mix corpus_memset
# expected outcomes of the special programs: i1_* end in a model fault with CanonSucc false
# (issue I-1, excluded by step1C); c10_movaps_unaligned ends in a Kraken gp_unaligned while the
# model executes the instruction (review C-10)
```

Every Lean call has a `timeout` (`SAT_TIMEOUT`, default 3000 s).

### Limits

- Concrete runs, not a proof. Random start states only explore inputs within each program's
  precondition; the Kraken undefined search tries a finite candidate set for words.
- Bytes come from GNU as + ld, not from a verified encoder; `nop n` is printed `.nops n` and
  `l@GOTPCREL` as `__got_l` (same encoding, no GOT relaxation).
- `Encodable`'s "encode isSome" half is not checked (no encoder yet); only `CodeFits`.
- DF = 0 throughout; all addresses in the lower canonical half; no SSE arithmetic or AVX.

## Round 1 (upstream Kraken 566929d1, v4.29 model; kept)

Still runnable (re-checked 2026-12-07 on `swap` and `memcpy` with the built copies in
`<run>/sat-work/{kraken,x86lean}`: same step counts, no mismatches). It checks the round-0
relation, not DESIGN.md's; use round 2 for evidence about the current relation.


Concrete evidence that the simulation relation `R` of the refinement project is satisfiable
by real programs, and a first executable test of `step_sim`. One program is run in both
models from related start states, and `R` is checked at every Kraken step boundary.

The relation is the sketch in the project's CONTEXT.md:
- RegsAgree, FlagsAgree (RFLAGS bits 0,2,4,6,7,11, and DF = bit 10), and PcAgree (rip = pc, pc canonical).
- MemAgree, pointwise:
  - every dmem byte is at `memKey a = a mod 2^48`, with `a` canonical;
  - every instruction byte is in σ, outside dom dmem, and canonical;
  - data directives are unconstrained.
- UserMode64.

### Files

| file | what |
|---|---|
| `KDriver.lean` | Kraken side, run with `lake env lean --run` inside a built copy of upstream Kraken (566929d1, `nightly-2026-09-21`). It holds the program list and the initial Kraken states. `att` prints a program with marker labels. `serve` builds the Layout from the assembled sizes and answers `STEP` requests. Each request runs one `Executable.step` under three `undefined` oracles (all-zero, all-one, mixed). The fields that differ between the oracles form the wildcard mask. |
| `XDriver.lean` | x86isa side, run with `lake env lean` (via `#eval`, because `Out` already defines `main`) inside a copy of `sail-x86-from-acl2/lean` (v4.29.0). `build` constructs the witness σ. `checkR` is the decidable relation and names every violated clause. `negTests` holds 27 mutations of σ or s, each of which `checkR` must report. `ADV` runs `x86_fetch_decode_execute` until RIP = the Kraken pc and checks `.ok` and ms/fault after every step. |
| `run.py` | The orchestrator. Per program it does the following. (1) `att`, then GNU `as`. `nm` on the marker labels gives each directive's encoded size. `objcopy` gives the bytes, and there must be no relocations. (2) It starts both drivers. `INIT` builds σ and checks `R(s0, σ0)`, and also runs the negative controls. (3) It steps Kraken. x86isa runs until RIP matches, and R is checked with the mask. Kraken then continues from its state with the masked (`undefined`) fields set to x86isa's values. This is allowed because Kraken's `undefined` is demonic, so it must cover x86isa's choice. `--mutate OFF=BYTE` patches the code bytes (fault injection). |
| `postcheck.py` | Checks the final related state against each program's intended postcondition, computed independently in Python. For `keccak_f` this is a reference Keccak-f[1600]. |
| `extract_fn.py` | Cuts one function, plus the `.Lanon` rodata it references, out of a corpus `.s` into Kraken-parseable text. The rodata becomes `.quad` data directives of the program. |
| `corpus-fns/*.s` | `memcpy`, `memset` and `keccak_f`, extracted from `../corpus/asm/signatures-faithful.s` (sha256 4cd020e3…). |

### Rerun

```sh
RUN=/path/to/scratch
# Kraken copy: needs the toolchain leanprover/lean4-nightly:nightly-2026-09-21 (elan installs it).
rsync -a --exclude .git /home/devops/riscv-fuzz/kraken/ $RUN/kraken
(cd $RUN/kraken && timeout 3000 lake build Kraken)        # about 3 min on 48 cores
# x86isa copy: reuses the built .lake (Out is already built; nothing is rebuilt).
cp -a /home/devops/riscv-fuzz/sail-x86-from-acl2/lean $RUN/x86lean
# all programs (about 15 min, most of it keccak_f's 6.6k steps), then the postconditions
KRAKEN_DIR=$RUN/kraken X86_DIR=$RUN/x86lean SAT_TIMEOUT=3000 timeout 3600 \
  python3 run.py --work $RUN/out
python3 postcheck.py $RUN/out
# fault injection: swap with its first xor turned into sub (expect a reported mismatch)
KRAKEN_DIR=$RUN/kraken X86_DIR=$RUN/x86lean python3 run.py --work $RUN/out-mut --mutate 1=29 swap
```

Outputs go to `<work>/`:
- `summary.json`: per program, R at the start, the negative controls, the steps, the mismatches and the wildcards;
- `<prog>.trace.jsonl`: one line per Kraken step, with the instruction, the mask, the x86 step count and the violations;
- `<prog>.states.json`: the initial and final states;
- `<prog>.s`, `.objdump`, `.layout` and `.bin`: the encoding used.

### Limits (what this does not show)

- These are concrete runs from one initial state per program, not a proof.
- The wildcard mask is a heuristic: a field is masked if the three oracles disagree on it. It is right when Kraken writes the `undefined` value directly into the field, which holds for every `undefined` in `X64/Semantics.lean`.
- Because x86isa runs with `trivialChoiceSource` (undefined = 0), only that choice source is tested.
- The bytes come from GNU as, not from a verified encoder.
- The programs from `Kraken/X64/Examples/Examples.lean` are private to that module. Their source text is therefore copied verbatim into `KDriver.lean` and elaborated by the same parser.
