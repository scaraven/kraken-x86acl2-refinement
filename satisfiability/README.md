# Satisfiability harness: Kraken and x86isa in lockstep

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

## Files

| file | what |
|---|---|
| `KDriver.lean` | Kraken side, run with `lake env lean --run` inside a built copy of upstream Kraken (566929d1, `nightly-2026-09-21`). It holds the program list and the initial Kraken states. `att` prints a program with marker labels. `serve` builds the Layout from the assembled sizes and answers `STEP` requests. Each request runs one `Executable.step` under three `undefined` oracles (all-zero, all-one, mixed). The fields that differ between the oracles form the wildcard mask. |
| `XDriver.lean` | x86isa side, run with `lake env lean` (via `#eval`, because `Out` already defines `main`) inside a copy of `sail-x86-from-acl2/lean` (v4.29.0). `build` constructs the witness σ. `checkR` is the decidable relation and names every violated clause. `negTests` holds 27 mutations of σ or s, each of which `checkR` must report. `ADV` runs `x86_fetch_decode_execute` until RIP = the Kraken pc and checks `.ok` and ms/fault after every step. |
| `run.py` | The orchestrator. Per program it does the following. (1) `att`, then GNU `as`. `nm` on the marker labels gives each directive's encoded size. `objcopy` gives the bytes, and there must be no relocations. (2) It starts both drivers. `INIT` builds σ and checks `R(s0, σ0)`, and also runs the negative controls. (3) It steps Kraken. x86isa runs until RIP matches, and R is checked with the mask. Kraken then continues from its state with the masked (`undefined`) fields set to x86isa's values. This is allowed because Kraken's `undefined` is demonic, so it must cover x86isa's choice. `--mutate OFF=BYTE` patches the code bytes (fault injection). |
| `postcheck.py` | Checks the final related state against each program's intended postcondition, computed independently in Python. For `keccak_f` this is a reference Keccak-f[1600]. |
| `extract_fn.py` | Cuts one function, plus the `.Lanon` rodata it references, out of a corpus `.s` into Kraken-parseable text. The rodata becomes `.quad` data directives of the program. |
| `corpus-fns/*.s` | `memcpy`, `memset` and `keccak_f`, extracted from `../corpus/asm/signatures-faithful.s` (sha256 4cd020e3…). |

## Rerun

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

## Limits (what this does not show)

- These are concrete runs from one initial state per program, not a proof.
- The wildcard mask is a heuristic: a field is masked if the three oracles disagree on it. It is right when Kraken writes the `undefined` value directly into the field, which holds for every `undefined` in `X64/Semantics.lean`.
- Because x86isa runs with `trivialChoiceSource` (undefined = 0), only that choice source is tested.
- The bytes come from GNU as, not from a verified encoder.
- The programs from `Kraken/X64/Examples/Examples.lean` are private to that module. Their source text is therefore copied verbatim into `KDriver.lean` and elaborated by the same parser.
