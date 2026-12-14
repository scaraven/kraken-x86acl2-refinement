# kraken-x86acl2-refinement

This repository proves in Lean that [Kraken](https://github.com/AeneasVerif/kraken)'s x86-64
semantics is *sound* with respect to the ACL2
[x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) model: whatever Kraken
proves a program eventually reaches, the x86isa model also reaches, without faulting.

Kraken's x64 semantics is written by hand, to be fast to test and pleasant to prove against.
x86isa is an older, independently written and widely validated model of the ISA. Both are built
into one Lean project, so Kraken's semantics becomes something checked against a model rather
than something trusted.

The target programs are leanVM's leanXMSS signature verifier
([leanVM PR #990](https://github.com/leanEthereum/leanVM/pull/990)), in two generations:

- commit ae850bda: eight x86-64 functions, 1,819 instructions, 50 mnemonics;
- the PR's later head 3a2085219b: six functions, 1,624 instructions (wots_leaf and
  LayerSignature::read are inlined into xmss_verify; the five callees are unchanged). leanVM's
  proofs are composed with the refinement at this generation.

The documentation was written with Claude (Anthropic) under the direction of the repository's
author. Every stage was implemented and then reviewed adversarially by separate agents; the
reviews are in `doc/evidence/REVIEW-*.md` and the stage records in `doc/design/`.

## What is proved

```lean
/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem headline : RefinementFor Enc.enc S_xmss
```

In words: take any code layout, any source of the model's nondeterministic choices, and a Kraken
state `s` and model state `σ` that agree (`R`: same registers, flags, pc and data memory, with
the model's memory holding the encoder's bytes for every instruction). If Kraken proves that a
run from `s` eventually reaches a state satisfying `post`, then the model runs `n` steps without
a fault to a state that agrees with a Kraken state satisfying `post`. Along the way it touches
only data memory and the tracked registers and flags.

`R` also fixes the model's control state to the one a Linux user process runs under on the
reference host (AMD EPYC 9254): 64-bit mode at CPL 3, alignment checking off, CR0 = `0x80050033`,
CR4 = `0x40620` (PAE, OSFXSR, OSXMMEXCPT, OSXSAVE) and XCR0 = `0x2E7` (as `xgetbv` reports there).
A host whose kernel enables other state (another XCR0) is another instance, which the theorems do
not cover ([doc/DESIGN.md](doc/DESIGN.md) §3.3).

- `S_xmss` covers every instruction form of the ae850bda programs (a kernel-checked census).
  `headline_990 : RefinementFor Enc.enc S_xmss3a20`, with `S_xmss3a20 = S_xmss ∨ MovMI32`, is the
  same theorem for 3a2085219b, which adds one form (`movl $imm32, disp(%rsp)`).
- The encoder `Enc.enc` is verified: it is part of the statement and is not trusted.
- `headline_six` discharges the program and encoder premises for six ae850bda functions at their
  addresses in a stand-in ELF; `headline_990_verify` does so at 3a2085219b for `verifyHost`
  (xmss_verify and its five callees) in the ELF that leanVM's own recipe links.
- `headline_start` and `headline_990_start` show that the start relation is satisfiable, on six
  start states each, with a stack, the GOT and `.rodata`.
- `headline_step1` and `headline_990_step1` (and their `Spec`-shaped corollaries `headline_ret`,
  `headline_990_ret`) take Kraken's own `step1` in place of `step1C`, for programs that pass a
  kernel-checked stack discipline.
- `headline_sig` is a variant for code that may be interrupted by a signal handler (the red zone,
  DESIGN §3.9).
- Every headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is
  no `sorry`, `native_decide`, `bv_decide`, `implemented_by` or new axiom.

### The extended instruction set

`S_xmss` is exactly what leanXMSS uses. Four extension rounds proved much more of Kraken's
instruction set, so that the refinement stays usable when leanVM's code or compiler flags change:

```lean
theorem headline_ext  : RefinementFor Enc.enc S_ext       -- scalar forms
theorem headline_extX : RefinementFor Enc.encX S_extX     -- plus legacy SSE and VEX forms
theorem headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D)  -- plus hand-written semantics
```

- `S_ext` adds scalar forms to `S_xmss3a20`: the ALU, carry, shift, rotate, bit-test,
  bit-count, string, `xchg`, `push`/`pop`, move and multiply families at 8 to 64 bits, with
  memory operands at every address-size-64 operand and most address-size-32 ones.
- `S_extX` adds legacy SSE and VEX forms under `Enc.encX`, a verified encoder that equals
  `Enc.enc` on every other instruction, so a program may mix scalar and vector instructions.
- The x86isa model has no semantics for some instructions Kraken has (`pshufb`, `palignr`,
  `pblendw`, the SHA instructions, VEX `vmovd`/`vmovq`, every EVEX form). `S_D` holds 57 such
  cells, proved against `xstepM`: the model's step, or a transcription of the Intel SDM where the
  model fails.
- `S_ext` and `S_extX` also have step1 forms (`headline_ext_step1X`, `headline_extX_step1X`).
  The original theorems are re-derived from the extended ones; `RefinementFor` gained no
  hypothesis.
- All 216 forms of the first round's plan are proved, and of the 269 further cells it listed one
  is left: `bswap r16`, which Kraken leaves undefined. Every stage that added forms has a
  kernel-checked witness program, and 101,078 one-instruction hardware vectors (3,786, 12,515,
  36,098 and 48,679 by round) run the new forms on the CPU against Kraken and, for almost all,
  the model or `xstepM`.

Round by round, with every stage, count and gap: [doc/RESULTS.md](doc/RESULTS.md).

### Composition with leanVM (parked)

`compose/` (a separate Lake package) composed leanVM's `verify_correct` and its five callee
contracts at 3a2085219b with `headline_990_ret`, so that they hold on the x86isa model
([doc/evidence/compose.md](doc/evidence/compose.md)). It is parked: leanVM's proofs are written
against the fork `kevaundray/kraken@6930e39c`, which `compose/` still pins, while this package
now pins upstream Kraken. It is revived when leanVM moves to upstream Kraken.

## Design

- **Refinement, not bisimulation.** Kraken may be more restrictive than the hardware; it must
  never promise something the hardware does not do. One Kraken step is matched by some number
  `n` of model steps.
- **Kraken is imported, never copied.** The theorem mentions Kraken's own `step1`,
  `MachineState` and `Instr`, so a proof about Kraken's definitions transfers without a
  translation step. Until 2026-12-09 the pin was leanVM's fork `kevaundray/kraken@6930e39c`;
  [doc/PORT-KRAKEN-MAIN.md](doc/PORT-KRAKEN-MAIN.md) lists every statement the move changed.
- **The model is generated, not hand-ported.** x86isa is translated ACL2 → Sail → Lean by the
  [sail-x86-from-acl2](https://github.com/rems-project/sail-x86-from-acl2) pipeline and lightly
  post-processed by a logged script (`scripts/postprocess_model.py`). It is generic over the
  source of nondeterministic choices, so the theorem holds for every choice.
- **Kraken works one level above binaries; the model runs bytes.** A verified encoder bridges the
  two. Layouts and instruction sizes are hypotheses (`Encodable`), so Kraken stays
  layout-agnostic and the theorem still says something about a concrete ELF.
- **Proof by instruction.** A per-instruction simulation (`InstrSimFor`) lifts to a step
  simulation, then to refinement. The 73 instruction forms of `S_xmss` and every extension
  batch are proved in small, separately built modules, which keeps the model's large dispatch
  functions out of any single elaboration.

## What is not covered

- **The `step1C` premise.** `step1C` also requires every successor to have a canonical pc and
  rsp, which Kraken does not check (I-1a). The step1 theorems remove this for programs that pass
  the stack discipline (all ae850bda and 3a2085219b functions do), but they need a start state
  with a mapped stack and an address-space margin, and a postcondition with a canonical pc and
  rsp. leanVM's preconditions do not imply the margin or a canonical return address, so they are
  hypotheses of the composed theorems.
- **xmss_verify and wots_leaf at ae850bda** (784 instructions) are in `S_xmss`, but no layout at
  their ELF addresses is `Encodable`, because leanVM's ELF witness drifts after an empty
  alignment (I-2). `headline_i2` states the gap. It does not arise at 3a2085219b.
- **Two ELFs.** The ae850bda results use a stand-in ELF that this project assembled and linked
  from leanVM's assembly text, because leanVM ships no binary. The 3a2085219b results use the ELF
  that leanVM's link recipe builds, run here with the clang 23.1.1 bundled with Lean v4.36.0;
  whether leanVM's CI uses another clang is not known.
- **No real process image.** The composed theorems' start states are synthetic (a hand-placed
  stack and argument buffer, no loader or `_start`) and cover one layout. There is no start
  state for Hasher::update and Hasher::finalize, and `verify_reached`'s verdict on its all-zero
  inputs is not evaluated.
- **Model scope.** The statement is about a sequential 64-bit user-mode process: no paging, page
  permissions, interrupts or system state, signals only in `headline_sig`, and no instruction
  outside the proved sets (no SSE floating point). The vendored model itself does not implement
  AVX-512, `vmovd`/`vmovq`, or the legacy three-byte maps apart from MOVBE, ADCX and ADOX; only
  `headline_extM` covers such forms. Places where Kraken is stricter than the hardware
  (completeness) are not studied.

## What is trusted

- **The model translation.** The ACL2 → Sail → Lean translation of x86isa is trusted. I-6 to I-9
  show it can be wrong. Forms where it was known to be wrong were kept out of the proved sets
  until fixed (I-6, I-7 by the pinned translator patch; I-8 by lean-sail's fix); I-9 concerns only
  inputs where Kraken has no step. The translator and its patch are pinned in `vendor/translator/`,
  and `scripts/regen-model.sh` reproduces the model byte for byte. Other wrong forms may remain.
- **The hand-written semantics**, for `headline_extM` only: the SDM transcription in
  `KrakenRefinement/Manual/`, used where the model fails. It is tested, not proved: against an
  independent Python transcription (register forms only), the CPU, Kraken and the FIPS 180-4
  SHA-256 known answers.
- **The statement.** `R`, `Frame`, `step1C`, `runN`, `Canonical` and the idealised process in
  `KrakenRefinement/Statement/`, and `DomMargin` (`KrakenRefinement/Lift/Step1.lean`).
- **leanVM's statements**, for the composed theorems: `Spec`, the `Pre`/`Post` predicates,
  `verify_correct`'s hypotheses and `LeanXmss.verifyWithKeccak`.
- **The ELF facts**: the stand-in ELF's recipe (`vendor/leanxmss/LeanXmssElf/PROVENANCE`); for
  `verifyHost`, that `scripts/leanvm-elf.sh` runs leanVM's recipe, llvm-objdump's bytes and
  boundaries, and `scripts/import-leanxmss.py --gen 3a20`'s transcription of them
  ([doc/evidence/claimE.md](doc/evidence/claimE.md)).
- **leanVM's and mathlib's prebuilt `.olean` files**, which `compose/` imports from a leanVM
  checkout built elsewhere; its build does not re-check those proofs in the kernel.
- **CPU features.** The model reports every CPUID feature present. Programs using forms of the
  extended sets that need a feature (BMI1, LZCNT, POPCNT, BMI2, ADX; for `headline_extM` also
  those of `features_extM`) are covered only on a CPU that has it, and the `bsr` forms only where
  a zero source leaves the destination unchanged. `KrakenRefinement/Features/` proves which
  features each set can need (DESIGN §3.8).
- **The Lean kernel**, including its evaluation in `decide +kernel`.

Kraken's interpreters, the encoder and this project's proofs are checked, not trusted.

## Bugs found

Upstream status checked on 2026-12-09; I-110, I-111 and I-160 were filed on 2026-12-11. "Where"
names the layer that holds the defect. Details: DESIGN §7 and `issues/`.

| id | where | what | status |
|---|---|---|---|
| I-1a | Kraken | jumps, calls and returns to non-canonical addresses complete; the CPU raises #GP | [AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301) (open); fix proposed in [#313](https://github.com/AeneasVerif/kraken/pull/313) (open; indirect targets and `ret` only) |
| I-1b | ACL2 x86isa | a `ret` or `pop` that leaves RSP non-canonical does not complete; the CPU faults only at the next stack access | [acl2/acl2#2123](https://github.com/acl2/acl2/issues/2123); ACL2 run `issues/acl2-runs/caseB.out` |
| I-2 | leanVM | the ELF witness drifts after a zero-byte `.p2align` | fixed in [leanEthereum/leanVM#992](https://github.com/leanEthereum/leanVM/pull/992), merged into #990's branch; reaches `main` with #990 |
| I-4 | Kraken | `.align`'s fill byte is treated as a no-op | [AeneasVerif/kraken#303](https://github.com/AeneasVerif/kraken/issues/303) (open) |
| I-5 | Kraken | the Intel printer omits `OFFSET` on symbolic shift counts | [AeneasVerif/kraken#310](https://github.com/AeneasVerif/kraken/issues/310) (open) |
| — | Kraken | printer bugs on Lean-built ASTs | [#290](https://github.com/AeneasVerif/kraken/issues/290), [#291](https://github.com/AeneasVerif/kraken/issues/291) (open) |
| I-6 | Sail translation | 8- and 16-bit rotates by a count above the width (436 + 247 MODEL WRONG hardware vectors); ACL2 is correct | [rems-project/sail-x86-from-acl2#8](https://github.com/rems-project/sail-x86-from-acl2/issues/8) (open); fixed locally by I-200 |
| I-7 | Sail translation | the VEX.256 store writes 16 bytes and 16 zero bytes (all 108 ymm-store vectors); ACL2 writes 32 bytes | [rems-project/sail-x86-from-acl2#9](https://github.com/rems-project/sail-x86-from-acl2/issues/9) (latent in the published snapshot); fixed locally by I-201 |
| I-8 | lean-sail v6 `set_slice_int` | `bts` with a register base writes 0 or −1 (3 of 4 vectors); ACL2 is correct; unrelated to acl2/acl2#2066 | fixed upstream (lean-sail `aa16711`), vendored since round 2 |
| I-9 | ACL2 x86isa | a misaligned `movaps`/`movdqa`/`paddd`/`pshufd` memory operand completes where the CPU raises #GP (224 vectors); a fidelity gap only, as Kraken has no step there | [acl2/acl2#2122](https://github.com/acl2/acl2/issues/2122) (nearest earlier issue: [#1528](https://github.com/acl2/acl2/issues/1528)); ACL2 run `issues/acl2-runs/caseA.out` |
| I-110 | ACL2 x86isa (`bit.lisp`) | `btc [m], r` accesses the byte holding the bit, as the SDM permits; the CPU and Kraken access the word (6 vectors) | [acl2/acl2#2126](https://github.com/acl2/acl2/issues/2126) (2026-12-11) |
| I-111 | ACL2 x86isa (`bit.lisp`; also `bt`/`bts`/`btr`) | `btc [m], r` at address size 32 does not wrap the bit address at 2^32 (3 vectors); the form is excluded | [acl2/acl2#2125](https://github.com/acl2/acl2/issues/2125) (2026-12-11) |
| I-130 | Kraken vs this AMD CPU | a misaligned SHA memory source: Kraken raises #GP, Zen 4 completes (21 of 154 cases); an Intel i7-12650H raises #GP as Kraken does | not filed (AMD-only) |
| I-131 | `KrakenRefinement/Manual/` | the VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 was not modelled | closed in round 4 (user decision 2026-12-10) |
| I-160 | ACL2 x86isa | no VEX/EVEX #UD when CR4.OSXSAVE = 0 or XCR0 lacks the state; harmless under the pinned state | [acl2/acl2#2127](https://github.com/acl2/acl2/issues/2127) (2026-12-11) |
| I-200 | Sail translation | the translator fix for I-6 | fixed locally (`vendor/translator/local.patch`); upstream text ready, not posted |
| I-201 | Sail translation | the translator fix for I-7 | fixed locally (`vendor/translator/local.patch`); upstream text ready, not posted |
| I-300 | Kraken vs this AMD CPU | a 512-bit EVEX store at address size 32 whose upper half crosses 2^32: Kraken completes, Zen 4 faults (23 vectors); not checked on an Intel AVX-512 CPU | not filed |

## Testing

Proofs compare Kraken with the model only. Three kinds of tests check the rest; all ran on one
AMD EPYC 9254 (Zen 4) unless a file says otherwise.

- **Three-way lockstep** (`test/lockstep3/`, [doc/evidence/lockstep3.md](doc/evidence/lockstep3.md)):
  Kraken's `step1`, Kraken's interpreters and the model side by side over 335,127 Kraken steps,
  with checkers proved sound against `R`. 0 disagreements.
- **Model and Kraken against the CPU** (`test/hw/`, [doc/evidence/hw-model.md](doc/evidence/hw-model.md)):
  one-instruction vectors, 42,525 for the leanXMSS forms plus the per-stage suites of the
  extension rounds. Each vector gets a label: `agree`, `MODEL WRONG` (Kraken and the CPU agree,
  the model differs), `KRAKEN WRONG`, `COMMON-MODE` (Kraken and the model agree, the CPU differs)
  or `other`. Suites add their own labels for known classes, such as `gp-I9`, `I-7` or
  `kraken-undefined` (a result Kraken leaves undefined). The main run found no error that Kraken
  and the model share, and confirmed I-6 on the CPU.
- **Sweep K** (`test/hw/sweep-k/`): Kraken alone against the CPU, 101,623 vectors over every
  instruction shape of Kraken that has an x86 encoding (1,177 shapes, `CENSUS.md`). Labels: `agree`, `agree-masked` (equal outside Kraken-undefined bits),
  `agree-fault`, `SOUND-fault` (Kraken completes, the CPU faults), `SOUND-diff`, `COMPL-align`,
  `COMPL-nonmem`, `COMPL-unimpl`. It found I-300; every other disagreement is I-130 or an
  artefact of Kraken's printer (`test/hw/sweep-k/SUMMARY.md`).

## Building and checking

Requires `elan`. The toolchain is pinned in `lean-toolchain` (Lean v4.36.0). Kraken is pinned in
`lakefile.toml` to `scaraven/kraken@f714b538` (AeneasVerif/kraken `main` 5b3a3cbd plus PR #274).
lean-sail is vendored in `vendor/lean-sail` at rems-project/lean-sail `main` `e4745c82` (tag v10)
with its toolchain set to v4.36.0 (`vendor/lean-sail/PROVENANCE`).

```sh
lake build                                   # default target: KrakenRefinement
lake env lean test/headline/Axioms.lean      # axiom audit of every headline theorem
lake build Lockstep3 HwVec                   # lockstep harness (test/lockstep3/README.md), hw vectors
test/hw/movmi32/run.sh W                     # model, Kraken and CPU on MovMI32 (test/hw/README.md)
scripts/regen-model.sh ACL2_DIR WORK         # regenerate vendor/x86isa and compare it byte for byte
# parked until leanVM moves to upstream Kraken (compose/ pins the fork 6930e39c):
compose/reuse-leanvm-build.sh LEANVM         # once: reuse a built leanVM checkout at 3a2085219b
(cd compose && lake build)                   # leanVM's theorems on the model, with axiom audit
```

The vendored model (`vendor/x86isa`) takes a while to build the first time; later builds reuse
it. `compose/` was built only after the reuse script; building it without one is untested and
needs mathlib's cache (`lake exe cache get`) ([doc/evidence/compose.md](doc/evidence/compose.md) §4).

## Layout

| path | contents |
|---|---|
| `KrakenRefinement/Statement/` | the statements: `R`, `StepSimFor`, `RefinementFor` and the start relation |
| `KrakenRefinement/Encoder/` | the verified encoders `Enc.enc`, `Enc.encX` |
| `KrakenRefinement/Sim/` | per-instruction simulation proofs, in batches |
| `KrakenRefinement/Programs/`, `Programs3a20/` | the leanXMSS programs of each generation at their ELF layouts: census, start states |
| `KrakenRefinement/Lift/` | the stack-discipline check and the `step1 → step1C` lift |
| `KrakenRefinement/Headline*` | the headline theorems |
| `KrakenRefinement/Ext/`, `Manual/`, `Features/` | the extended sets and their witnesses; the hand-written semantics and `xstepM`; CPU-feature bounds |
| `vendor/x86isa/`, `vendor/translator/` | the generated x86isa model, and the pinned translator and its patch |
| `vendor/leanxmss/`, `vendor/leanxmss3a20/` | leanVM's programs and ELF data for each generation |
| `compose/` | separate package: leanVM's theorems composed with the refinement (parked) |
| `scripts/` | importers, the model post-processor and regeneration script, `leanvm-elf.sh` |
| `test/` | axiom audits, census, lockstep, differential and hardware tests |
| `issues/` | bug write-ups and upstream report texts |
| `doc/` | design, results, evidence and reports (below) |

## Further reading

- [doc/DESIGN.md](doc/DESIGN.md): the design, every decision with its reason (§8), and an
  overview for readers who do not read Lean (§0).
- [doc/RESULTS.md](doc/RESULTS.md): what each extension round and stage proved and tested.
- `doc/design/EXTEND-ABC.md`, `EXTEND-2.md`, `EXTEND-3.md`, `EXTEND-4.md`: the record of each
  extension round, stage by stage. [doc/PORT-KRAKEN-MAIN.md](doc/PORT-KRAKEN-MAIN.md): every
  statement the move from leanVM's Kraken fork to upstream Kraken changed.
- [doc/evidence/headline.md](doc/evidence/headline.md): the evidence for the ae850bda headline;
  `doc/evidence/` also holds the review files and each stage's evidence.
- [doc/report/headline-report.html](doc/report/headline-report.html) and
  [doc/report/extension-report.html](doc/report/extension-report.html): readable reports.
