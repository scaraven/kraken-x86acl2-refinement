# kraken-x86acl2-refinement

This repository proves in Lean that [Kraken](https://github.com/AeneasVerif/kraken)'s
x86-64 semantics is *sound* with respect to the ACL2
[x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) model:
whatever Kraken proves a program eventually reaches, the x86isa model also
reaches, without faulting.

Kraken's x64 semantics is written by hand, to be fast to test and pleasant to
prove against. x86isa is an older, independently written and widely validated
model of the ISA. We bring the two into one Lean build and prove that
Kraken refines x86isa. Kraken's semantics then becomes something you can check
against a model, not something you have to trust.

The target programs are leanVM's leanXMSS signature verifier
([leanVM PR #990](https://github.com/leanEthereum/leanVM/pull/990)), in two generations:

- at commit ae850bda: eight x86-64 functions, 1,819 instructions, 50 mnemonics. The headline
  theorem below was first established for these.
- at the PR's later head 3a2085219b: six functions, 1,624 instructions. wots_leaf and
  LayerSignature::read are inlined into xmss_verify, and the five callees are unchanged. This is
  the generation whose leanVM proofs are composed with the refinement (Status).

These are the programs whose Kraken proofs we want to carry over to the real machine.

## The theorem

```lean
/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem headline : RefinementFor Enc.enc S_xmss
```

In words: take any code layout, any source of the model's nondeterministic
choices, and a Kraken state `s` and model state `σ` that agree (`R`: same
registers, flags, pc and data memory, with the model's memory holding the
encoder's bytes for every instruction). Suppose Kraken proves that a run from
`s` eventually reaches a state satisfying `post`. Then the model runs `n` steps
without a fault to a state that agrees with a Kraken state satisfying `post`.
Along the way it touches only data memory and the tracked registers and flags.

- `S_xmss` covers every instruction form in the ae850bda programs. A
  kernel-checked census confirms this in the default build. At 3a2085219b two xmss_verify
  instructions (`movl $imm32, disp(%rsp)`, the form `MovMI32`) are not accepted by `S_xmss`'s
  classifier. `headline_990 : RefinementFor Enc.enc S_xmss3a20`, with
  `S_xmss3a20 = S_xmss ∨ MovMI32`, is the same theorem for that set
  (`KrakenRefinement/Headline990.lean`). The composition uses it.
- The encoder `Enc.enc` is verified: it is part of the statement and is not
  trusted.
- `headline_six` discharges the program and encoder premises for the six ae850bda functions
  memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and LayerSignature::read at their
  addresses in the stand-in ELF. `headline_990_verify` discharges them at 3a2085219b for
  `verifyHost`, which holds xmss_verify and its five callees at their addresses in the ELF that
  leanVM's own recipe links.
- `headline_start` and `headline_990_start` show the start relation is satisfiable on six start
  states for each generation. The states include a stack, the GOT and `.rodata`.
- `headline_step1` and `headline_990_step1` (with their `Spec`-shaped corollaries
  `headline_ret` and `headline_990_ret`) take Kraken's own `step1` in place of `step1C`
  (see Status).
- Every headline theorem depends only on `propext`, `Classical.choice` and
  `Quot.sound`. There is no `sorry`, `native_decide`, `bv_decide`,
  `implemented_by` or new axiom.

## Design

These are the main features of the development.
- **Refinement, not bisimulation.** Kraken may be more restrictive than the
  hardware; it must never promise something the hardware does not do. One
  Kraken step is matched by some number `n` of model steps.
- **Kraken is imported, never copied.** The theorem mentions Kraken's own
  `step1`, `MachineState` and `Instr`, from the fork the leanXMSS proofs use
  ([kevaundray/kraken@6930e39](https://github.com/kevaundray/kraken/tree/6930e39c710ac5e5307612e985f97520858023ab)).
  A proof about Kraken's definitions transfers without a translation step.
- **The model is regenerated, not hand-ported.** x86isa is translated ACL2 →
  Sail → Lean by the
  [sail-x86-from-acl2](https://github.com/rems-project/sail-x86-from-acl2)
  pipeline, then lightly post-processed by a logged script
  (`scripts/postprocess_model.py`). It is generic over the source of
  nondeterministic choices, so the theorem holds for every choice.
- **Kraken works one level above binaries; the model runs bytes.** A verified
  encoder bridges the two. Layouts and instruction sizes are hypotheses
  (`Encodable`), so Kraken stays layout-agnostic and the theorem still says
  something about a concrete ELF.
- **Proof by instruction.** A per-instruction simulation (`InstrSimFor`) lifts
  to a step simulation, then to refinement. The 73 instruction forms of `S_xmss`
  (ae850bda), and `MovMI32` for 3a2085219b (`instrSim_movMI32`), are proved
  in small, separately built batches. This keeps the model's large dispatch
  functions out of any single elaboration.
- **Testing alongside proving.** A three-way lockstep harness runs Kraken's
  interpreter, the x86isa model and its executable form side by side. Over
  about 335,000 steps it found 0 disagreements
  ([doc/evidence/lockstep3.md](doc/evidence/lockstep3.md)). A hardware run compares the model,
  Kraken and this machine's CPU (AMD Zen 4) on 42,525 one-instruction inputs. It found no error
  that Kraken and the model share, and it confirmed bug I-6 on hardware
  ([doc/evidence/hw-model.md](doc/evidence/hw-model.md)). Both runs cover the ae850bda programs.
  For 3a2085219b, the hardware and lockstep evidence is smaller: vectors for the new `MovMI32`
  form and the first 9,000 steps of xmss_verify at `verifyHost` (hw-model.md, "The 3a2085219b
  generation").

## Status

The headline theorem is proved and builds in the default target.

**Composition with leanVM** (`compose/`, a separate Lake package,
[doc/evidence/compose.md](doc/evidence/compose.md)). At leanVM PR #990's head 3a2085219b,
leanVM's `verify_correct` and its five callee contracts are composed with `headline_990_ret` on
`verifyHost`:

- `verify_refines`: leanVM's `verify_correct` on the x86isa model. Given its preconditions, the
  lift's address-space margin and canonical return address, and `R` at xmss_verify's entry, the
  model runs without a fault to a state related to one that meets `verify_correct`'s
  postcondition. `verify_model` reads that off the model state: RIP is the return address, RAX is
  `LeanXmss.verifyWithKeccak`'s verdict, RSP is 8 higher, the callee-saved registers and memory
  outside the stack frame are unchanged.
- `memcpy_refines`, `memset_refines`, `keccakF_refines`, `update_refines`, `finalize_refines`:
  the same for each callee contract, from the generic `spec_refines`.
- `memcpy_reached`, `memset_reached`, `keccakF_reached`, `verify_reached`: all hypotheses of the
  memcpy, memset, keccak_f and `verify_correct` theorems are shown jointly satisfiable on synthetic
  start states, and from those states the model runs each of the four functions to its return.

The side conditions at 3a2085219b, on the ELF leanVM's recipe links, are in
[doc/evidence/claimE.md](doc/evidence/claimE.md). The lift from `step1` to `step1C` is in
[doc/evidence/lift.md](doc/evidence/lift.md).

What is *not* covered:

- **xmss_verify and wots_leaf at ae850bda** (784 instructions) are in `S_xmss`, but no layout
  at their ELF addresses is `Encodable`. This is because of an alignment drift in
  leanVM's ELF witness (issue I-2). `headline_i2` states the gap as a theorem. I-2 does not
  arise at 3a2085219b, where `verifyHost` (xmss_verify and its five callees) is `Encodable`.
- **The premise is `step1C`, not Kraken's `step1`.** `step1C` additionally
  requires every successor to have a canonical pc and rsp, which Kraken does not
  check (issue I-1a). `headline_step1` closes the gap generically: it takes
  Kraken's plain `Eventually (step1 Host.exe)` premise, for every program that
  passes a kernel-checked stack-discipline check (all eight ae850bda and all six 3a2085219b
  functions do), every start state with a mapped stack and an address-space margin, and
  every postcondition whose states have a canonical pc and rsp (for leanVM's
  `Spec`, a canonical return address). It keeps the headline's `ProgIn` and `Encodable`, so far
  discharged for six ae850bda functions at their stand-in layout and for `verifyHost` at
  3a2085219b. The margin and the canonical return address are not implied by leanVM's
  preconditions, so they remain hypotheses of the composed theorems.
- **Two ELFs, one per generation.** The ae850bda results use a stand-in ELF that this project
  assembled and linked from leanVM's assembly text (rustc's integrated assembler in place of
  `clang -c`, an assembly `_start`), because leanVM ships no binary. The 3a2085219b results,
  including the composition, use the ELF that leanVM's own link recipe (`run/xmss-check.sh`)
  builds. This project ran that recipe (`scripts/leanvm-elf.sh`) with the clang 23.1.1 bundled
  with Lean v4.36.0. Whether leanVM's CI uses another clang build is not known.
- **No run from a real process image.** The start states of the model runs above
  satisfy leanVM's preconditions but are synthetic (a hand-placed stack and argument
  buffer, no loader or `_start`), and only one layout (`verifyHost`) is covered. No
  start state is given for Hasher::update and Hasher::finalize, and the verdict that
  `verify_reached` computes on its all-zero inputs is not evaluated.

The design, the open decisions (D-A to D-I) and the measured costs are in
[doc/DESIGN.md](doc/DESIGN.md). The evidence for the ae850bda headline is in
[doc/evidence/headline.md](doc/evidence/headline.md). A readable report is
at [doc/report/headline-report.html](doc/report/headline-report.html) (as of 2026-12-08 it
describes the state before stages ELF, LIFT, HW and COMPOSE, until it is regenerated).

## Bugs found

| id | where | what | status |
|---|---|---|---|
| I-1a | Kraken | accepts jumps, calls and returns to non-canonical addresses (hardware faults) | [issues/1-…](issues/1-noncanonical-control-transfer) |
| I-4 | Kraken | `.align`'s fill byte is treated as a no-op | [AeneasVerif/kraken#303](https://github.com/AeneasVerif/kraken/issues/303) |
| I-5 | Kraken | Intel printer omits `OFFSET` on symbolic shift counts | [issues/4-…](issues/4-intel-shift-count-offset) |
| — | Kraken | printer bugs on Lean-built ASTs | [#290](https://github.com/AeneasVerif/kraken/issues/290), [#291](https://github.com/AeneasVerif/kraken/issues/291) |
| I-2 | leanVM | ELF witness drifts after a zero-byte `.p2align` | [issues/2-…](issues/2-elf-witness-align-drift) |
| I-1b | x86isa | faults on a non-canonical rsp earlier than hardware | DESIGN §7 |
| I-6 | x86isa (as translated) | 8- and 16-bit `rol`/`ror` by a masked count above the width, by immediate or `%cl` (confirmed on hardware) | DESIGN §7, `issues/6-model-narrow-rotate/` |

## Model scope

The statement is about a sequential 64-bit user-mode process.

Included
- 64-bit mode, including 32-bit and smaller operations available in this mode
- General-purpose registers with partial-register access, and status flags
- Data memory, including the red zone, and an adversarial-signal variant
  (`headline_sig`) for code that keeps live data below `rsp - 128`
- Every instruction form used by leanXMSS (`S_xmss` at ae850bda, `S_xmss3a20` at
  3a2085219b), including `.align` padding

Excluded
- Paging, page permissions and virtual memory
- Interrupts and signals (except in `headline_sig`), and system state
- Instructions outside `S_xmss` (or `S_xmss3a20`)
- Completeness: places where Kraken is stricter than the hardware

## Trusted base

- **The model translation.** The ACL2 → Sail → Lean translation of x86isa is
  trusted. Bug I-6 shows it can be wrong.
- **The statement.** The definitions in `KrakenRefinement/Statement/` are
  trusted: `R`, `Frame`, `step1C`, `runN`, `Canonical` and the idealised process. So is
  `DomMargin` (`KrakenRefinement/Lift/Step1.lean`), the margin hypothesis that the composed
  theorems keep next to a canonical return address.
- **leanVM's statements**, for the composed theorems: `Spec`, the `Pre`/`Post` predicates,
  `verify_correct`'s hypotheses and `LeanXmss.verifyWithKeccak`, read as leanVM states them.
- **The ELF facts.** For the ae850bda hosts, the stand-in ELF's build recipe
  (`vendor/leanxmss/LeanXmssElf/PROVENANCE`). For `verifyHost` at 3a2085219b, the claim that
  `scripts/leanvm-elf.sh` runs leanVM's link recipe (with the Lean-bundled clang),
  llvm-objdump's instruction bytes and boundaries, and `scripts/import-leanxmss.py --gen 3a20`'s
  transcription of them (`vendor/leanxmss3a20/LeanXmss3a20Elf/ELF-PROVENANCE`,
  [doc/evidence/claimE.md](doc/evidence/claimE.md)).
- **leanVM's and mathlib's prebuilt `.olean` files.** `compose/` imports leanVM's proofs from a
  leanVM checkout built elsewhere (`compose/reuse-leanvm-build.sh`). Its build replays those
  files and does not re-check leanVM's or mathlib's proofs in the kernel; they were checked when
  that checkout was built. The axiom audit reads their axioms from the same files.
- **The Lean kernel**, including its evaluation in `decide +kernel`.

Kraken's interpreters, the encoder and this project's proofs are checked, not trusted. leanVM's
proofs are checked by the leanVM build that produced the `.olean` files above.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (Lean v4.36.0).

```sh
lake build                                   # default target: KrakenRefinement
lake env lean test/headline/Axioms.lean      # axiom audit of every headline theorem
lake build Lockstep3 HwVec                   # lockstep harness (test/lockstep3/README.md), hw vectors
compose/reuse-leanvm-build.sh LEANVM         # once: reuse a built leanVM checkout at 3a2085219b
(cd compose && lake build)                   # leanVM's theorems on the model, with axiom audit
test/hw/movmi32/run.sh W                     # model, Kraken and CPU on MovMI32 (test/hw/README.md)
```

The vendored model (`vendor/x86isa`) is large and takes a while to build the
first time. Later builds reuse it. `compose/` was built only after the reuse script; building it
without one (Lake cloning the pinned revisions) is untested and needs mathlib's cache
(`lake exe cache get`) to avoid compiling mathlib (`doc/evidence/compose.md` §4).

## Layout

| path | contents |
|---|---|
| `KrakenRefinement/Statement/` | the statements: `R`, `StepSimFor`, `RefinementFor` and the start relation |
| `KrakenRefinement/Encoder/` | the verified encoder |
| `KrakenRefinement/Sim/` | per-instruction simulation proofs, in batches |
| `KrakenRefinement/Programs/` | the ae850bda programs at their stand-in ELF layout: census, start states |
| `KrakenRefinement/Programs3a20/` | the 3a2085219b programs at the leanVM-recipe ELF layout: census, `MovMI32`, `S_xmss3a20`, `verifyHost`, start states |
| `KrakenRefinement/Lift/` | the stack-discipline check and the `step1 → step1C` lift |
| `KrakenRefinement/Headline*` | the headline theorems (`Headline.lean`, `Headline/`: ae850bda and generic; `Headline990*`: 3a2085219b) |
| `vendor/x86isa/` | the regenerated x86isa model (Sail → Lean), with `PROVENANCE` |
| `vendor/leanxmss/` | leanVM's leanXMSS programs at ae850bda and the stand-in ELF data |
| `vendor/leanxmss3a20/` | leanVM's programs at 3a2085219b and the leanVM-recipe ELF data |
| `compose/` | separate package: leanVM's x86-64 theorems composed with the refinement |
| `scripts/` | importers, the model post-processor, `leanvm-elf.sh`, `check-layout.py` |
| `test/` | axiom audits, census, lockstep and differential tests |
| `test/hw/` | the model, Kraken and the CPU on the same inputs |
| `doc/` | design, evidence, reviews and reports |
| `issues/` | bug write-ups and drafts for upstream |

## How this was made

This project was developed with Claude Code (Claude Opus 5.5). Every stage went
through implementation, adversarial review by separate agents, and fix rounds;
the reviews are in `doc/evidence/REVIEW-*.md`.
