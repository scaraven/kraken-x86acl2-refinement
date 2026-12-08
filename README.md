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
([leanVM PR #990](https://github.com/leanEthereum/leanVM/pull/990)): eight x86-64
functions, 1,819 instructions, 50 mnemonics. These are the programs whose
Kraken proofs we want to carry over to the real machine.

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

- `S_xmss` covers every instruction form in the leanXMSS programs. A
  kernel-checked census confirms this in the default build.
- The encoder `Enc.enc` is verified: it is part of the statement and is not
  trusted.
- `headline_six` discharges the program and encoder premises for memcpy, memset,
  keccak_f, Hasher::update, Hasher::finalize and LayerSignature::read at their
  ELF addresses.
- `headline_start` shows the start relation is satisfiable on six start states
  that include a stack, the GOT and `.rodata`.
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
  to a step simulation, then to refinement. The 73 instruction forms are proved
  in small, separately built batches. This keeps the model's large dispatch
  functions out of any single elaboration.
- **Testing alongside proving.** A three-way lockstep harness runs Kraken's
  interpreter, the x86isa model and its executable form side by side. Over
  about 335,000 steps it found 0 disagreements.

## Status

The headline theorem is proved and builds in the default target.

**Composition with leanVM** (`compose/`, a separate Lake package, `doc/evidence/compose.md`):
at leanVM PR #990's head 3a2085219b, leanVM's `verify_correct` and its five callee contracts
are composed with the refinement on `verifyHost` (the layout of the ELF leanVM's own recipe
links). Their conclusions hold on the x86isa model, given leanVM's preconditions, the lift's
address-space margin and canonical return address, and `R` at the entry. All hypotheses of
the composed memcpy, memset, keccak_f and `verify_correct` theorems are shown jointly
satisfiable on synthetic start states, and from those states the model runs each of the four
functions to its return (`memcpy_reached`, `memset_reached`, `keccakF_reached`,
`verify_reached`).

What is *not* covered:

- **xmss_verify and wots_leaf at ae850bda** (784 instructions) are in `S_xmss`, but no layout
  at their ELF addresses is `Encodable`. This is because of an alignment drift in
  leanVM's ELF witness (issue I-2). `headline_i2` states the gap as a theorem. I-2 does not
  arise at 3a2085219b, where `verifyHost` (xmss_verify and its five callees) is `Encodable`.
- **The premise is `step1C`, not Kraken's `step1`.** `step1C` additionally
  requires every successor to have a canonical pc and rsp, which Kraken does not
  check (issue I-1a). `headline_step1` closes the gap generically: it takes
  Kraken's plain `Eventually (step1 Host.exe)` premise, for every program that
  passes a kernel-checked stack-discipline check (all eight vendored functions
  do), every start state with a mapped stack and an address-space margin, and
  every postcondition whose states have a canonical pc and rsp (for leanVM's
  `Spec`, a canonical return address) (`doc/evidence/lift.md`). It keeps the
  headline's `ProgIn` and `Encodable`, so far discharged for six ae850bda functions at
  their linked layout and for `verifyHost` at 3a2085219b.
- **The ELF is a stand-in.** It is assembled and linked by this project from
  leanVM's assembly text, because leanVM ships no binary.
- **No run from a real process image.** The start states of the model runs above
  satisfy leanVM's preconditions but are synthetic (a hand-placed stack and argument
  buffer, no loader or `_start`), and only one layout (`verifyHost`) is covered. No
  start state is given for Hasher::update and Hasher::finalize.

The design, the open decisions (D-A to D-I) and the measured costs are in
[doc/DESIGN.md](doc/DESIGN.md). The evidence for the headline is in
[doc/evidence/headline.md](doc/evidence/headline.md), and a readable report is
at [doc/report/headline-report.html](doc/report/headline-report.html).

## Bugs found

| id | where | what | status |
|---|---|---|---|
| I-1a | Kraken | accepts jumps, calls and returns to non-canonical addresses (hardware faults) | [issues/1-…](issues/1-noncanonical-control-transfer) |
| I-4 | Kraken | `.align`'s fill byte is treated as a no-op | [AeneasVerif/kraken#303](https://github.com/AeneasVerif/kraken/issues/303) |
| I-5 | Kraken | Intel printer omits `OFFSET` on symbolic shift counts | [issues/4-…](issues/4-intel-shift-count-offset) |
| — | Kraken | printer bugs on Lean-built ASTs | [#290](https://github.com/AeneasVerif/kraken/issues/290), [#291](https://github.com/AeneasVerif/kraken/issues/291) |
| I-2 | leanVM | ELF witness drifts after a zero-byte `.p2align` | [issues/2-…](issues/2-elf-witness-align-drift) |
| I-1b | x86isa | faults on a non-canonical rsp earlier than hardware | DESIGN §7 |
| I-6 | x86isa (as translated) | 8- and 16-bit rotates by more than the width (confirmed on hardware) | DESIGN §7, `issues/6-model-narrow-rotate/` |

## Model scope

The statement is about a sequential 64-bit user-mode process.

Included
- 64-bit mode, including 32-bit and smaller operations available in this mode
- General-purpose registers with partial-register access, and status flags
- Data memory, including the red zone, and an adversarial-signal variant
  (`headline_sig`) for code that keeps live data below `rsp - 128`
- Every instruction form used by leanXMSS, including `.align` padding

Excluded
- Paging, page permissions and virtual memory
- Interrupts and signals (except in `headline_sig`), and system state
- Instructions outside `S_xmss`
- Completeness: places where Kraken is stricter than the hardware

## Trusted base

- **The model translation.** The ACL2 → Sail → Lean translation of x86isa is
  trusted. Bug I-6 shows it can be wrong.
- **The statement.** The definitions in `KrakenRefinement/Statement/` are
  trusted: `R`, `Frame`, `step1C`, `runN` and the idealised process.
- **The stand-in ELF.** Its build recipe (`vendor/leanxmss/LeanXmssElf/PROVENANCE`)
  is trusted for the per-function hosts.
- **The Lean kernel.**

Kraken's interpreters, the encoder and all proofs are checked, not trusted.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (Lean v4.36.0).

```sh
lake build                                   # default target: KrakenRefinement
lake env lean test/headline/Axioms.lean      # axiom audit of every headline theorem
lake build Lockstep3                         # three-way lockstep harness (test/lockstep3/README.md)
compose/reuse-leanvm-build.sh LEANVM         # once: reuse a built leanVM checkout at 3a2085219b
(cd compose && lake build)                   # leanVM's theorems on the model, with axiom audit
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
| `KrakenRefinement/Programs/` | the leanXMSS programs at their ELF layout: census, start states |
| `KrakenRefinement/Headline*` | the headline theorems |
| `vendor/x86isa/` | the regenerated x86isa model (Sail → Lean), with `PROVENANCE` |
| `vendor/leanxmss/` | leanVM's leanXMSS programs and the stand-in ELF data |
| `compose/` | separate package: leanVM's x86-64 theorems composed with the refinement |
| `test/` | axiom audits, census, lockstep and differential tests |
| `doc/` | design, evidence, reviews and reports |
| `issues/` | bug write-ups and drafts for upstream |

## How this was made

This project was developed with Claude Code (Claude Opus 5.5). Every stage went
through implementation, adversarial review by separate agents, and fix rounds;
the reviews are in `doc/evidence/REVIEW-*.md`.
