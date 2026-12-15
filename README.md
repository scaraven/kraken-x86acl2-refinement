# kraken-x86acl2-refinement

This repository proves in Lean that [Kraken](https://github.com/AeneasVerif/kraken)'s x86-64
semantics is *sound* with respect to the ACL2
[x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) model: whatever Kraken
proves a program eventually reaches, the x86isa model also reaches, without faulting. Kraken's
semantics is written by hand, to be fast to test and pleasant to prove against; x86isa is an
older, independently written and widely validated model. With both in one Lean project, Kraken's
semantics is checked against a model rather than trusted.

The target programs are leanVM's leanXMSS signature verifier
([leanVM PR #990](https://github.com/leanEthereum/leanVM/pull/990)) at commit ae850bda (eight
functions, 1,819 instructions, 50 mnemonics) and at the PR's later head 3a2085219b (six functions,
1,624 instructions: wots_leaf and LayerSignature::read are inlined into xmss_verify, the five
callees are unchanged; leanVM's proofs are composed with the refinement at this generation).

This project, its code and its documentation, was developed with Claude Code (Claude Opus 5.5,
Anthropic) under the direction of the repository's author. Every stage went through
implementation, adversarial review by separate agents, and fix rounds; the reviews are in
`doc/evidence/REVIEW-*.md` and the stage records in `doc/design/`.

## What is proved

```lean
/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem headline      : RefinementFor Enc.enc S_xmss           -- every form of the ae850bda programs
theorem headline_990  : RefinementFor Enc.enc S_xmss3a20       -- S_xmss ∨ MovMI32, for 3a2085219b
theorem headline_ext  : RefinementFor Enc.enc S_ext            -- scalar extension
theorem headline_extX : RefinementFor Enc.encX S_extX          -- plus legacy SSE and VEX
theorem headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D) -- plus hand-written semantics
```

In words: take any code layout, any source of the model's nondeterministic choices, and a Kraken
state `s` and model state `σ` that agree (`R`: same registers, flags, pc and data memory, with the
model's memory holding the encoder's bytes for every instruction). If Kraken proves that a run
from `s` eventually reaches a state satisfying `post`, the model runs `n` steps without a fault to
a state that agrees with a Kraken state satisfying `post`, touching only data memory and the
tracked registers and flags. `R` also pins the model's control state to the one a Linux user
process runs under on the reference host (AMD EPYC 9254): 64-bit mode at CPL 3, alignment checking
off, CR0 = `0x80050033`, CR4 = `0x40620`, XCR0 = `0x2E7`. Another XCR0 is another instance, which
the theorems do not cover (DESIGN §3.3).

- The encoders `Enc.enc` and `Enc.encX` are verified: they are part of the statement.
- `headline_six` and `headline_990_verify` discharge the program and encoder premises at the
  functions' ELF addresses; `headline_start` and `headline_990_start` show the start relation is
  satisfiable. `headline_step1`, `headline_990_step1`, `headline_ret` and `headline_990_ret` take
  Kraken's own `step1` in place of `step1C` for programs that pass a kernel-checked stack
  discipline; `headline_sig` covers code interrupted by a signal handler (DESIGN §3.9).
- `S_ext` adds the scalar ALU, carry, shift, rotate, bit-test, bit-count, string, `xchg`,
  `push`/`pop`, move and multiply families at 8 to 64 bits, most with memory operands at address
  sizes 64 and 32; a few memory operand kinds are still out (for example `btc [m], r` has only a
  register base at address size 64; the gaps are listed per round in doc/RESULTS.md). `S_D` holds
  57 cells the model cannot execute (`pshufb`, `palignr`, `pblendw`, SHA, VEX `vmovd`/`vmovq`,
  EVEX), proved against `xstepM`: the model's step, or a transcription of the Intel SDM where the
  model fails. The EVEX memory forms are proved for the encodings assemblers emit, including the
  compressed `disp8*N` displacement ([doc/evidence/disp8n.md](doc/evidence/disp8n.md)).
- Of the 216 forms planned in the first extension round all are proved, and of the 269 further
  cells it listed one is left (`bswap r16`, which Kraken leaves undefined). The original headlines
  are derived from the extended ones; `RefinementFor` gained no hypothesis.
- `compose/` (a separate package) composed leanVM's `verify_correct` and five callee contracts at
  3a2085219b with `headline_990_ret` ([doc/evidence/compose.md](doc/evidence/compose.md)). It is
  parked: it pins leanVM's fork `kevaundray/kraken@6930e39c`, while this package pins upstream.
- Every headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

Round by round (Rounds 1-4), with every stage, count and gap: [doc/RESULTS.md](doc/RESULTS.md).

## Design

Refinement, not bisimulation: Kraken may be stricter than the hardware but must never promise what
the hardware does not do, and one Kraken step is matched by `n` model steps. Kraken is imported,
never copied, so the theorem is about Kraken's own `step1`, `MachineState` and `Instr`. The model is
generated (ACL2 → Sail → Lean by
[sail-x86-from-acl2](https://github.com/rems-project/sail-x86-from-acl2), post-processed by
`scripts/postprocess_model.py`) and generic over its nondeterministic choices. Layouts are
hypotheses (`Encodable`). Proofs go instruction by instruction (`InstrSimFor`: the 73 forms of
`S_xmss`, then each extension batch) in small, separately built modules, and lift to refinement.
Every decision and its reason: DESIGN §8 and §10.

## What is not covered

- **The `step1C` premise.** `step1C` also requires a canonical pc and rsp in every successor, which
  Kraken does not check (I-1a). The step1 theorems remove it for programs that pass the stack
  discipline, but need a mapped stack, an address-space margin and a canonical return address,
  which leanVM's preconditions do not imply.
- **xmss_verify and wots_leaf at ae850bda** (784 instructions) are in `S_xmss`, but no layout at
  their ELF addresses is `Encodable` (I-2, `headline_i2`). This does not arise at 3a2085219b.
- **End-to-end limits.** The ae850bda ELF is a stand-in this project linked; the composed start
  states are synthetic; there is no image loader (doc/RESULTS.md, "Limits of the end-to-end
  results").
- **Model scope.** A sequential 64-bit user-mode process: no paging, interrupts or system state,
  signals only in `headline_sig`, no instruction outside the proved sets (no SSE floating point).
  Where Kraken is stricter than the hardware (completeness) is not studied.

## What is trusted

- **The model translation** (ACL2 → Sail → Lean). I-6 to I-9 show it can be wrong; forms where it
  was known to be wrong stayed out of the proved sets until fixed, unless the error cannot change
  the result where Kraken has a step (I-9, I-110: proved while unfixed, DESIGN §10.2) or the pinned
  state rules it out (I-160). The translator and its patch are pinned in `vendor/translator/`, and
  `scripts/regen-model.sh` reproduces the model byte for byte.
- **The hand-written semantics** in `KrakenRefinement/Manual/`, for `headline_extM` only. It is
  tested, not proved: against an independent Python transcription (register forms only), the CPU,
  Kraken and FIPS 180-4 known answers.
- **The statement**: `R`, `Frame`, `step1C`, `runN`, `Canonical` and the idealised process in
  `KrakenRefinement/Statement/`, and `DomMargin` (`Lift/Step1.lean`); for the composed theorems,
  leanVM's statements and prebuilt `.olean` files (doc/RESULTS.md, "Limits of the end-to-end
  results").
- **CPU features.** The model reports every CPUID feature present, so programs using the extended
  sets' BMI1, LZCNT, POPCNT, BMI2, ADX (and for `headline_extM` SSSE3, SSE4.1, SHA, AVX, AVX2,
  AVX512F, AVX512VL) forms are covered only on a CPU with them; `bsr` assumes a zero source leaves
  the destination unchanged. `KrakenRefinement/Features/` proves which features each set needs.
- **The binary.** Claim E's kernel byte equality checks every instruction of `verifyHost` against
  the ELF's bytes, so rustc, the assembler, the linker and Kraken's parser and printer are not
  trusted for those bytes. What stays trusted is the transcription of the ELF into Lean, the image
  loader (not modelled; leanVM's `check-linked-elf.py` stays trusted there, for the absence of
  text relocations), the process-environment idealisation, the data check definitions, the
  composition glue (the `Host` built from the ELF), leanVM's statement (the bullet above), and
  that `scripts/leanvm-elf.sh` runs leanVM's recipe (DESIGN §4.2,
  [doc/evidence/claimE.md](doc/evidence/claimE.md)).
- **Bugs that Kraken and x86isa share** are not caught by the proofs, only by the tests below
  (DESIGN §2.6).
- **The Lean kernel**, including `decide +kernel`. Kraken's interpreters, the encoders and the
  proofs are checked, not trusted.

## Bugs found

Upstream status checked on 2026-12-09; I-110, I-111 and I-160 were filed on 2026-12-11. Write-ups
are in `issues/<n>-…/`, whose numbers are not the I-numbers for I-4 (`issues/3-nopalign-fill/`)
and I-5 (`issues/4-intel-shift-count-offset/`). Details: DESIGN §7.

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
| I-300 | Kraken vs this AMD CPU | a 512-bit EVEX store at address size 32 whose upper half crosses 2^32: Kraken completes, Zen 4 faults (23 vectors); not checked on an Intel AVX-512 CPU | [AeneasVerif/kraken#370](https://github.com/AeneasVerif/kraken/issues/370) (open) |
| I-301 | Kraken (x86-64 and AArch64 parsers) | a literal with a leading zero is read as decimal (`$010` = 10); GNU as and LLVM MC read octal (8); `1_000` and `0o17` are accepted, the assemblers reject them. Fixed upstream after our pin (#217, #354); main still accepts `08`, `09`, `1_000`, `0o17` | dropped, not to be filed `issues/301-kraken-leading-zero-octal/` |

## Testing

The proofs compare Kraken with the model only; tests check both against the CPU. All ran on one
AMD EPYC 9254 (Zen 4) unless a file says otherwise.

- **Three-way lockstep** (`test/lockstep3/`,
  [doc/evidence/lockstep3.md](doc/evidence/lockstep3.md)): Kraken's `step1`, Kraken's interpreters
  and the model over 335,127 Kraken steps, with checkers proved sound against `R`. 0 disagreements.
- **Model and Kraken against the CPU** (`test/hw/`,
  [doc/evidence/hw-model.md](doc/evidence/hw-model.md)): 42,525 one-instruction vectors for the
  leanXMSS forms, and 101,078 for the extension rounds (for almost all of them the model or
  `xstepM` is executed too). Labels: `agree`, `MODEL WRONG` (Kraken and the CPU agree, the model
  differs), `KRAKEN WRONG`, `COMMON-MODE` (Kraken and the model agree, the CPU differs) and
  `other`, plus suite labels for known classes such as `gp-I9`, `I-7` or `kraken-undefined`. Two
  vectors are `COMMON-MODE`, one in the main run and one in `test/hw/t5/`; both are scope
  artefacts (page granularity; a read of a code byte, which is not data memory), so no semantic
  error shared by Kraken and the model was found.
- **Sweep K** (`test/hw/sweep-k/`): Kraken alone against the CPU, 101,623 vectors over 1,177
  instruction shapes (`CENSUS.md`) and 22 printer-artefact shapes. Labels: `agree`,
  `agree-masked` (equal outside Kraken-undefined bits), `agree-fault`, `SOUND-fault` (Kraken
  completes, the CPU faults), `SOUND-diff`, `COMPL-align`, `COMPL-nonmem`, `COMPL-unimpl`. It
  found I-300; every other disagreement is I-130 or an artefact of Kraken's printer
  (`test/hw/sweep-k/SUMMARY.md`).
- **Gate G-parse** (`test/gparse/`, [doc/evidence/gparse.md](doc/evidence/gparse.md)): Kraken's
  AT&T parser against GNU as and LLVM MC on generated and mined text, through `Enc`; the lines
  `Enc` does not encode run on the CPU against Kraken. It found I-301.

## Building and checking

Requires `elan`; Lean v4.36.0 (`lean-toolchain`). Kraken is pinned in `lakefile.toml` to
`scaraven/kraken@f714b538` (AeneasVerif/kraken `main` 5b3a3cbd plus PR #274); lean-sail is vendored
at `e4745c82` (`vendor/lean-sail/PROVENANCE`).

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

The audit fails if a theorem uses an axiom other than the three above (so also on `sorry`), and
otherwise prints `ok` and each theorem's axioms. The model's first build is slow. `compose/` was
built only with the reuse script ([doc/evidence/compose.md](doc/evidence/compose.md) §4).

## Layout

- `KrakenRefinement/`: `Statement/` (the statements), `Encoder/`, `Sim/` (per-instruction proofs
  in batches), `Lift/` (`step1 → step1C`), `Programs/` and `Programs3a20/` (the leanXMSS programs
  at their ELF layouts), `Headline*`, `Ext/` (extended sets, witnesses), `Manual/` (hand-written
  semantics, `xstepM`), `Features/` (CPU-feature bounds).
- `vendor/`: the generated model, the pinned translator, lean-sail, leanVM's programs and ELF data.
- `compose/` (parked composition), `scripts/`, `test/`, `issues/` (bug write-ups), `doc/`.

## Further reading

[doc/DESIGN.md](doc/DESIGN.md) (§0 is an overview for readers who do not read Lean; §8 and §10 hold
every decision; its tables and verbatim Lean are in [doc/REFERENCE.md](doc/REFERENCE.md) under the
same section numbers), [doc/RESULTS.md](doc/RESULTS.md) (each round and stage), `doc/design/EXTEND-*.md`
and [doc/PORT-KRAKEN-MAIN.md](doc/PORT-KRAKEN-MAIN.md) (the record of each extension round and of
the move to upstream Kraken), `doc/evidence/` ([headline.md](doc/evidence/headline.md) first) and
`doc/report/` ([headline](doc/report/headline-report.html),
[extension](doc/report/extension-report.html)).
