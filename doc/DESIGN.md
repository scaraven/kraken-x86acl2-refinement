# Kraken ↔ x86isa refinement: design

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../README.md).

It states the design of the refinement: what the theorem says (§2), the relation `R` (§3), what is
trusted (§4), how the hypotheses are shown satisfiable (§5), how the proofs are built (§6), the
issues found (§7), every decision with its reason and the rejected options (§8), and the design of
the extension rounds and of the port to upstream Kraken (§10). §0 is an overview for readers who
do not read Lean.

**Conventions.** Lookup material (the verbatim Lean of the statements, long tables, measurement
records, the issue write-ups) is in [REFERENCE.md](REFERENCE.md) under the same section numbers; a
line "REFERENCE.md §N" marks each place it left. The Lean in §2.1, §2.2, §3.1 and §3.3 and their
REFERENCE parts is quoted from compiled code (`KrakenRefinement/Statement/` at commit `e3f4c08`,
before the port; `doc/PORT-KRAKEN-MAIN.md` and `doc/evidence/port-statements.md` have the current
text); where this document and the code disagree, the code wins. Other Lean blocks are sketches.
"Verified" means the cited line was read or the cited command run; "inferred" means it was reasoned
about but not checked. The design went through three review rounds (reviews A–D, E–F, G–H, in
`doc/evidence/REVIEW-*.md`); `doc/DEFENCE.md` lists what each round changed. The round-0 and round-1
texts are kept at `doc/evidence/fix-r1/DESIGN-r0.md` and `DESIGN-r1.md`; round 2's text is commit
`a6ffb1c`. A decision taken later than the section that discusses it is folded into that section;
§8.1 lists each change with its date. Two sections are snapshots and say so: §5.1's status table
(the end of the design rounds, commit `e3f4c08`) and §5.6 (design round 1's R and round 2's harness,
run with extension round 3's pinned state).

**Kraken target.** §1–§6 were written when the target was leanVM's fork
`kevaundray/kraken@6930e39c`. Since 2026-12-09 the target is upstream Kraken (decision D-I, §8).
Where a section names a fork API (`addr_determines_offset`, a global `Layout`, total `Labels`,
`straightline`), `doc/PORT-KRAKEN-MAIN.md` gives the upstream API, and its appendices
(`doc/evidence/port-statements.md`) the old and new text of every changed statement; the reasoning
carries over unchanged.

Pinned inputs (Kraken `scaraven/kraken@f714b538` on Lean `v4.36.0`, leanVM's fork `6930e39c`,
leanVM, the x86isa model chain with its sha256 pins, the issues and the corpus): REFERENCE.md §0.

All evidence the document cites is in the repository under `doc/evidence/` (agent reports, review
files, small probe outputs, the axiom audit). Large traces stay out of git and are not cited.

---

## 0. Overview for human reviewers (no Lean needed)

The README has the results in short. This section says what the theorem means and where each
part is argued.

**What Kraken is.** Kraken is a Lean description of what x86-64 instructions do. leanVM uses
it to prove that the machine code rustc produces for its signature verifiers is correct.
Those proofs are only as good as Kraken's description of x86.

**What we prove.** We prove that Kraken is *sound* against a second, independent description
of x86: the ACL2 x86isa model, machine-translated into Lean. In words:

> If Kraken proves that a program reaches a good state, then the x86isa model, running the
> program's machine code from a matching state, also reaches a matching good state. It does
> so in finitely many steps, without faulting, and without touching memory or registers
> that Kraken says are left alone.

"Matching" is a precise relation **R**: the same registers, flags, instruction pointer and
data bytes; the program's machine code in memory; and the processor in a fixed 64-bit user
mode, the one a Linux process runs under on the reference host (§3.3).

**Where each part is.** The proved sets and headline theorems: §6.7 and §10 (`S_xmss` covers
all 1,819 instructions of the eight leanXMSS functions at ae850bda). The canonical-address
condition `step1C`, which the theorem carries because Kraken lets `ret`, `call` and `jmp` reach
non-canonical addresses (I-1a, a Kraken bug) and x86isa faults earlier than hardware on a
non-canonical RSP (I-1b, a model artefact), and the generic lift `headline_step1` that discharges
it without changing leanVM's proofs: §2.5. The issues found: §7. The signal (red-zone) variant:
§3.9. The tests (an executable re-implementation of `R` before any proof, a three-way lockstep
with checkers proved sound against `R`, runs against this machine's CPU): §5.5, §5.6, §6.6 and
`doc/evidence/hw-model.md`. These were runs, not proofs; §5.1 lists which hypotheses are
kernel-proved, which tested and which missing.

**What it does not cover** (§2.6):
- bugs that Kraken and x86isa share; only hardware testing can catch these, and the hardware
  runs found none on their inputs, which is testing evidence, not a proof;
- places where Kraken is too cautious ("fails" or "unknown" where x86 defines the outcome, §2.7);
- instructions outside the proved sets (an explicit hypothesis excludes them);
- Kraken parser errors that map assembly text to the wrong instruction; only the per-binary byte
  check and the encoder-versus-assembler test can see them (§4.3);
- the trusted parts listed in §4: R, the user-mode configuration, the generated model and its
  toolchain, the ELF loader model and the idealised process.

**The chain of trust in one picture.**

```
 Rust ─rustc─► asm text ─┬─ Kraken parser (leanVM ingest) ─► Kraken program p ─ leanVM proof
                         │                                        │            "Eventually …"
                         └─ assembler + linker ─► ELF file F      │ encode p (ours)
                                                     │            ▼
              Claim E (per binary): image(F, bias) ══ bytes encode(p) at the ELF layout
                                    (Lean Bool checker, kernel-checked)
                                                                  │ Claim G: step_sim / refinement
                                                                  ▼
                        generated x86isa model (ACL2 → Python → Sail → Lean): TRUSTED
                                                                  ▼
                                                            Lean kernel: TRUSTED
```

**Claim G** (the theorem, §4.1): for every program `p` in the supported set, x86isa running
`encode(p)` realises Kraken's semantics of `p`; the encoder cannot make it false, because the
theorem checks the encoder's bytes against x86isa. **Claim E** (per binary, §4.2) adds a check
that the shipped ELF holds exactly those bytes. For `verifyHost` (leanVM 3a2085219b) that check
is a kernel byte equality (`verify_check`), so rustc, the assembler, the linker and Kraken's
parser and printer are not trusted for its code bytes. The binary side still trusts the rows of
§4.2's table: above all the transcription of the ELF into Lean and the image loader (not modelled
until milestone M7), and also the process-environment idealisation, the data check definitions,
the composition glue, leanVM's statement, and that `scripts/leanvm-elf.sh` runs leanVM's recipe
(`doc/evidence/claimE.md`, "What stays trusted").

---

## 1. The two semantics as they really are

### 1.1 Kraken: the fork (target) and upstream (reference)

What the theorem relies on (line numbers, the verified call chains and the fork's differences in
detail: REFERENCE.md §1.1):
- **State.** Registers, vector registers, status flags, `df` and a data memory `dmem`. There are
  no control or segment registers, and **code is not in memory**.
- **Programs.** A `Program` is a list of directives. Every `instr` has size at least 1
  (`instrSize_pos`), including the alignment pseudo-instruction `.nopalign`.
- **Fetch.** A pc that is no directive's address gives a **no-op step** (state unchanged). Labels,
  an empty `byteArray` and `word 0` are inert; a non-empty data directive is `False`.
- **Effects** are demonic: `unimplemented`, `gp_unaligned`, `nonmem_load` and `nonmem_store` are
  `False`, and `undefined k` is `∀ v`.
- **Memory.** A load or store succeeds only on bytes in `dmem`, and only stores build a new `dmem`,
  so **`dom dmem` is invariant** and a successful step touches only `dom dmem`. Addresses wrap at
  2^64.
- **Control transfers have no canonicity check** (`jmp`, `call`, `ret`, `push`/`pop`): issue I-1
  (§7).
- **rep** runs all `count` iterations in **one** step.
- **Eventually** is inductive, so it means total correctness.
- **The fork** has no program-indexed `Layout` and no `WellFormedLayout`; its `Labels` is total;
  its `class Host` fixes the `Layout` and `Labels` instances, and `addr_determines_offset` plays the
  role of `WellFormedLayout`.

### 1.2 The generated x86isa model (vendored, post-processed)

**Line numbers** (review F-8). Unless marked *vendor*, model line numbers in this document refer
to the v4.29 checkout `sail-x86-from-acl2/lean/Out`. The vendored copy
(`kraken-refinement/vendor/x86isa/Out`, which the proofs import) is shifted by T1/T2, usually by
1–7 lines. Examples: `SailM` vendor `Defs.lean:358` (v4.29 :351); RET fault vendor
`Subroutine.lean:206`, CALL `:123`; jump checks vendor `JumpAndLoop.lean:103, 232, 375`;
`add_to_sptr` vendor `DecodingAndSpecUtils.lean:150-158`; the catch vendor `Main.lean:107`. The
`Statement/` files cite vendor lines only.

What the theorem relies on (line numbers and call paths: REFERENCE.md §1.2):
- The post-processed model is **generic over the choice source** (`[SailChoice]`, T2).
- **Errors are exceptions** (`x86_model_error`, `x86_fault`, a read of an absent byte or
  register, `assert`, `Exit`, SYSCALL), and nothing reachable from the step catches them, so
  **`.ok` means success**: no fault, no model error, no stub, and every byte read was loaded. A
  model store never fails.
- **The step** `x86_fetch_decode_execute` is a no-op if `ms` or `fault` is set; otherwise it
  fetches byte by byte and dispatches through `one_byte_opcode_execute` (381,796 term nodes).
- **Instruction and stack pointer** (canonicity). `add_to_iptr` and `add_to_sptr` model-error on a
  non-canonical next RIP or new RSP (for RSP this is **stricter than hardware**, §7 I-1); RET,
  indirect CALL and jumps fault on a non-canonical target.
- **Memory keying.** In app-view the key of byte `a + offset` is **`(a + offset) mod 2^48`**.
- **Undefined values** are drawn from the choice source (`undefined_nat`).
- **rep** with a count `c` takes **`c + 1` steps**.
- 77 modules in `Out/` plus the root `Out.lean`.

---

## 2. The theorem (fork-shaped)

### 2.1 Vocabulary (compiled)

**Source of truth: `kraken-refinement/KrakenRefinement/Statement/` (commit `e3f4c08`).** It builds
under `lake build` (195 jobs) with no `sorry`, and every theorem in `Statement/` depends only on the
standard axioms. The round-3 audit (`doc/evidence/stmt-work/AxiomsAll.lean`, output
`axioms-all.out`) walks every theorem constant declared in a `KrakenRefinement.Statement.*` module:
209 constants, including the 50 declared theorems, private helpers and compiler-generated equation
lemmas. None uses an axiom outside the standard three. (Round 2's "35 theorems" was the public list
in `axioms.out`.) The Lean of §2.1, §2.2, §3.1 and §3.3 (most of it in their REFERENCE.md parts) is
quoted verbatim from that code. Where this document and the code disagree, the code wins. The other
Lean blocks (§4.3, and the §3.8 sketch in REFERENCE.md) are sketches, not compiled. Every change the
compiler forced on the round-1 sketches is listed in `doc/evidence/STATEMENT-DRAFT.md` §"Every
place". The main ones:
- `R.regs` was ill-typed; it is now `gprGet?`, one clause per GPR (E-6);
- the encoder is an explicit parameter `E : Encoder` (§4.3; the headlines use the verified
  `Enc.enc`);
- `Encodable` includes the length check, and `ProgIn` excludes `PopToRsp` (§2.5);
- `userInit` is a dependent function `userInitVal`, with no hash map in the specification;
- `UserMode64` dropped `∀ r, r ∈ σ.regs`, because the other clauses cover every register;
- `RTotalStatement` gained `CodeConsistent` (E-5) and `Nonempty SailChoice.src.α` (new: an empty
  choice-state type admits no model state at all).

The definitions (verbatim: REFERENCE.md §2.1):
- `XState`; `xstep σ`, one successful call of `x86_fetch_decode_execute` (never `x86_run_halt`,
  the only catcher of exceptions); `runN n`, `n` successful steps;
- `memKey a = a mod 2^48`; `Canonical a` (bits 63..47 equal); `rspOf`;
- `CanonSucc s'` (canonical pc and rsp, D-A (a)) and `step1C`, Kraken's `step1` with `CanonSucc`
  added to the postcondition;
- `SameDom s s'` (the same `dmem` domain);
- `PopToRsp` (a `pop` into `rsp`, excluded from every statement, §2.5) and `ProgIn S p` (every
  instruction of `p` is in `S` and is not `PopToRsp`).

### 2.2 Main statements, parametric in the instruction set (compiled)

`KrakenRefinement/Statement/Main.lean`. The statements are `Prop`-valued definitions:

```lean
/-- PROVISIONAL until frozen after the pilot (D-D): Kraken's step is sound for `S`. -/
def StepSimFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (Q : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → step1C s Q →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
```

The other statements (`RDeterminesStatement`, `Step1ConjStatement`, `RTotalStatement`, §3.7) and
the table of theorems proved about them, with files: REFERENCE.md §2.2.

`RTotalStatement` is proved (`rTotal`, stage D0). `StepSimFor` is proved for every set the
headline theorems name (`stepSim_xmss` for `S_xmss`, §6.6; the extension sets, §10), through the
per-instruction `InstrSimFor` (stage G, §6.6).

The round-0 plan made the final target `StepSimFor SupportedTarget`, one decidable enumeration
of encoding forms (§3.8). As built, the statements stay parametric in `S` (D-D) and each proved
set is a disjunction of per-batch predicates; program-level results use any `S` already proved.

**Why `SameDom` is in the conclusion** (fixes review A-2). Without it, `refinement` does not
follow from `step_sim`: composing `Frame` across two steps needs `dom s₁ = dom s`. It also
makes the uniqueness of `s'` a corollary of `rDetermines` rather than prose. It is cheap,
because it is proved per family anyway, and Kraken really has it (§1.1).

**Why `∀ [SailChoice]`.** R leaves `choiceState` free, and the statement quantifies over
every choice source. Kraken's `undefined` is demonic (`∀ v`). So a Kraken value fixed where
x86isa leaves it undefined is caught, and so is a Kraken value fixed for every choice except
one. Round 0's `univChoice` proposal is **dropped**: the T2 post-processing already makes the
model class-generic (review D-9).

**Composition with leanVM.** `verify_correct` (`NativeRustcX64/Xmss.lean:136-177`) is stated
under `[Host]`, with conclusion `Eventually (step1 Host.exe) …`. Our statement uses the same
`[Host]`. Under D-A (a) it needs `Eventually step1C …`, which is an extra leanVM obligation
(§2.5); stage LIFT discharges it generically for programs that pass `stackCheck`.

### 2.3 Hypotheses, one by one

| Hypothesis | Why it is needed | What breaks without it |
|---|---|---|
| `[Host]` | It fixes the layout and labels that `step1` uses, and `addr_determines_offset` makes one instruction sit at one address. | A layout with an instruction of size `2^64` would run two directives in one Kraken step. |
| `ProgIn S Host.prog` | Restricts to the instructions proved, and always excludes `PopToRsp` (§2.5). Exclusions are hypotheses, never `sorry`. | PSHUFB: Kraken defines it, and x86isa model-errors (REGEN item 18; since round 4 stage U1 the three-byte maps are translated and PSHUFB is "Opcode Unimplemented", because ACL2 x86isa has no PSHUFB; it is proved over `xstepM` only, by hand-written semantics, `headline_extM`). |
| `Encodable E hints` (`E` the encoder, a parameter; the headlines use the verified `Enc.enc`) | Every instruction encodes to exactly `instrSize k` bytes at its address, and every address from the first byte to one past the last is canonical (`CodeFits`, §3.1). | R's code clause would have no bytes to name. Code ending at `0x7FFF_FFFF_FFFF` fails in `add_to_iptr`. |
| `R hints s σ` | The relation (§3). | — |
| `step1C s Q`, `Eventually step1C post s` | What Kraken proved, plus `CanonSucc` (D-A (a)). | Without `CanonSucc` the statement is **false**: see §2.5. |

### 2.4 Why `∃ n`; why refinement and not bisimulation

There are three cases for `n`:
- `n = 0` for Kraken no-op steps.
- `n = c + 1` for `rep` with count `c` (§1.2).
- `n = number of NOP instructions` for `.nopalign` padding, or `n = 1` from 88 bytes on, where
  GNU `as` emits one `jmp` over the rest (`alignPad`, §4.3).

`rDetermines` together with `SameDom` makes `s'` unique, so the existential cannot pick a
convenient state. `Eventually` is inductive, so `n` is finite: x86isa terminates.

**Refinement, not bisimulation.** Kraken is partial and demonic and keeps code out of memory.
x86isa is total on its slice and deterministic given the choice state. A bisimulation would
need Kraken to be complete, which is the progress/precision work (§2.7).

### 2.5 The canonical-successor gap (reviews A-1, C-1): decision D-A

Kraken never checks canonicity on a new pc or rsp (§1.1), while x86isa faults (§1.2). Here is
a counterexample against the round-0 statement:
- pc is at a `ret`, rsp = `0x1000`, and dmem holds the 8 bytes of `0x0000_8000_0000_0000` there.
- `step1 s (· = s')` holds, with `s'.pc = 0x8000_0000_0000`.
- x86isa raises #GP.
- No `n` works.

`ret` or `pop` at rsp = `0x7FFF_FFFF_FFF8` fails the same way in `add_to_sptr`. `Supported`
cannot exclude these cases, because the failure depends on data, not on the instruction.

| Option | What | Cost | Consequence |
|---|---|---|---|
| (a) Side condition `CanonSucc` | Theorem over `step1C` (§2.1). | Measured on leanVM's proofs at 3a2085219b (stage COMPOSE, `doc/evidence/compose.md`): no line of leanVM's proofs changed. The generic lift `eventually_step1C_of_step1` (stage LIFT, `doc/evidence/lift.md`) needs no per-function invariant; what is left are the hypotheses of `headline_step1`: `ProgIn` and `Encodable` as before, a kernel-decided `stackCheck` per program (it passes on the six ae850bda programs and on `verifyHost`), a start state with `rsp` within 4 KiB of mapped memory (`StackNear`; it follows from leanVM's `StackOk`) and an address-space margin (`DomMargin`), and a postcondition with a canonical pc and rsp (a canonical return address). `DomMargin` and the canonical return address are not implied by leanVM's preconditions; they stay hypotheses of the composed theorems, shown satisfiable on synthetic start states. | Sound and honest. The obligation is visible. It does not fix Kraken. |
| (b) Weaker conclusion | Disjunction: "R-related good state, or x86isa raised a canonicity fault at a transfer or stack update". | None for leanVM. | Weak. It lets every leanVM result say "or it faulted". **Rejected.** |
| (c) Fix Kraken | Kraken makes non-canonical targets `False`/`unimplemented`; the theorem is stated against the fixed revision with plain `step1`. | A Kraken change, plus the same canonicity facts in leanVM. If the old `step1` stays available next to the fixed one, the same lift applies and the cost equals (a)'s; if it is replaced in place, the facts go inside leanVM's existing proofs (*inferred*). | The principled fix. Kraken becomes sound here. Timing depends on others. |

**Decision: (a), in force; (c) left to Kraken.** (a) is sound whatever the cost, and the statements
in `Statement/` use it. I-1a is reported to Kraken (AeneasVerif/kraken#301; a fix for indirect
targets and `ret` is proposed in #313), so that (c) can follow. The choice between (a) and (c)
does not rest on cost, because the same canonicity facts are needed either way; it rests on
timing and on who owns the fix. (Round 1 recommended (c) as the end state; round 2 switched to (a)
on a cost argument that round 3 withdrew.) `CanonSucc` asks for a canonical pc and rsp in *every*
successor. That is stronger than strictly needed (`mov rsp, X` with a non-canonical X does not
fault on x86), but it costs nothing for real programs and is easy to discharge. The precise
variant (rsp only after push, pop, call and ret) is the alternative if leanVM objects.

**Which half is whose (hardware test, §7 I-1).** `CanonSucc` has two conjuncts with different
standing. *Canonical pc* covers a real Kraken over-approximation: hardware raises #GP at a
near branch to a non-canonical target, and Kraken steps. *Canonical rsp* covers only an x86isa
over-strictness: hardware leaves a non-canonical RSP alone until the next stack access, and
Kraken then fails too, because a non-canonical address is never in a canonical `dmem`. The rsp
conjunct, and the `pop %rsp` exclusion below, are therefore **artefacts of the reference model**,
not of Kraken. They stay because the theorem is stated against x86isa. Removing them would need
a TCB edit to the model's `add_to_sptr` (check canonicity at the access, not at the update),
which is not proposed. Option (c) fixes only the pc half: the Kraken report asks for a canonicity
check on branch targets, not on RSP updates.

**Residual: `pop %rsp` (review E A-1; an x86isa artefact, see above).** `CanonSucc` looks at the
*final* rsp. The model checks the *intermediate* rsp + 8 in `add_to_sptr` (vendor
`DecodingAndSpecUtils.lean:150-158`), and for `pop %rsp` the final rsp is the popped value (fork
`Semantics-fork.lean:640-644`). With rsp = `0x0000_7FFF_FFFF_FFF8` and `0x1000` stored there,
`step1C` holds and the model throws. **Confirmed on both sides:** in Lean, `popRsp_step1C` proves
`step1C` for exactly this state, and `popRsp_intermediate_not_canonical` shows that rsp + 8 is not
canonical (`Witness.lean:227, 244`). The model run (`doc/evidence/stmt-work/XPopRsp.out`, round-0
harness state) gives `:NON-CANONICAL-STACK-ADDRESS`, with `pop %rsp` from rsp = 0x1000 as the
passing control. **Decision (STATEMENT-DRAFT): exclude the form, not change `CanonSucc`.**
`PopToRsp` (any `pop` whose destination has base `rsp`, every width) is excluded inside `ProgIn`,
so it applies for every `S` (§2.1). The precise alternative needs the pre-state
(`Canonical (rsp + w)`), which a successor-only `CanonSucc` cannot express, and it would add a
data-dependent obligation to every leanVM step for a form rustc does not emit. More generally,
*`CanonSucc` suffices for form F* is a per-form obligation, checked when F enters a proved set.

**How the cost was resolved** (reviews E-2, G-1, H-3, H-11; the estimates before stage LIFT and
the lemmas that led to it: REFERENCE.md §2.5). `step1C` is a different transition relation from
Kraken's `step1`, and leanVM has about 300 `Eventually (step1 …)` statements. Before stage LIFT
the route was a per-function invariant, and its cost was estimated, not measured. Stage LIFT came
in below the lower bound of that estimate: `eventually_step1C_of_step1` builds the invariant once,
generically, for every program that passes `stackCheck`, so leanVM owes only the hypotheses of
`headline_step1` listed in option (a); stage COMPOSE then composed leanVM's own proofs at
3a2085219b with `headline_990_ret` (`doc/evidence/compose.md`). Nothing is composed for ae850bda.

### 2.6 What it catches and misses

| Kraken defect | Example | Caught? |
|---|---|---|
| Wrong result value | `shr` CF from the wrong bit | **Yes** (R fails) |
| Kraken succeeds where x86isa faults | `div` by zero returns a value | **Yes** (`runN = none`), except canonicity, which D-A turns into a hypothesis plus issue I-1 |
| Kraken fixes a value x86isa leaves undefined | AF after `and` | **Yes** (`∀ [SailChoice]`) |
| Missing side-effect write | x86 writes 8 bytes, Kraken writes 4 | **Yes**, through `Frame` |
| Kraken too cautious | `unimplemented` on a legal case | No (progress/precision) |
| Shared bug with x86isa or the translator | both misread the SDM | No (hardware testing, gate GT-hw; partly run since stage HW, `doc/evidence/hw-model.md`, no shared bug on its inputs) |
| Kraken parser/printer maps text to the wrong AST | AT&T operand order in `sub`/`cmp`/`shld`; `imul` destination; `$010` read as ten where the assemblers read eight (I-301) | **Never by step_sim**: the AST semantics and the encoder agree. Caught only by the per-binary byte check (Claim E), the encoder differential test (§4.3, gate G-enc) and the text differential (§4.3, gate G-parse, which found I-301) |
| Kraken omits an SSE alignment check | `movaps` from an unaligned address succeeds in Kraken | **No.** x86isa checks alignment only under AC (CR0.AM ∧ rflags.AC ∧ CPL 3), and R pins AC = 0, so the model does not fault either. Only GT-hw catches it. The corpus is built with SSE off, so leanVM's programs are not affected (§3.2). |
| Kraken matches a feature the target CPU lacks | `rep bsf` read as TZCNT | **No**, because `feature_flag_fn = 1` (§4.4). Handled by keeping such forms out of `S_xmss`. The extension sets contain `tzcnt`, `lzcnt`, `popcnt`, BMI2 and ADX forms: for those sets it is a stated assumption that the CPU has BMI1, LZCNT, POPCNT, BMI2 and ADX (§3.8, §10.3) |
| Out-of-slice instruction | PSHUFB | No (excluded by `ProgIn S`) |
| Kraken runs a VEX/EVEX form the OS has not enabled | AVX with CR4.OSXSAVE = 0 or XCR0[2] = 0 | **No.** `R` pins CR4.OSXSAVE = 1 and XCR0 = 0x2E7 (round 4 stage S, §3.3), and the model omits this #UD anyway (I-160); `faultM` models it for the manual cells. A host with another XCR0 is another instance |
| Errors in R, `UserMode64`, the loader model | — | No (TCB, §4) |
| Kraken skips bytes the CPU executes | `.align 16, 0` (I-4) | **Yes**: `step_sim` is refuted for `.align 16, 0` given the executed model run (`not_stepSim_of_run`, conditional on two `#eval` facts, §7 I-4), so such forms are excluded: no proved set admits them (`NopAlignFill`, §4.3, names them; no statement uses it) |
| Kraken code relies on memory below the red zone | live data at `rsp-200` across an instruction (Kraken #92) | **No** by `RefinementFor` (no signals); **yes** by `RefinementSigFor W` for `W ≥ 65` at that offset, as a Kraken-side obligation (`step1H W`, §3.9) |

### 2.7 Future work: progress and precision

Sketches only:
- **Progress:** `R s σ → xstep σ = some σ' → step1 Host.exe s (fun _ => True)`, i.e. Kraken has
  no failing branch where the model steps. (Round 1 wrote `¬ step1 … (fun _ => False)`, which is
  true of every state and so said nothing; review E-6.)
- **Precision:** for each Kraken `undefined`, x86isa also consults the choice source.

Not attempted before `refinement` exists.

---

## 3. The relation R, clause by clause

### 3.1 Definitions (compiled)

`R E hints s σ` has seven clauses (verbatim, with the encoder interface and the register helpers:
REFERENCE.md §3.1):
- `regs`: the 16 GPRs and the 32 vector registers agree (`RegsAgree`, through `gprGet?` and
  `zmmVec`);
- `flags`: rflags bits 0, 2, 4, 6, 7, 11 are Kraken's status flags and bit 10 is `df`
  (`FlagsAgree`);
- `pc`: rip is Kraken's pc, and it is canonical (`PcAgree`);
- `dmem`: every data byte is at a canonical address and sits at its app-view key; the model may own
  more memory (`MemAgree`);
- `code`: the model memory holds every instruction byte of `encode(p)` at its key (`CodeAt`);
- `disj`: code bytes are outside `dmem` (`CodeDisjoint`);
- `mode`: `UserMode64` (§3.3).

The encoder is a parameter `E : Encoder` (`encode : Labels → EncCtx Hint → Instr → Option (List
UInt8)`, §4.3). `Encodable E hints` says every instruction encodes to exactly its layout size and
every address from its first byte to one past its last is canonical (`CodeFits`);
`CodeConsistent` says two code bytes at one address agree. `Frame s σ σ'` says a model run changes
only memory at keys of `dmem`, the tracked registers (the GPRs, rip, rflags, zmms) and the tracked
rflags bits (`flagMask`).

`Frame` leaves `choiceState`, `cycleCount` and `sailOutput` free. It also leaves out msrs
other than EFER (`msrs` is one register, so it is kept whole; if an instruction ever writes
an MSR, `Frame` fails, which is intended). Round 0 described `Frame` two different ways; this
single definition replaces both (A-5).

### 3.2 Clauses: justification, and what fails if a clause is dropped

- **regs, zmms.** Kraken observes these. If the clause is dropped, a wrong `add` result goes
  unnoticed and `rDetermines` fails. `get? = some` also asserts that the register is present.
- **flags.** These are exactly Kraken's status flags plus df. If AF were dropped, a wrong AF
  would be missed.
- **pc.** It must be canonical, because `write_rip` sign-extends. A pc outside the code, or in
  the middle of an instruction, is a Kraken no-op handled by `n = 0`. No "pc in code" clause is
  needed. Such a clause would in fact be false after the final `ret`.
- **dmem.** `memKey` is injective on canonical addresses. Without canonicity, `0x1000` and
  `0xFFFF_0000_0000_1000` would collide.
- **Wrap at 2^64.** Both sides agree on canonical bytes, for example keys `…FFFE, …FFFF, 0, 1`.
  Reviewer C and I verified this by reading the full path `ea_to_la → rml → rb` (§1.2). The
  M2 lemma is proved along that path.
- **code, disj** (accepted choice 2). Code is immutable on both sides, because Kraken stores
  only into `dom dmem`. Scope: `.instr` directives only. Data directives, and leanVM's trap
  entries (`.byteArray #[0x0f,0x0b]`, `RustcIngest/X64.lean:32-33`), are not in `CodeAt`.
  Reaching a trap is `False` in Kraken.
- **Alignment** (corrected in round 2; review C-10). Round 1's inference was wrong. In the model
  the only alignment check on `movaps`/`movdqa` is the #AC-gated one: `MoveSse.lean:288-290`
  passes `inst_ac? := true`, and `check_alignment? ← inst_ac? && alignment_checking_enabled_p`
  (vendor `DecodingAndSpecUtils.lean:548`), where that predicate is CR0.AM ∧ rflags.AC ∧ CPL 3
  (`:508-518`). `:UNALIGNED-LINEAR-ADDRESS` is raised only then (`TopLevelMemory.lean:85, 103,
  125`). R pins AC = 0, so under R the model never faults on an unaligned aligned-SSE access,
  while hardware raises #GP regardless of AC. Soundness is unaffected, because Kraken is the
  stricter side (`gp_unaligned` is `False`). But a Kraken aligned-move form *without*
  `checkAlign` would pass step_sim and lockstep. This is listed in §2.6 as missed and in §4.4 as
  model-stronger-than-hardware, and GT-hw includes unaligned operands for every aligned-move
  form. AC cannot be pinned to 1 instead: with AM = 1 and CPL 3, every unaligned ordinary access
  would then model-error. The corpus is built with SSE off, so this does not touch leanVM's
  programs. **Confirmed by execution** in SATISFIABILITY-2 (§5.6, finding 4).
- **GOT slots** (fork `ConstExpr.gotSlot`, `Labels.gotSlot`, supplied by `Host`). TOOLCHAIN.md says
  "R needs a GOT clause". For **soundness** it does not. The slot *address* is a constant that
  both `step1` and `encode` take from the same `Labels` instance: the encoder emits
  `disp32 = gotSlot l − next`, and `Encodable` fails if that does not fit. The slot *contents*
  are loaded from `dmem` on the Kraken side and from `σ.mem` on the model side, and the `dmem`
  clause relates them. A wrong slot value makes both sides jump to the same wrong place. For
  **non-vacuity and Claim E**, however, the slots must be in `dmem` with the callee's label
  address, as leanVM's `GotAt` assumes (`formal/elf/Elf/X64/Spec/Got.lean:22`, per CORPUS).
  Guard G2 and the data check (§4.5) contain exactly that. There are 46 GOT references in the
  signatures and about 200 in the verifier (CORPUS §3.4).
- **Data directives** (accepted choice 3) are unconstrained by R. Rodata reaches R only
  through `dmem`. leanVM places it there through `Xmss.rc_data`
  (leanVM's `NativeRustcX64/Rodata.lean`) and the `GotAt` facts (leanVM's
  `Elf/X64/Got.lean`).

### 3.3 `UserMode64` and `userInit` (reviews C-4, C-9)

`userInit` is a literal register file, independent of any choice source. These are proposed
values; milestone M2 tests them (§5) by checking that `x86_operation_mode` returns `Mode_64bit`
and that every form in `S` runs. **Tested by SATISFIABILITY-2** (§5.6), for the round-3 pin
(CR4 = `0x620`, XCR0 = 0; those runs predate round 4 stage S and were not repeated with the
current pin; `lake build Lockstep3`, whose `buildσ` uses the current `userState`, is part of the
gate):
- R(s₀, σ₀) held in all 533 runs, and the pin held at every step;
- at σ₀, under all three sources, `n64_bit_modep = true`, CPL = 3, and alignment checking is off.

The CS attribute word is load-bearing. The model keeps L at bit 9 of its attribute word
(`Structures.lean:496-497`), not at the descriptor's bit 21/53. A hand-written 0x209B gives
compatibility mode and `:SEGMENT-LIMIT-FAIL` on the first fetch. The value built with the
generated updaters is **0x2FA** (`csAttr_eq`, proved), and it works. M2 adds the lemma
`n64_bit_modep (userState c) = true`. The issue-1 model runs still used the round-0 state.

The pin (register by register with its reason, and the compiled `csAttr`, `userInitVal`, `Pinned`
and `UserMode64`: REFERENCE.md §3.3): app view; CR0 = `0x8005_0033`; CR4 = `0x0004_0620` (PAE,
OSFXSR, OSXMMEXCPT, OSXSAVE; it was `0x620` until round 4 stage S); XCR0 (`ctrs[16]`) = `0x2E7`,
what `xgetbv` returns to a Linux user process on the reference host (AMD EPYC 9254;
`test/hw/r4-S/run.out`; it was 0), so a host whose kernel enables other state components is a
**different instance** that the theorems do not speak about; the other `ctrs` 0; EFER = `0xD01`;
CS selector `0x33`, so **CPL 3**, with a 64-bit CS; rflags `0x202`; every Boolean control
register pinned. `UserMode64` pins every register `R` does not track to `userInitVal`, except
`msrs` (only EFER is pinned) and the segment bases (only ES, CS, SS and DS, to 0; FS/GS free,
§3.4), and pins rflags bits 1, 8 (TF) and 18 (AC).

`UserInit.lean` builds the state `userState c` from `userInitVal` by a fold of inserts and proves
`userMode64_userState c : UserMode64 (userState c)` through the closed-form lemma `get?_regsOf`,
proved once by induction. **Kernel evaluation of the register map does not work at all.**
`userInitRegs.get? .app_view = some true` by `decide +kernel` or `rfl` gets *stuck* (it is not
slow), so witnesses must go through closed-form lemmas (§5.2). `csAttr_eq : csAttr = 0x2FA`.

- **Why pin control state exactly.** Pinning bit by bit risks missing a dependency (CR0.EM,
  CR0.TS, CR4.OSXSAVE, CS.D/L). An exact pin is one constant, and it is satisfiable by
  construction. Round 0 said "built as in `Smoke.lean`". That was ill-defined under a generic
  choice source, because `sail_model_init` draws from it, and it ran at CPL 0. Both problems
  are fixed here.
- **Risk.** CPL 3 might enable checks that CPL 0 skipped. The lockstep test covers this.
  `UserMode64` is still not the state of a real Linux process, whose CR4 has more bits; see
  Claim E's TCB (§4.2).
- **The control bits Linux sets, and who reads them (round 4 stage S).** On the paths of the
  proved forms the model reads CR0.TS, CR0.EM, CR4.OSFXSR (`chk_exc_fn`) and CR0.AM
  (`alignment_checking_enabled_p`), and no other `ctrs` reader; this rests on a regex census of
  every `ctrs` read (`test/hw/r4-S/ctrs_census.out`) and on execution
  (`test/hw/r4-S/PinCheck.lean`), not on a theorem. The hand-written semantics (`faultM`) also
  reads CR4.OSXSAVE and XCR0. The pin has the Linux values of all of these. Bits the model reads
  only off the proved paths are left 0, among them UMIP, FSGSBASE, SMEP and SMAP, which Linux sets
  on this host; a user process cannot read CR4, so these values would be inferred,
  not measured, and none of them changes a step of a proved form. One consequence: the pin has
  XCR0.PKRU = 1 with CR4.PKE = 0, a combination Linux never runs with; nothing on a proved path
  reads either bit. `Model.XsavePin` proves that the two `ctrs`-reading functions have the same
  outcome under the round-3 pin and this one. Every reader, bit by bit: REFERENCE.md §3.3.
- **Preservation.** A general "every `.ok` step preserves `UserMode64`" is false, because POPF
  sets TF and AC (`Out/PushAndPop.lean:285`). Preservation is therefore proved inside
  `step_sim` for `S` only. Kraken has no `popf`.

### 3.4 Free state

R leaves these free:
- `choiceState`, `cycleCount`, `sailOutput`;
- FS/GS bases (`seg_hidden_bases[4..5]`);
- msrs other than EFER;
- rflags bits outside `flagMask ∪ {1, 8, 18}`.

FS/GS can be free because Kraken's `AddrExpr` has no segment field (`Syntax.lean:134-138`), so
no FS/GS override is ever encoded.

### 3.5 The accepted choices and their risks

| Choice | Risk | Mitigation |
|---|---|---|
| Pointwise memory | The decoder may read bytes past the instruction, which must be loaded. | Lockstep tests use a σ that loads only what R names. |
| Code/data disjoint | Excludes reading `.text` as data. | rustc puts tables in `.rodata`. CORPUS §3.4 found no self-modifying code and no reads of `.text`. Jump tables and vtables are in rodata or data, and they need layout-dependent words in `dmem`. SATISFIABILITY (§5.5) kept code and data disjoint with rodata in `dmem`. |
| Data directives unconstrained | Claim E needs a data check. | §4.5 |
| FS/GS and MSRs (except EFER) free | RDMSR, FS-relative code. | Not encodable. `Frame` keeps msrs. |
| Only bits 1, TF, AC pinned in rflags | IOPL/IF instructions. | Not in Kraken. |

### 3.6 Stack, external calls, initial state, extra end-to-end hypotheses (review A-7)

- `memcpy`/`memset` are defined in the program (`rustc/mem.rs`) and checked `STB_LOCAL`. A
  label that does not resolve in the fork gives `-1` on both sides.
- **Extra hypotheses** that end-to-end composition with `verify_correct` adds, beyond leanVM's
  own hypotheses (`StackOk`, `BytesAt`, `ReadOnlyBuf`, `GotSlotsOk`; `Xmss.lean:154-169`, none
  of which bound addresses):
  1. every dmem address is canonical;
  2. code is disjoint from dmem;
  3. the stack region does not end at `2^47`;
  4. `retAddr` is canonical;
  5. the `Eventually step1C` obligation (D-A).

  Guard G2 (§5.1) witnesses hypotheses 1–4. Hypothesis 5 has its own early guard, G4a (M3), and
  the full guard G4 (M7) (round 1 wrongly said G2 covers all five; review E-2).

### 3.7 `RTotalStatement` and the projection lemma

- `RTotalStatement` (§2.2; proved for every encoder, `rTotal` in `Statement/RTotal.lean`,
  doc/evidence/start.md) builds σ from `userInitVal` plus the R-named values. Compared with round 1
  it has two more hypotheses:
  - `CodeConsistent E hints` (review E-5): code bytes agree wherever two instructions share an
    address. That can only fail when the layout wraps at 2^64 (a large `.word` directive can make
    it wrap while all start addresses stay distinct). Its Bool form, `codeNoOverlap` (total code
    size < 2^64 suffices), joins the G1 checks.
  - `Nonempty SailChoice.src.α` (found by STATEMENT-DRAFT): a choice source may have an empty
    state type, and then no model state exists. `StepSimFor` is unaffected (vacuous for such a
    source). Every real choice source, including the trivial one, is inhabited.
- For Claim E the direction is reversed: from a loaded image σ₀ and leanVM's precondition
  domain, project to `s`. This is lemma `R_of_project` (guard G3, §5).

### 3.8 `SupportedTarget`

**As built.** `SupportedTarget`, `formOf`, `targetForms` and `Supported.lean` below are the
round-0 plan; they were not built. The proved sets (`S_xmss`, `S_xmss3a20`, `S_ext`, `S_extX`,
`S_extM`) are disjunctions of per-batch predicates over `Instr` (§6.6, §10), and the exclusions
listed below are enforced by those predicates (and by guard theorems such as
`not_extX_upstream_ops`) in the same way. `NopAlignFill` exists (`Statement/Align.lean`) but no
statement names it; the proved sets admit `.nopalign` only without a fill byte (`S_nopAlign`:
`.nopalign a none`, `Sim/Forms/NopAlign/Form.lean`).

The round-0 sketch of `Form`, `formOf` and `SupportedTarget`, and its plan for `targetForms`:
REFERENCE.md §3.8.

**Explicit exclusions** (round 2), because the general theorem quantifies over every `Instr`:
- **Address size.** Every fork instruction carries `address_size` (`Instr.regular address_size
  operation_size …`, fork `Syntax-fork.lean:291-293`), and the semantics computes effective
  addresses and string pointers in that width (`Semantics-fork.lean:481-489`, zero-extended at
  `:496`). So 0x67-prefixed forms *are* representable, and round 1's DEFENCE claim that they are
  not was wrong (reviews E-4, F-5). The compiled `ProgIn` does **not** exclude them (it follows
  settled decision 5); W8/W16 address sizes have no 64-bit encoding and fail `Encodable`. Round 3
  of the design narrowed `S` to W64, because the corpus contains none (`grep -cE
  'addr32|\(%e[a-z]{2}\)|\(%r[0-9]+d\)'` gives 0 on the verifier and signatures asm), and
  `S_xmss` has none. The extension re-opened the question and included address size 32 (D-H,
  §8): the encoder already had the 0x67 path, and repString's W32 count-0 `undefined` case is
  harmless under ∀.
- **`.nopalign a (some p)` with `p ≠ 0x90`** (fork `Syntax-fork.lean:252`): excluded. Every proved
  set admits `.nopalign` only without a fill byte ("As built" above); `NopAlignFill`
  (`Statement/Align.lean`) names the excluded forms, but no statement uses it. Earlier rounds called
  `p` a max-skip bound. It is the `.align` **fill byte**: Kraken prints `.align a, p` (fork
  `PrintATT.lean:133-134`), and GNU `as` then fills the gap with `p` repeated, which the CPU
  executes while Kraken steps over it (I-4). `.nopalign a none` and `.nopalign a (some 0x90)` are
  padded with NOPs; the design kept both in scope, but only `.nopalign a none` is in a proved set
  (§4.3). The corpus has no fill byte in code: ingest maps `.p2align k` to `.align 2^k`
  (`RustcIngest/X64.lean:28-31`); the two `.p2align 3, 0x0` in the signatures file are in `.rodata`
  (I-4).
- **`pop %rsp`**: excluded (§2.5).
- **`rep bsf` / TZCNT** (verifier only): kept out until Kraken's `rep bsf` is the intersection of
  BSF and TZCNT, i.e. `undefined` wherever they differ (zero source; CF/ZF). Reason: the model
  runs TZCNT (`feature_flag_fn = 1`), a baseline x86-64 CPU runs BSF, and a Kraken that matched
  TZCNT would pass Claim G and be wrong on a `target-cpu=x86-64` machine (review F-6). The
  alternative, a BMI1 assumption in Claim E, is not recommended. The exclusion holds for
  `S_xmss`, where it narrows scope only. The extension sets instead assume the features (§10.3;
  round 2 stage S1): `S_ext`/`S_extX` contain `tzcnt`, `lzcnt` and `popcnt` (18 cells) and the
  BMI2 forms `shlx`/`sarx`/`shrx`/`rorx` (8 cells), proved against the model, which runs them
  unconditionally, and `adcx`/`adox` ("ADX" below). A theorem about a program using these forms
  carries the assumption that the CPU has BMI1, LZCNT, POPCNT, BMI2 and ADX. Without BMI1/LZCNT
  the `tzcnt`/`lzcnt` bytes run silently as `bsf`/`bsr`; without POPCNT/BMI2/ADX the other forms
  raise #UD. The 6 `bsr` cells of S1 need no feature but carry the named idealisation below
  (`doc/design/EXTEND-2.md`, "Stage S1 as landed"). Whether to keep these
  assumptions or take the forms out of the extension sets is open (§10.3); "Proved feature
  bounds" below makes them checkable per set.

**Named idealisation: `bsr` (and `bsf`) with a zero source at 32 bits.** When the source is 0,
Kraken (`.bsr` in `Kraken/X64/Semantics.lean`: `if zf then s else s.setReg dst …`) and the model
(`x86_bsr`, `vendor/x86isa/Out/Bit.lean:489`: no register write when the source is 0) both leave
the whole 64-bit destination unchanged, also for `bsr r32`. AMD documents the destination as
unchanged, and this machine's AMD EPYC 9254 agrees: CPU, Kraken and the model agree on the three
vectors `bsr32_zero_*` of `test/hw/s1/`, two of which start with the upper half of the
destination set (the third uses one zero register as source and destination). Intel's SDM says
the destination is undefined, and the Linux kernel (`arch/x86/include/asm/bitops.h`) records an
Intel architect's statement that Intel CPUs write the old value with the upper 32 bits cleared;
on such a CPU the theorem would not see the divergence, because the proved `bsr` cells assume
the AMD behaviour. Measured on a 12th Gen Intel Core i7-12650H (Alder Lake, under WSL2,
2026-12-11): `bsr r32` and `bsf r32` with a zero source leave the whole 64-bit destination
unchanged, register and memory source alike (`test/hw/intel-probe/intel-i7-12650h.out`), which
is the AMD behaviour, not the kernel comment's. (Intel SDE runs `bsr` natively on the host, so it
cannot show this.) The idealisation therefore holds on both CPUs tested; Intel still documents the
value as undefined, so other Intel generations are not covered. The 64-bit and 16-bit forms are
not affected (a 64-bit destination has no upper half; a 16-bit write never touches bits 63:16).
`bsf` is not a Kraken operation and is in no set; the same would hold for it.

**Hand-written SDM semantics (round 3 stage U2; §10.4).** Statements over `xstepM`
(`RefinementForM`, `headline_extX_M`; `Manual/`, doc/design/EXTEND-3.md) run the model extended
by hand-written semantics for the register forms of `pshufb`, `palignr`, `pblendw` (SSSE3,
SSE4.1), `sha256rnds2`, `sha256msg1`, `sha256msg2` (SHA), VEX `vmovd`/`vmovq` and `vpsrld` by an
immediate (AVX, AVX2), and EVEX `vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd`, `vpsrld`
(AVX512F, AVX512VL). The handlers raise #UD when `feature_flags_fn` reports the feature absent,
but the model reports every feature present, so a theorem using these forms assumes a CPU with
SSSE3, SSE4.1, SHA, AVX, AVX2, AVX512F and AVX512VL. They also raise (since round 4 stage S) the
SDM's VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state (XCR0[2:1] for VEX,
XCR0[7:5] and [2:0] for EVEX; SDM Vol. 2A §2.5 exception Types 4/5/7 for VEX, §2.8 classes
E1/E4/E9NF and Table 2-39 of SDM §2.7.11.1 for EVEX; the VEX mask follows the exception tables'
bits 2:1, not Table 2-39's bit 0, which is architecturally 1), reading CR4
(`ctrs[4]`, OSXSAVE is bit 18) and XCR0 (`ctrs[16]`, ACL2 x86isa's `*XCR0*` = 16). `R` pins
CR4.OSXSAVE = 1 and XCR0 = 0x2E7 (§3.3), where none of them fires (`Manual.faultM_user`,
`pinned_xsave_enabled`); with OSXSAVE = 0 every VEX/EVEX cell faults (`faultM_osxsave0`,
`xstepM_osxsave0`, `vmovdqu32_xsave_faults`; on a concrete `R`-related state of the EVEX witness:
`Manual.OldPin.headline_extM_e_old_pin`). So `headline_extM` also assumes an OS that
enabled the x87/SSE/AVX/opmask/ZMM state, as Linux does on the reference host (I-131, closed).
The vendored model itself still omits this #UD for the VEX forms it executes (I-160); under the
pin it would not fire. The forms with manual semantics in a proved set are all
26 register cells of `S_D` (`headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D)`) and 31
memory cells (round 4 stage P3) of the same operations at address size 64 (doc/design/EXTEND-4.md,
"Stage P3 as landed"; they need the same features, `features_D`): so
`headline_extM` assumes SSSE3, SSE4.1, SHA, AVX, AVX2, AVX512F and AVX512VL, and, through
`S_extX`, BMI1, LZCNT, POPCNT, BMI2 and ADX (`features_extM`).

**Proved feature bounds (round 4, stage F).** `featuresNeeded` (`KrakenRefinement/Features/`)
lists the CPUID features an instruction needs beyond baseline x86-64, and one theorem per batch
and set bounds the features each proved set can use, each bound attained: `S_xmss` and
`S_xmss3a20` need none; `S_ext` at most BMI1, LZCNT, POPCNT and ADX; every program the
`headline_extX` hypotheses admit at most those and BMI2, AVX and AVX2 (`features_extX_low`); and
`S_extM` adds SSSE3, SSE4.1, SHA, AVX512F and AVX512VL (`features_extM`). The theorems are outside
the headline statements: the CPU-feature assumptions above are unchanged, and the theorems make
them checkable per batch. The full list: REFERENCE.md §3.8. `test/hw/intel-probe/` is the probe
for the `bsr r32` idealisation (and I-130), with this host's output and the Intel run of
2026-12-11.

**ADX (round 4, stage P5).** `adcx` and `adox` (`66`/`F3 0F 38 F6`, 32 and 64 bits, register or
address-size-64 memory source; batch `S_adx`, 8 cells) are in `S_ext`, so in `S_extX` and
`S_extM`. They need the ADX feature (CPUID.(EAX=07H,ECX=0):EBX.ADX[bit 19]); without it they
raise #UD. The model's dispatch checks `feature_flags_fn [":ADX"]`, which is 1 (§4.4), so a
theorem about a program using them assumes a CPU with ADX, in addition to the assumptions
above. The feature bounds of `features_A`, `features_ext`, `features_extX`, `features_extX_low`
and `features_extM` now include ADX (the only statement changes of the stage, a set-growth
change of kind (a)), attained by `adcx_ext_adx` (`features_*_adx_attained`); with this,
every feature `featuresNeeded` knows is needed by some instruction of `S_extM`
(doc/design/EXTEND-4.md, "Stage P5 as landed").

### 3.9 Signals and the red zone (extension; Kraken #92)

`KrakenRefinement/Statement/RedZone.lean`. Nothing in §2–§3.8 changes.

**Why.** The x86-64 SysV ABI reserves 128 bytes below `rsp` (the red zone): a signal handler's
frame is placed below it. So bytes at `rsp-129` and lower can be overwritten at any instruction
boundary by the kernel delivering a signal. Kraken has no signals. A Kraken proof can therefore
rely on data stored below the red zone, and the main theorem cannot notice: x86isa has no signals
either, and `RefinementFor` runs both machines without interference. Kraken issue #92 asks for
exactly this to be ruled out.

**The idea.** Let an adversary, the *environment*, overwrite the `W` bytes just below the red
zone, `rsp-128-W … rsp-129` (wrapping modulo 2^64), before every Kraken step (the first
included) and after the last one. Then:
- Kraken side: `step1H W s Q` asks that `Q` hold after one step from **every** clobbered version
  of `s` (`Clobber W s t`: same `dmem` domain, same bytes outside the window, anything inside).
  `Eventually (step1H W) (PostH W post)` is the clobber-tolerant analogue of
  `Eventually step1C post`; `PostH W post` asks `post` of every clobbered final state, because a
  signal can also arrive after the last instruction, before the caller reads the result.
- Model side: an environment `env j σ` rewrites model memory at the same window keys, only at
  addresses in the initial Kraken `dmem` (`EnvOK W dom env`, via `XClobber`/`SigKey`). The
  environment is quantified universally and may depend on the step index and state.
- Statement: `RefinementSigFor W E S` says that for every such environment, a run exists
  (`SigRun`) that interleaves environment clobbers with model segments, each segment ending in
  a state related to a successor (`Reach`) of one Kraken step from the clobbered state (`Reach t s'`
  requires the step from `t` to succeed, so a segment cannot start at a stuck Kraken state); the
  final state meets `post` and is `R`-related (`sigRun_final`); and `Frame`, `SameDom` hold over
  the whole run. Admissible environments include the identity (`envOK_id`) and one that writes
  0xFF at every clobberable key (`envFF_ok`; it writes every mapped one, `envFF_at`).

**Proved, and non-vacuity** (the theorems and the red-zone witness program: REFERENCE.md §3.9).
`RefinementSigFor W E S` follows from `step_sim` for every `W`, implies `RefinementFor E S` at
`W = 0`, and its Kraken obligation implies the old one, so it is strictly an extra obligation for
leanVM. A store below the red zone is accepted by the plain statement and refuted by
`step1H W` from `W = 65` on; one inside it is safe for every `W < 2^64 - 127`.

**Choosing `W`.** `W` is a parameter. A Linux x86-64 signal frame (`ucontext`, `siginfo`, and the
XSAVE area, which grows with AVX-512; sizes not measured here) is a few KB, and `sigaltstack`
removes the frame from the stack altogether. A deployment picks `W` to cover its frame size; any `W`
follows from `step_sim`.

**What it does not cover.**
- It is a Kraken-side obligation only: x86isa has no signal delivery, so the environment is an
  abstraction of the kernel, not something the model checks.
- Clobbers happen only between Kraken steps; a signal in the middle of a `rep` or of a NOP/`jmp`
  padding sequence (several model steps for one Kraken step) is not modelled, because `step_sim`
  says nothing about intermediate model states.
- The environment writes only window addresses that are in the initial `dmem` (needed to keep
  `Frame` and `CodeAt`); stores outside `dmem`, signal handlers that change registers, and
  handlers that observe memory are out of scope.
- `Reach t s'` is exactly one successful Kraken step. The only slack is degenerate: a successor
  that is also reachable in more steps (e.g. a self-loop past the program end) can be used for
  either count, which is harmless.
- Monotonicity in `W` is Kraken-side only: `eventually_step1H_mono` (a proof of
  `Eventually (step1H W')` gives it for every `W ≤ W'`), so proving the hypothesis for the
  deployment's largest frame covers every smaller one. Each `RefinementSigFor W` is still a
  separate statement (all follow from `step_sim`).

Decision row D-J (§8).

---

## 4. The translation and trust chain

There are three kinds of bug effect:
- **FA (false assurance):** we conclude agreement where hardware disagrees.
- **FN (false negative):** a true statement cannot be proved or checked.
- **US:** a Lean-level falsehood is accepted, which only the kernel and axioms can cause.

### 4.1 Claim G (general theorem) and its TCB

**Claim G.** For every fork program in `S` with `Encodable hints`, the generated x86isa model
running `encode(p)` refines Kraken's semantics of `p`, in the sense of `RefinementFor S`.
Claim G checks **AST semantics against bytes**. It says nothing about assembly text, the parser
or any binary.

| TCB item | Why trusted | Effect of a bug | Reduce trust |
|---|---|---|---|
| ACL2 x86isa `78cd95e` | It is the reference | FA if Kraken shares the mistake | gate GT-hw: hardware/SDE tests (§4.4) |
| Translator (Python, ≈10k lines) **including what it sends to ACL2** for macro expansion | Mistranslation | FA if it coincides with a Kraken bug, else FN. In 2026 a lexer bug silently dropped code before ACL2 saw it (REGEN "Mechanical ports", Lexer row), so this row is translator risk, not ACL2 risk. | GT-acl2 (§4.4) |
| x86isa guards at `78cd95e` | The translation relies on "unreachable under the guard" (REGEN items 14, 16, memory primitives) and on `mbt p := true` | FA if a guard is not actually established | GT-acl2 |
| Hand-written Sail layer (§4.4 inventory; note that `canonical_address_p`, `read_rip`/`write_rip` and `x86_operation_mode`, on which I-1 and `Canonical` rest, are not re-checked) | Hand code | FA | Inventory table; re-check entry condition per family |
| Hand-written SDM semantics, round 3 stage U2 (`KrakenRefinement/Manual/`: `Sdm.lean` transcription of the SDM Operation sections, December 2023 text; `Decode.lean` intercepted byte patterns; `Exec.lean` faults and register writes; `Step.lean` `xstepM`) | Hand code, in the TCB of the statements over `xstepM` only (`RefinementForM`, `headline_extX_M`, `headline_extM`); `RefinementFor` and every statement over `runN` do not mention it | FA if a handler and Kraken share a mistake; a pattern intercepted more widely than the SDM allows. The VEX/EVEX #UD for CR4.OSXSAVE = 0 / XCR0 is modelled since round 4 stage S (I-131 closed; compared with the SDM fault table on a 131,584-point CR0/CR4/XCR0 grid, `test/u2/ref/faults.py`), and `R` pins OSXSAVE = 1, XCR0 = 0x2E7, where it does not fire. `xstepM` runs a handler whenever the model fails on an intercepted pattern; that the model fails only because the form is unimplemented is proved per form for `R`-related states, and is not characterised for other states | Compared with an independent Python transcription (10,000 cases per operation), 26,000 CPU vectors, FIPS 180-4 known answers, decoder guard tests; Kraken's data operations proved equal to the transcription (`Manual/Agree.lean`) |
| Sail 0.20.3 type-check and Lean backend | Code generation | FA in principle | GT-acl2 |
| lean-sail `main` `e4745c82` (tag v10; v6 `c816ea7a` before round 2 stage S3) + `vendor/lean-sail-v4.36.patch` | Library semantics: `readBytes` order, `IntRange` bounds, `choose` | FA | Read (§1.2), pinned |
| Post-processing T1–T4 (`scripts/postprocess_model.py`; diff `doc/evidence/model-postprocess.diff`) | Model edits. **T1** wraps 50 `assert` do-elements in parentheses (a v4.36 parse change). **T2** makes the model generic over `SailChoice` (`@[nospecialize]`, codegen only), and inserts `letI : SailChoice := ⟨trivialChoiceSource⟩` into `Out.lean`'s `main` (off the step path). **T3** retypes the unused `unwrapValue`. **T4** applies `backward.do.legacy` to `Out.Logging` only (print helpers; its terms come from the legacy elaborator). | FA if an edit changes meaning. The script asserts how many times each edit fires. `test/ModelSmoke.lean` reproduces the v4.29 outputs verbatim at `⟨trivialChoiceSource⟩`. The `rfl` recovery of the original `SailM` at that instance is in `KrakenRefinement/Smoke.lean:35` (review F-10). | Logged, idempotent, counted, regression-tested |
| lean-sail v4.36 patch | Only `lean-toolchain` (v4.34.1 → v4.36.0), since round 2 stage S3 moved lean-sail to `main`; the former explicit `Nat.decLt` instance in `ArchSemSequential.interpretSailEffects` (an interpreter the model does not use, TOOLCHAIN.md §2) is upstream `30af7f4` | none expected | patch file |
| Statement definitions: **every definition in `KrakenRefinement/Statement/Defs.lean`**, by name `XState`, `xstep`, `runN`, `memKey`, `Canonical`, `rspOf`, `CanonSucc`, `step1C`, `SameDom`, **`PopToRsp`** (excluded in every statement), `ProgIn`, `EncCtx`, `Encoder`, `ctxAt`, `codeBytes`, `byteAddr`, **`CodeFits`, `Encodable`** (too strong narrows Claim G silently), `CodeConsistent`, `CodeDisjoint`, `gpr`, `gprGet?`, `zmmVec`, `tracked`/`Tracked`, `flagMask`, `csAttr`, `userInitVal`, `Pinned`, `UserMode64`, `RegsAgree`, `FlagsAgree`, `PcAgree`, `MemAgree`, `CodeAt`, `R`, `Frame`; the statements in `Main.lean`; `NopAlignFill` (`Align.lean`, the excluded `.align` forms); for the red-zone variant, every definition in `RedZone.lean` (`InSigWindow`, `ClobberMem`, `Clobber`, `step1H`, `Reach`, `PostH`, `SigKey`, `XClobber`, `EnvOK`, `SigRun`, `RefinementSigFor`) | They define what is claimed | A too-weak R gives a weak theorem | Review (no freeze, §6.4), guard theorems |
| Lean kernel and the standard axioms | — | US | `#print axioms` = `[propext, Classical.choice, Quot.sound]` |

**Not in Claim G's TCB:** the encoder, which `step_sim` checks. Kraken's definitions are not in
the TCB either: they are the *subject* of the claim.

### 4.2 Claim E (per binary) and its TCB

**Claim E.** The linked ELF `F`, loaded at bias `b` (D-C), started in a process state that
satisfies leanVM's precondition, terminates on x86isa in leanVM's postcondition, and stays
within `Frame`. It follows from Claim G, `verify_correct`, and the per-binary checks.

| TCB item (in addition to Claim G's) | Note |
|---|---|
| ELF → Lean transcription | Either the file's hash is computed in the kernel from a `ByteArray` literal, or the generating script is trusted. Recommended: hash in the kernel. |
| Image loader model | PT_LOAD mapping, applying `R_X86_64_RELATIVE` at bias `b`, zero-fill. leanVM's checker rejects text relocations (`check-linked-elf.py:238-241, 459-460`, per reviewer B), so `.text` bytes do not depend on the bias. |
| Process-environment idealisation | The real process is treated as an app-view x86isa run: no interrupts or signals between instructions (the red-zone variant, §3.9, relaxes this for signal-frame writes below the red zone, as a Kraken-side obligation), no page faults, W^X/RELRO keeping text, rodata and GOT constant (the model cannot express permissions), and control state = `userInit`: CR0, CR4.OSFXSR/OSXSAVE and XCR0 (0x2E7, measured with `xgetbv` on the reference host) are Linux's; the CR4 bits read only off the proved paths (UMIP, FSGSBASE, SMEP, SMAP, PGE, PKE, ...) are 0, unlike Linux (§3.3). Another XCR0 is another instance. |
| Data check definitions | ELF rodata and GOT contents equal the bytes leanVM's precondition puts in `dmem`. Trap directives excluded. |
| Composition glue | A `Host` built from the ELF (layout = ELF sizes, `gotSlot` = the ELF's GOT). `verify_correct` (stated for every `[Host]`) is instantiated at it, with its `Placed`/`GotAt`/`BytesAt` hypotheses discharged by the per-binary checks. `elf_witness.py`'s Host is **not** used (review H-4; it is wrong for two functions, I-2). |
| leanVM's statement | `verify_correct`'s own specification definitions. |

**For `xmss_verify` and `wots_leaf`, Claim E is blocked until D-B** (I-2): `Encodable` fails at
the true layout because of the empty aligns. (This holds for ae850bda. At 3a2085219b (stage
ELF) wots_leaf is inlined, no `.align` of xmss_verify is empty at its address
in the ELF leanVM's recipe links, and `verify_encodable` holds for `verifyHost`;
`doc/evidence/claimE.md`. The composition glue row above is what stage COMPOSE built for that
host; no image loader is modelled.)

**Not in the TCB of the code bytes:** rustc, the assembler, the linker, Kraken's parser and
printer, and leanVM's `faithful.sh`/`compare.py` and `elf_witness.py`. For `verifyHost` the kernel
decides that every instruction of the Kraken program, encoded at its ELF address, is the ELF's
bytes (`verify_check`, `doc/evidence/claimE.md`), so a toolchain or parser error makes that check
fail; it cannot make Claim E false. The binary-side TCB is the table above: the ELF → Lean
transcription and the image loader model, which M7 does not yet discharge, and the
process-environment idealisation, the data check definitions, the composition glue and leanVM's
statement; also that `scripts/leanvm-elf.sh` runs leanVM's recipe (`doc/evidence/claimE.md`,
"What stays trusted"). `check-linked-elf.py` stays trusted through the loader row (no text
relocations).

### 4.3 The encoder: is it in the TCB? Which design?

**The analysis** (confirmed by reviewers A and B, who could not construct a counterexample):
1. R names the bytes `encode(p)`, so `step_sim` is a statement about those bytes.
2. If the encoder emits wrong bytes, `step_sim` is false, and therefore unprovable. A wrong
   encoder cannot make Claim G unsound.
3. **Exception.** If the encoder and Kraken are wrong in the same way, the theorem holds, and
   it says nothing about the meaning of the assembly text (§2.6, the parser row).
4. Claim E's byte check catches that exception on every form that occurs in a checked binary.

So the encoder is **outside the TCB of Claims G and E**, and **inside the TCB of any claim about
text meaning**. That claim matters for the project's bug-finding goal (review B-6), so it gets a
test gate:

**Gate G-enc (milestone M2, then on every encoder change).** For every form in `S` and every
admitted hint, on random operands, `encode` must equal the bytes GNU `as` produces for the text
Kraken's printer emits, and LLVM MC's bytes (available via rustc `global_asm!`, as ISSUES.md did;
clang is not installed). **Exception:** Kraken prints `nop n` as `nop n`, which GNU `as` reads as an
8-byte `nopl` with a memory operand (§5.5). For `nop n` and `.nopalign` the gate compares against
`.nops n` (review E-8). The round trip `parse (print i) = i` must also hold. Coverage is recorded
next to each family theorem. Any encoder change after a family's proof has started is logged
together with the assembler evidence. This closes the incentive problem: "fix the encoder to make
the proof go through" now needs the assembler to agree.

**Gate G-parse (2026-12-14).** G-enc starts from Kraken's AST; G-parse starts from text. Each
generated or mined line T is parsed by Kraken to A, and `encode` of A is compared with GNU as's and
LLVM MC's bytes for T. Every row gets a class from a fixed list (a row no rule explains is
`UNMAPPED`), and a row whose bytes contradict the parse is `DISAGREE`. Where an assembler encodes
the line, the class checks bytes (`encode` of the parse, or of the assembler's reading when Kraken
rejects the line, or a named byte-checked encoding difference) or execution: lines that `encode`
does not encode run on the CPU (sweep K's runner) against Kraken's interpreter, on three start
states. Some classes carry no such check: both assemblers reject, no Kraken spelling, Kraken accepts
what no assembler encodes (`kraken-only` compares two Kraken parses; the named reasons for `encode`
refusing carry no bytes), CPU runs not possible, runs where both sides fault, and GNU's APX bytes
(SIGILL only); where Kraken rejects the line and the assembler truncates the canon's value (`.align`
fill, LLVM's `pushw`), the bytes are compared with the canon's text, not with a Kraken parse.
`doc/evidence/gparse.md` counts each. The gate found I-301 (§7). Record:
[doc/evidence/gparse.md](evidence/gparse.md).

**Encoder arms for unproved forms.** `Enc.enc` may encode forms that no instruction set admits;
they widen `Encodable` but carry no headline consequence, and G-enc is their only check. Round 3
stage T4 added one: `Enc.btcAnyOp`'s `btc [m], r` arm (`0F BB /r`, `test/genc/t4/`), a form with
two recorded model defects (I-110, I-111) that stayed outside every set (`not_extX_upstream_ops`).
Round 4 stage P2 proved it at address size 64 with a register base, widths 16, 32 and 64 (batch
`S_p2BtcMR` in `S_A`); the arm's other forms (address size 32, I-111; no or a `rip` base; 8
bits; a memory offset) stay outside every set. The EVEX memory arms (round 4 stage P3) emit what
GNU as and LLVM MC emit under hint 0: no displacement when it is 0, else the compressed `disp8*N`
form when the displacement is a multiple of the vector length `N` in -128N..127N, else disp32;
the `{disp32}` and `{disp8}` hints select the others, and every choice is proved
([doc/evidence/disp8n.md](evidence/disp8n.md)).

**Options compared.** Round 0 analysed these; reviewers A and B upheld the analysis:
- (A) encoder plus byte equality: **chosen**, with hints;
- (B) a decoder relation: every admitted byte pattern must be proved;
- (C) trust the assembler: no general theorem.

**Interface** (compiled as a parameter, `Statement/Defs.lean`; the verified instance comes later):

```lean
structure Encoder where
  Hint : Type
  encode : Labels → EncCtx Hint → Instr → Option (List UInt8)
```

The length fact is a conjunct of `Encodable` (`bs.length = Host.layout.instrSize k`), not a
separate `encode_length` theorem. Hint 0 meaning "LLVM MC's choice" is a convention of the planned
encoder, checked by G-enc and not assumed.

- `ctx.size` is *checked*, never used to choose a form, so layout cannot select an encoding
  (review B-7).
- A hint selects among equivalent forms: `01 /r` vs `03 /r`, imm8 vs imm32, rel8 vs rel32, and
  NOP patterns. The theorem holds for all hints.
- The layout is a given (`Host`). Branch relaxation is not solved inside the theorem.
- `.nopalign a pad` occupies `alignGap a addr = (-addr) mod a` bytes. When that is 0, `Encodable`
  fails: see D-B (unchanged).
- **Padding convention (I-4).** The verified encoder emits `alignPad pad (alignGap a addr)`
  (`KrakenRefinement/Statement/Align.lean`), what GNU `as` 2.42 emits; `pad` is the fill byte.
  In scope: `pad ∈ {none, some 0x90}`, only `none` in a proved set (`S_nopAlign`); every other
  `pad` is out of scope (I-4). The definitions, the 1,222 `#guard`s against GNU `as`, and the
  variant after a data directive that G-enc must cover: REFERENCE.md §4.3.

### 4.4 The hand-written Sail layer, versioning, and the model test gates

**Inventory.** The hand-written Sail functions file by file, which of them were re-checked against
ACL2 in 2026 (`rb`, `wb`, `memi`, `logcount`, `logand`, the two rotates, `select_segment_register`,
`select_address_size`; no others), and the hand-written semantics on the Python side:
REFERENCE.md §4.4. Not re-checked, among others: `canonical_address_p`, `read_rip`/`write_rip`,
`x86_operation_mode` and the GPR index map (§4.1).

**Deliberate semantic assumptions:**
- `feature_flag_fn = 1`: every CPUID feature is reported present.
- `x86_operation_mode` is hand-written.
- The forced types.
- **`zp x` is translated as `x == 0`.** This is FA-capable for negative `x`, since ACL2's
  `(zp -1)` is `t`.

**Two translator fixes (TCB items P4-a, P4-b; round 4 stage P4).** Both are in
`vendor/translator/local.patch` (translator commit `f174cbd`), so `scripts/regen-model.sh`
reproduces the model with them; doc/design/EXTEND-4.md ("Stage P4 as landed") has the diff of the
generated Lean and the hardware vectors before and after.
- **P4-a, `rotate_left_bits` / `rotate_right_bits` (`prelude.sail`, hand-written).** They now
  rotate by `mod(places, width)`, as ACL2's `rotate-left`/`rotate-right` (behind
  `fast-rotate-left`/`-right`) and the SDM's `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE` do. The
  2023 versions shifted by `places` and `width - places`, which is not a rotation for
  `places > width` (issue I-6; the fix is I-200). Trusted: the transcription of the two functions
  and Sail's `mod`; checked by 2,624 hardware vectors (`test/hw/r4-P4/rot/`) and by the Lean
  lemmas that equate both with `BitVec.rotateLeft`/`rotateRight` at every count
  (`KR/Model/Lib/Rotate.lean`).
- **P4-b, the forced type of `wme-size`'s `val` (`config_patterns.py`): `bits(256)`, was
  `bits(128)`.** ACL2's guard admits 256 bits at `nbytes = 32`, and the VEX.256 stores pass the
  full ymm value there; with 128 bits the generated code wrote 16 zero bytes (issue I-7; the fix is
  I-201). Trusted: that forced type, like every entry of `forced_argument_types`; checked by the
  156 VEX.256 store vectors of `test/hw/r4-P4/ymm/` and by the model run lemmas of
  `KR/Model/Forms/Vex/StoreY.lean` (the store writes `wrN 32` of the full register). The other
  callers write at most 16 bytes and pass the same low bits as before.

**Entry condition for every family (M5/M6):** each hand-written piece under the family is either
re-checked against ACL2 or covered by GT-acl2 for that family's instructions.

**Where the model is stronger than hardware.** These are FA sources for an arbitrary `p`:
- the feature flags. Round 1 called this harmless for `-C target-cpu=x86-64`. **That was wrong
  for `rep bsf`** (review F-6): `feature_flag_fn = 1` (vendor `Prelude.lean:37-38`) makes
  `F3 0F BC` decode as TZCNT (`x86_tzcnt`, `Bit.lean:624`), while a baseline CPU without BMI1
  runs BSF. They differ on a zero source and in the flags. The verifier has 4 such instructions
  (CORPUS). Treatment: §3.8. Other feature-gated encodings that change meaning on older CPUs
  (LZCNT vs BSR) are handled the same way when they enter a proved set. The extension sets
  assume BMI1, LZCNT, POPCNT, BMI2 and ADX instead (§3.8, with the proved bounds);
- `bsr` with a zero source: the 6 `bsr` cells of `S_ext`/`S_extX` assume the destination stays
  unchanged, as AMD documents; Intel documents it as undefined (§3.8, named idealisation);
- alignment checks only under AC, which R pins to 0, so unaligned `movaps`/`movdqa` succeed in
  the model (§3.2);
- canonicity of RSP: the model errors as soon as RSP would become non-canonical, hardware only on
  the next stack access (native test, §7 I-1). This costs the theorem the rsp conjunct of
  `CanonSucc` and the `pop %rsp` exclusion (§2.5), not soundness;
- canonical width: the model uses 48 bits (4-level paging). On a 5-level-paging host, such as the
  test machine, addresses from 2^47 to 2^56 are canonical and mappable, so the model faults where
  the host would not. Linux hands out such addresses only on request (an mmap hint above 2^47),
  and leanVM's witnesses are all below 2^47;
- app-view (no page faults);
- no interrupts;
- the always-miss TLB (allowed by the ISA).

**Where it is weaker:** REGEN items 3–5 and 19, and recursion fuel 1024. These cause FN only.
Item 18 (the legacy three-byte maps) is translated since round 4 stage U1. What remains of it
is ACL2's own: CRC32 is a model error, and the `0F 38`/`0F 3A` cells ACL2 does not implement
(PSHUFB, PALIGNR, PBLENDW, SHA256*, ...) are "Opcode Unimplemented" (doc/design/EXTEND-4.md).

**Versioning (review B-3; settled decision 9).** The model is reproducible:
`vendor/x86isa/PROVENANCE` records the input and vendored sha256, the post-processed model is
committed, `vendor/translator/` pins the translator (`0c6c023` plus `local.patch`), ACL2
`7b6e9d0703`, the ACL2 build and Sail 0.20.3, and `scripts/regen-model.sh ACL2_DIR WORKDIR`
reproduces `vendor/x86isa` byte-for-byte from a clean copy (round 4 stage U1, closing I-3). The
per-file sha256 lists are `doc/evidence/x86isa-{input,vendored}-sha256.txt`. What was missing before
round 4, how stage U1 closed each item, and the size of the post-processing diff: REFERENCE.md §4.4.

**Test gates for the model chain:**
- **GT-acl2 (M3; round 1 called it T1):** a differential test of the Lean model against ACL2 x86isa
  execution, on random instruction streams covering every form in `S` × operand classes. Pass
  criterion: no mismatch in registers, flags, memory or fault kind over ≥ 10,000 cases per form.
- **GT-hw (M6; round 1 called it T2):** the Lean model against hardware (native execution) on the
  same forms. Pass criterion: no mismatch except values that x86isa leaves undefined. (Partly
  delivered by stage HW, `doc/evidence/hw-model.md`: every census form of the ae850bda programs, the
  shift/rotate count space and sampled leanXMSS states on one AMD Zen 4 CPU, by ptrace single-step
  rather than native runs; the only semantic mismatch is I-6. Round 4 stage P4 fixed I-6 in the
  translator, P4-a above. Not run: ≥ 10,000 cases per form, other CPUs, fault kinds beyond a few
  `mov` vectors.)

### 4.5 Layout ↔ ELF addresses, labels, relocations, load bias

- **Layout.** `Host.layout` must be the ELF's. Under (A) the layout is *checked*: `Encodable` at
  that layout, plus the byte check. leanVM's `elf_witness.py` layout currently differs from the
  ELF for `xmss_verify` and `wots_leaf`: see issue I-2 and decision D-B.
- **Labels.** The encoder uses the same `Labels` as `step1`. A wrong label address affects both
  sides, so the theorem stays true and the byte check catches the difference. The fork resolves
  to the first label of a name; leanVM's `Placed`/`labelFirst` facts make that the intended one.
- **Relocations.** The check compares final linked bytes. The encoder computes
  `rel32 = target − (addr + size)` from the layout. GOT slot contents are data (`GotAt`).
- **Scope of the checks.** The byte check covers every `.instr` directive. The data check covers
  rodata and GOT only, not trap directives (review B-8).
- **Load bias (review B-5): open decision D-C (default (b), §8).** leanVM's artifacts may be ET_DYN
  (`check-linked-elf.py:9`), and `elf_witness.py --load-bias` regenerates the witness for each
  bias.
  - Option (a): ∀ b. Prove `encode_shift`: for position-independent forms (RIP-relative, no
    absolute `movabs`/`disp32`/absolute words), encoding at `addr + b` with labels shifted by
    `b` gives the same bytes. Add a `PositionIndependent p` Bool check, and model GOT contents
    under `R_X86_64_RELATIVE` as `target + b`. One kernel check then covers every bias.
  - Option (b): restrict Claim E to ET_EXEC / one fixed bias.
  - **Recommendation:** (b) for the first M7 milestone, then (a). Default if no answer: (b).

---

## 5. Satisfiability and non-vacuity

### 5.1 Guard theorems (deliverables)

| Guard | Statement | Milestone |
|---|---|---|
| G0 | **Joint toy witness** (review G-3). For the leaf `Host` of `Witness.lean` and a three-entry table `Encoder` (53, 5b, c3): `ProgIn (fun _ => True) Host.prog ∧ Encodable E hints ∧ R E hints ⟨d0, 0x401000⟩ σ ∧ Eventually step1C leafPost ⟨d0, 0x401000⟩`, with σ built from `userState` and `MemSpec.toXMem`. Turns non-vacuity of the whole hypothesis set into a theorem on one instance. | M0/M2-early, before sign-off of the freeze |
| G1 | `ProgIn S Host.prog ∧ Encodable hints ∧ codeNoOverlap` for each corpus program, at the **real ELF layout**. Starts with `sphincs_verify` (no empty align under GNU `as`). For `xmss_verify` it is **gated on D-B (external)**. | M2 |
| G2a | **Synthetic Host.** `∃ s σ, XmssPre s ∧ R hints s σ ∧` hypotheses 1–4 of §3.6. The Host is built by us: layout sizes from our encoder (or GNU `as`), labels `Nodup`, `addr_determines_offset` via leanVM's `flatSecsOk_addr_determines_offset`, `Placed` by construction, and a region-built state (§5.2). `XmssPre` is defined by us as the conjunction of `verify_correct`'s inline hypotheses (`Xmss.lean:136-169`, including eight `Placed` facts): leanVM has no Lean `Host` instance and no Lean KAT state. Shows joint satisfiability independently of I-2. | M2 |
| G2b | The same at the **real ELF layout** | after D-B |
| G3 | `R hints (project σ₀) σ₀` for the loaded ELF image σ₀ | M7; prototyped on a Kraken example in M2 |
| G4a | `Eventually step1C post s` for one corpus leaf with stack traffic and `ret` (`memcpy`), in leanVM's proof style, with the lines changed recorded (§2.5). Delivered generically: stage LIFT's `eventually_step1C_of_step1` and `headline_step1` need no per-function invariant, only a kernel-checked stack discipline and start-state hypotheses (`doc/evidence/lift.md`), and stage COMPOSE composed them with leanVM's `verify_correct` and callee contracts at 3a2085219b, with leanVM's proofs unchanged (`doc/evidence/compose.md`); not for ae850bda | M3 (before the freeze) |
| G4 | `Eventually step1C post s` for the leanVM entry (the D-A obligation), or its replacement under D-A option (c) | M7 |

`RTotalStatement` is the general lemma. Checking R at the single point `toX s` would only repeat it
at one point, so it is not a vacuity check on its own (review D-7). **§5 is the gate for freezing
the statements.**

The status of each hypothesis at the end of the design rounds (review G-3; a snapshot as of
`e3f4c08`, when the hypotheses had been witnessed one at a time, never together, and G0 was to close
that): REFERENCE.md §5.1.

What the implementation stages later proved for the same hypotheses: `ProgIn S_xmss` by a kernel
census and `Encodable Enc.enc` for six ae850bda programs (`headline_six`,
`doc/evidence/programs.md`) and for `verifyHost` at 3a2085219b (`headline_990_verify`,
`doc/evidence/claimE.md`); `rTotal` and `R` for six start states per generation (`headline_start`,
`headline_990_start`, `doc/evidence/start.md`); a concrete non-vacuity witness for the pilot
(`doc/evidence/pilot-bridge.md`); and all hypotheses jointly, with leanVM's preconditions, on
synthetic start states for memcpy, memset, keccak_f and xmss_verify (`*_nonvacuous`,
`doc/evidence/compose.md` §3; parked with `compose/`). There is no G0 theorem by that name, and no
Host derived from an ELF image (G2b, G3).

### 5.2 How checks are computed (review D-4)

The kernel cannot evaluate even one concrete model step: reviewer D's probe A ran for more
than 145 s and reached 76 GB before being killed. The same run compiled with `#eval` takes
1.0 s. Per-binary checks are therefore designed for the kernel:
- They are `Bool` functions with soundness lemmas (`checkEncodable p hints = true → Encodable
  hints`, and likewise for `ProgIn` and the byte and data checks). Each program's checks are decided
  once, as a single conjunction.
- Images are `Array UInt8`/`List`-backed, with a lemma that bridges to the `ExtHashMap` view.
  No hashing happens in the kernel.
- Address prefix sums are built once, with one lemma `prefixSums[k] = Host.addrOf k`. Without
  this, `addrOf` is quadratic over about 5k instructions.
- **Budget** (review F-2): the XMSS guard module (G2a plus G1's checks) must build in ≤ 10 CPU-min
  and ≤ 16 GB. If the first measurement exceeds this, the M2 exit criterion becomes "measured and
  recorded", and the budget is reset from the measurement with the user.

**Region-based memory specifications** (review F-1; `KrakenRefinement/Statement/MemSpec.lean`).
Every program needs a witness memory that is never evaluated as a map: "no hashing in the kernel"
rules out evaluating any `ExtHashMap`, and kernel evaluation of such maps gets *stuck*, not just
slow. A `MemSpec` is a list of regions (bytes or zeros; the first region containing an address
wins), folded into `toDMem` and `toXMem`, with proved lookup lemmas and
`memAgree : MemAgree m.toDMem m.toXMem`. R's `dmem` clause stays pointwise; zero regions model
`.bss` (and the loader's zero-fill in M7); the leanVM side uses leanVM's own region predicates;
`userInit` goes through the closed-form lemma `get?_regsOf`. Detail: REFERENCE.md §5.2.

### 5.3 Lockstep testing of `step_sim` (review D-5)

- **Compiled**: `#eval` or an executable, never the kernel.
- **Undefined values are resolved by search.** A walker over Kraken's `Effects` tree resolves
  `undefined k` as follows: Bool by enumeration; a word by the value the model produced at the
  corresponding location. If no value works, that is reported as a soundness bug. Comparing
  with Kraken's hash-chosen values would raise false alarms.
- **Several choice sources**: trivial, all-ones, and random oracles. Each must vary
  `undefined_nat`, which is where the model's undefined flags come from (§5.6, finding 2).
- **Coverage**: for each (form × operand size × flag-relevant input class), at least 100 executed
  steps across at least 10 distinct random start states and all three choice sources.
  Plus the full XMSS KAT run, or a bounded prefix of stated length.
- **Mutation self-test**: flip one Kraken flag rule in a copy, and check that lockstep catches it.
- **σ loads only the bytes R names**, so decoder look-ahead shows up. SATISFIABILITY-2 did **not**
  follow this rule: its σ₀ also loads the data-directive bytes (`Lockstep.lean:464`,
  `instrBytes ++ dataBytes`), which R does not name. The M3 harness drops them where they are not
  in `dmem`.
- **The checker must decide the compiled clauses** (M2/M3 task; reviews G-2, H-2). It imports
  `KrakenRefinement.Statement` and uses `tracked`, `flagMask`, `memKey`, `userInitVal`/`userState`
  and the `Decidable` instances of `Canonical`/`CanonSucc`. For clauses over hash maps it uses
  `Bool` checkers with soundness lemmas `check = true → clause` (the §5.2 pattern). This turns the
  satisfiability evidence into evidence for the statement's R.

### 5.4 Programs

Source: `doc/evidence/CORPUS.md`, `corpus/analysis/results/SUMMARY.md`. "Supported" there means the
fork parses the line, its form has no `unimplemented` branch, and the mnemonic's x86isa semantic
function is defined and dispatched. This is a **mnemonic-level** check. Per-form agreement is what
G1, G-enc and lockstep must establish.

Tables: REFERENCE.md §5.4 (each program's coverage). Every instruction of leanXMSS
`xmss_verify` and its callees, leanSPHINCS `sphincs_verify` and the DA `verify_cell` copy is
Supported; the current `crates/verifier` no_std port reaches 99.9% and misses `bsr`, `div`,
`rep bsf` (TZCNT), a `rep movsq` syntax variant and inline `ud2`, all in the x86isa slice.

No program needs FS/GS, syscalls, external calls, SSE, or self-modifying code (CORPUS §3.4).
**The flags are load-bearing.** With SSE on, Supported drops to 85.0%; with `x86-64-v3`, 75.7%;
with `v4`, 57.9%.

**What the witnesses (G2/G3) must put into `dmem`** (CORPUS §3.4, §4):
- rodata (as well as keeping its directives);
- GOT slots holding the callee addresses;
- `.bss` (the bump arena and cursor, 64 MiB + 8 B, in both the verifier and DA; CORPUS.md:273);
- jump-table and vtable words, whose values depend on the layout;
- the whole stack, **including the red zone**: `keccak_f` writes 115 times below rsp, and
  SPHINCS needs a 21,632 B frame.

All of these are conditions on the initial state, not impossibilities. The 64 MiB `.bss` is one
zero region of the `MemSpec` (§5.2). Like every witness, it is never evaluated as a map. (Round
1's "too large" rationale is withdrawn; review H-8.)

**`.nopalign` counts:** 32 in the signatures, about 1,058 in the verifier. This is relevant to
I-2/D-B: every empty one blocks `Encodable`.

### 5.5 SATISFIABILITY results (concrete lockstep runs)

Source: `doc/evidence/SATISFIABILITY.md`; `kraken-refinement/satisfiability/` (commit `e231762`),
`results/summary.json`, `results/postcheck.json`.

(Round 4 note: these runs, and those of §5.6, used the pin before round 4 stage S (CR4 =
`0x620`, XCR0 unchecked; the `satisfiability/` checkers hard-code it) and were not repeated
with the current pin, CR4 = `0x40620`, XCR0 = `0x2E7` (§3.3). `Lockstep3`, whose `buildσ` uses
the current `userState`, is built by the gate.)

**Which R was checked (review F-3/E-1).** The harness checked the **round-0** relation: σ came
from Smoke's setup (`sail_model_init` under the trivial source, then CR4 |= 0x600, so CPL 0), and
its `UserMode64` was the per-bit check (`satisfiability/XDriver.lean:137-150`). It did not check
the literal `userInit` at CPL 3 (§3.3), `Frame`, `SameDom`, or `CodeFits`' one-past-the-end
canonicity. The rerun on the fork and the v4.36 package with the round-1 R is §5.6.

**What was run, and the results:** REFERENCE.md §5.5 (22 programs, one start state each; R held
at every Kraken step, 0 mismatches; a single start state cannot tell similar instructions apart).

**Caveats (all must be kept in mind when quoting the above):**
1. It used **upstream Kraken `566929d1`** (nightly-2026-09-21) and the v4.29 model checkout, not
   the fork target `6930e39c` / v4.36 package.
2. The bytes come from GNU `as`, not from a verified encoder (§4.3).
3. Only the **trivial choice source** was tested.
4. Kraken's `undefined` values were treated as wildcards (fields on which three oracles
   disagree). That is right only because every `undefined` in `Semantics.lean` is written
   directly into a field; the agent checked this by inspection.
5. All addresses were in the lower half.
6. **No non-canonical return target was exercised** in this harness. I-1 has since been shown
   separately (issue folder, §7).
7. Neither shared Kraken/x86isa bugs nor the larger leanVM functions (`xmss_verify`,
   `sphincs_verify`) were covered.
8. **Round-0 R only**: CPL 0 per-bit mode clause, no `Frame`/`SameDom`/one-past-end check (see
   above).

**What was hard** (each now a known part of the witness, G2/G3): REFERENCE.md §5.5. Two points
shaped the design: R does not tie rodata in `dmem` to the directive bytes (the loader's job), and
the encoder must follow Kraken's semantics of `nop n`, not its printer (§4.3).

**Next steps from round 1:** items 1–4 (port to the fork and v4.36, random start states,
non-canonical-return test, literal `userInit` with `Frame`/`SameDom`): **done**, §5.6.

### 5.6 SATISFIABILITY-2: the round-1 R on the target stack

Source: `doc/evidence/SATISFIABILITY-2.md`; harness `kraken-refinement/satisfiability/`
(`Lockstep.lean`, `run2.py`, README "Round 2"); results
`satisfiability/results/{summary2,postcheck2,fault-injection2,i1-and-c10}.json`. The round-2 harness
and results are committed in `kraken-refinement` `1e2022c`; the report itself is in `doc/evidence/`.
(Round 4 note: run with the round-3 pin, CR4 = `0x620`, not repeated with the current one; see the
note at the start of §5.5.)

**Setup and results:** REFERENCE.md §5.6 (the fork and the vendored v4.36 model, the literal
`userInit`, three choice sources, random start states; 524 runs on 25 real programs, R, `Frame`,
`SameDom` and `CanonSucc` at every step). **The checker is an independent hand transcription**
(reviews G-2, H-2), with no `check = true → R` lemma (the fix is the §5.3 checker task).

**Findings that change the design:**
1. **`∀ [SailChoice]` is load-bearing.** A Kraken that fixes every `undefined` to 0 passes every
   trivial-source run, and fails every `ones`/`random` run at the first logic instruction or
   shift (`R.flags.af`, `.of`). Round 1's evidence (trivial source only) could not show this.
2. **Lockstep trap: the model's undefined flags come from `undefined_nat`** (`undef_flg` →
   `undef_read` → `undef_read_logic`, bit 0; `RegisterReadersAndWriters.lean:353-361`,
   `Prelude.lean:59-60`). A test choice source must vary `.nat`, or it never moves a flag. This is
   added to the §5.3 rules.
3. **CS attributes are load-bearing:** 0x2FA (§3.3).
4. **C-10 confirmed by execution.** `movaps %xmm0,(%rsp)` at 8 mod 16: Kraken gives
   `gp_unaligned` (`step1` False). The model at `userInit` executes it without a fault, and the
   mode clause still holds. Hardware would raise #GP (§3.2, §2.6).
5. **I-1 through the harness:** `ret` to `0x0000_8000_0000_0000` and `ret` from rsp =
   `0x7FFF_FFFF_FFF8` both show Kraken stepping, `CanonSucc` failing, and the model faulting,
   under all three sources. This also covers the round-0 mode state caveat on the issue-1 runs.

**Limits (still true):**
- Concrete runs within each program's precondition; word `undefined`s never occurred.
- Lower-half addresses only; DF = 0.
- SSE only `movaps`; strings only `rep movsb`.
- GNU `as` bytes, not a verified encoder; no hardware/SDE cross-check.
- `xmss_verify`/`sphincs_verify` themselves not run, only their callees.
- Shared Kraken/x86isa bugs are invisible except through the Python postconditions.
- `Encodable`'s encoder part and `ProgIn S` were not checked (no encoder, no fixed S).
- CPL 3 was tested only for the forms these programs use. Kraken has no CPL-reading
  instruction.

---

## 6. Engineering plan

### 6.1 Package layout

The layout as built is in the README ("Layout"). The round-0 plan named other modules (`Encode/`,
`Supported.lean`, `Bridge/Model/`, `Bridge/Kraken/`, `BitVecLib/`, `Proof/`, `Binary/`, `Test/`;
the plan is kept in `doc/evidence/fix-r1/DESIGN-r1.md`). As built, the model side of §6.3's two
layers is `KrakenRefinement/Model/` (per form, with shared libraries in `Model/Lib/`), the Kraken
side and the simulations are `KrakenRefinement/Sim/`, the encoder is `KrakenRefinement/Encoder/`,
the Bool checkers proved sound against `R` are `KrakenRefinement/Check/`, and the per-binary
facts are in `KrakenRefinement/Programs/` and `Programs3a20/`. `Statement/` holds the definitions
of §2.1–§3.3 and the generic proofs about them.

### 6.2 Toolchain

**Target: upstream Kraken on Lean `v4.36.0`** (since 2026-12-09, decision D-I):
`scaraven/kraken@f714b538` = AeneasVerif/kraken `main` 5b3a3cbd plus PR #274, pinned in
`lakefile.toml`. The port changed statements only where Kraken's API changed shape (`step1`,
`Labels`, `Layout`); `R` and the model side carried over, and the headline statements kept their
text (`doc/PORT-KRAKEN-MAIN.md`).
- **Why first the fork** (`6930e39c`, TOOLCHAIN.md §1): leanVM's proofs use it (`Labels` ×678,
  `step1` ×313, `Host.*` ×~800, `gotSlot` ×42 in leanVM), and the leanVM assembly needed `gotSlot`
  and `bt`/`bts`, which upstream then lacked. Against upstream at that time only 3/9 of the
  faithful signature core functions were fully supported (CORPUS §0). The fork is 4 commits on
  merge-base `bf9a5e33`; upstream was 48 commits past that base.
- **Then upstream**: the move was decided on 2026-12-09 (D-I reversed); the repository records no
  further reason. Its cost was the port above. Its price is that `compose/`, which imports
  leanVM's fork-based proofs, stays pinned to the fork and is parked until leanVM moves.
- **Build** (cold, all `.lake` removed, 183 jobs, shared host): 55.5 s wall, 190 s CPU, **2.40 GB**
  peak RSS. Warm, after editing a leaf, the rebuild takes 0.95 s. The model's modules account for
  141 s of the summed per-module times (TOOLCHAIN.md:240-241; that sum is not CPU time). Biggest
  modules: `Out.EvexOpcodesDispatch` 19–72 s (load-dependent), Vex 12 s, Step 9 s.
- Kraken has no Mathlib dependency.
- Residual risk: pin drift (the pin is a personal branch of upstream plus one PR).

### 6.3 Proof strategy and cost model (reviews D-1, D-2, D-3, D-12)

**Measured so far** (reviewer D, v4.29 model, `doc/evidence/probe-D/`; table: REFERENCE.md §6.3):
a concrete step by `decide +kernel` did not finish (> 145 s, 76 GB), the same step by compiled
`#eval` takes 1.0 s, and a dispatch lemma with symbolic ModRM, SIB and prefixes takes 55–58 s by
`simp`.

**Strategy:**
1. **Two layers.**
   - (a) Model bridge: for each encoding form `F`, `x86_fetch_decode_execute` on σ with
     `FetchAt σ rip (bytes F fields) ∧ UserMode64 σ` equals `.ok (F.clean fields σ)` or a named
     error. Here `F.clean` is a small hand-written function of a few register and memory
     reads and writes.
   - (b) Kraken bridge: Kraken's step for `F` agrees with `F.clean` through R. This layer is
     pure BitVec.

   Only (a) is redone when the model is regenerated; only (b) when Kraken changes. This
   confines churn: the v4.36 port already changed term shapes (T4).
2. **Symbolic register fields.** ModRM.reg/rm, REX.R/B and SIB fields stay symbolic BitVecs. A
   once-proved lemma `rgfi (toNatInt (reg_index r rex b)) = readReg (gpr (regOf rex r))` over
   `Fin 16` removes register case splits. Case splits happen only where the model branches
   (mod = 11 vs memory, operand size). Round 0's "case-split on the 16 registers" is withdrawn.
3. **Once-proved generic lemmas:**
   - `rb n addr = ok (bytesLE …)` and `wb`, by induction on `n`;
   - the equation lemmas for `get_prefixes_fuel` and `IntRange.forIn'.loop`;
   - an `assert true` lemma;
   - `@[x86_simp]` covering EStateM bind/run and `readReg`/`writeReg` over `ExtDHashMap.insert`.
4. **Dispatch lemmas** live in generated per-opcode modules. Try a cheaper tactic than `simp`
   first (for example `rw` with the `if` chain pre-split by `decide` on the opcode literal).
   Plain `simp` costs about 1 CPU-hour for 60 opcodes, which parallelises.
5. **BitVec bridge library** (an M5 work item): parity8, AF, OF for add/sub, little-endian
   bytes-to-word (one generic lemma across widths), and the `updateSubrange` chains of `rb`.
6. **No `bv_decide`, no `native_decide`.** This is required by the axiom policy (settled decision
   12), not a style preference. Verified on v4.36.0:
   `theorem t2 (x y : BitVec 16) : (x + y) * 3 = x * 3 + y * 3 := by bv_decide` followed by
   `#print axioms t2` gives `[propext, Classical.choice, Quot.sound, t2._native.bv_decide.ax_1_5]`
   (`doc/evidence/fix-r1/bv2.lean`). A goal closed by preprocessing alone added no axiom
   (`bv.lean`), but that cannot be relied on. `decide` over 256 cases (BitVec 8) is allowed;
   its kernel cost is measured in M5.
7. **Imports.** Family modules import only their model module plus `Prelude` where possible. The
   model's cold build is cheap (§6.2: 190 CPU-s, 2.4 GB), so model churn costs proof
   re-checking, not build time. Add a CI cache keyed on `PROVENANCE` and the patch hash.

**Pilot and go/no-go (M5), decision D-G: GO** (stage M; worst values 1.99 CPU-s, 1.75 GB,
125 lines, `doc/evidence/pilot-model.md`). The pilot as planned:
- Forms: `add r64,r64`, `mov r64,[base+disp]`, `mov [base+disp],r64`, `jcc rel32`, `call rel32`
  and `ret`.
- **First pilot step:** re-run probes C1/C2 (dispatch lemmas) on the vendored v4.36 model. The
  table above is from the v4.29 model, and T4 shows v4.36 elaborates `do` differently, so the
  55–58 s numbers may not carry over (review F-7).
- Record per lemma layer: CPU-s, peak RSS, and hand-written lines.
- **Per-form cost** means the marginal modules for that form. The once-proved libraries (rb/wb
  induction, `get_prefixes` equations, `@[x86_simp]`, the BitVec library) are reported separately.
- Thresholds (adopted, D-G): ≤ 2 CPU-min and ≤ 8 GB per form. Lines: ≤ 300 hand-written lines per
  form, measured on the last two pilot forms as the marginal estimate.
- Had the thresholds been missed, the plan was to stop and re-plan (cheaper dispatch, a narrower
  `S`) before M6.

### 6.4 Milestones

Tables: REFERENCE.md §6.4 (each milestone with its exit criterion and state). In short: M0, M1,
M5 (GO) and M6 are done, and M2 for the leanXMSS programs; M3 is partly done (the lockstep ran and
G4a is done generically, but the §5.3 coverage minimum is not met for every form and cell, and
GT-acl2 has no run recorded in the repository); M4 was proved early, against the draft statement;
M7 is partly done (no image loader, G3); the freeze of `Statement/` (D-D) did not happen.

### 6.5 Review discipline

- Planned: once frozen, `Statement/` and `Supported.lean` changes fail CI without a recorded
  review. Neither was built: no freeze happened (§6.4) and `Supported.lean` does not exist (§3.8).
- `#print axioms` gives the standard three only. Lexical ban on `sorry`, `admit`, `axiom`,
  `native_decide`, `bv_decide`, `implemented_by` and `extern`.
- A build check that no module in the cone of `x86_fetch_decode_execute` mentions `sailTryCatch`.
- Every hypothesis has a guard (§5.1). Model edits only through `postprocess_model.py`.

### 6.6 Execution record (every stage, 2026-12-07 to 2026-12-11)

Each stage ran the implement / adversarial review / fix / re-review lifecycle and was merged into
`main` only when its last review was clean. Evidence files are the record; this table points to
them.

Tables: REFERENCE.md §6.6 (each stage, A to EXT-4, with its result and evidence).

### 6.7 Headline

**For leanXMSS at ae850bda** (`KrakenRefinement/Headline.lean`, explained with its hypotheses,
trusted base and findings in `doc/evidence/headline.md`): `headline : RefinementFor Enc.enc S_xmss`
and its signal variant `headline_sig`; `headline_six` and `headline_<p>Host`, with `ProgIn` and
`Encodable` discharged for six leanXMSS functions at the layout of a locally linked ELF;
`headline_start` (`R` satisfiable for six synthetic entry states); `headline_i2` (nothing for
xmss_verify and wots_leaf at the ELF layout); and the step1 forms `headline_step1`,
`headline_ret` (`doc/evidence/lift.md`).

**For leanVM PR #990's head 3a2085219b** (stages ELF, LIFT, HW, COMPOSE): `headline_990*` over
`S_xmss3a20`, with Claim E's side conditions on the ELF leanVM's own recipe links
(`doc/evidence/claimE.md`; I-2 does not arise there), and leanVM's `verify_correct` and callee
contracts composed with `headline_990_ret` (`doc/evidence/compose.md`, parked since the port).

**Wider instruction sets** (§6.8, §10): `headline_ext`, `headline_extX` (each with a step1 form
over `StackDisciplineX`) and `headline_extM`. `headline`, `headline_990`, `headline_sig` and the
step1/ret headlines are implied by them (`headline_of_ext` and the other derivations) and keep
their own proofs.

**Not done:**
- for ae850bda: a whole-function Kraken run, Claim E for a leanVM-produced binary, and any
  composition with leanVM's proofs; I-2 blocks xmss_verify and wots_leaf at its ELF;
- a start state from a real process image (loader, `_start`, kernel); the composed theorems'
  start states are synthetic, and only one layout (`verifyHost`) is covered;
- the verdict of `verify_reached` on its all-zero inputs (not computed), a start state with a
  valid signature, and start states for Hasher::update and Hasher::finalize;
- `DomMargin` and a canonical return address are hypotheses of the composed theorems, not
  derived from leanVM's preconditions;
- the open decisions D-A, D-C and the M7 image loader (G3); D-B's issue I-2 is fixed in leanVM
  #992, which reaches leanVM's `main` with #990;
- hardware and lockstep evidence for 3a2085219b beyond `MovMI32` vectors and xmss_verify's first
  9,000 steps (`hw-model.md`);
- for the extension sets: lockstep3 directed cells for the new forms, and `compose/` theorems for
  programs that use them (EXTEND-ABC §7, "Out of scope"); each round's remaining gaps are in
  `doc/RESULTS.md`.

### 6.8 Extension round 1: groups A, B and C (designed 2026-12-08, landed 2026-12-09)

`doc/design/EXTEND-ABC.md` plans the extension of the proved instruction set beyond `S_xmss3a20`:
216 planned forms (A 135 including 16 legacy-SSE forms, B 62, C 19 VEX forms), and a residue of
269 further cells and 94 addressing-mode variants listed with reasons (its §1.7, D-P). Its
decisions D-K to D-R are in §8; the design all rounds share is in §10. The plan's findings in
full: REFERENCE.md §6.8.

What round 1 proved, and its residue: `doc/RESULTS.md` ("Round 1") and REFERENCE.md §6.8.

Each stage's record (files, witnesses, hardware vectors, costs and what it left open) is in
EXTEND-ABC §5.3 ("Stages as landed"); the totals per round are in `doc/RESULTS.md`. Rounds 2-4
and their design decisions are in §10.

---

## 7. Issues found

Upstream status of each issue: the README's "Bugs found" table.

Each issue below has its status label, its consequence for the theorem, and its folder. The full
write-ups (the Lean names, model lines, hardware runs and vector counts): REFERENCE.md §7.

**I-1. Kraken: control transfers are not checked for canonicity. CONFIRMED (Lean proof, model
execution, native hardware). The RSP half is an x86isa artefact, not a Kraken bug.**
- *I-1a, branch targets: a genuine Kraken over-approximation.* Kraken's `ret` and `jmp *%rax` reach
  a non-canonical pc (Lean proofs on the fork `6930e39c` and upstream `566929d1`; `call *%rax` by
  reading only); the model faults on the same bytes from an `R`-related state, so the round-0
  `step_sim` is false; an AMD EPYC 9254 raises #GP(0) at the branch. leanVM's `verify_correct`
  admits any 64-bit `retAddr`, so it asserts something false about hardware on part of its domain
  (harmless for every real run). Reported as AeneasVerif/kraken#301 (fix proposed in #313).
- *I-1b, RSP: x86isa is stricter than hardware; Kraken is right.* The model errors as soon as RSP
  becomes non-canonical; hardware faults (#SS) only at the next stack access, where Kraken fails
  too. Cost to the theorem: the rsp conjunct of `CanonSucc` and the `pop %rsp` exclusion (§2.5,
  §4.4). Filed as acl2/acl2#2123.
- *Limits.* Hardware: one AMD machine, user mode, near transfers only; not tested: Intel hardware
  or Intel SDE, far transfers, `iret`/`sysret`, LAM/LASS. The SDM text was read from the
  felixcloutier.com transcription; the AMD manual was not consulted.
- *Resolution:* decision D-A. `issues/1-noncanonical-control-transfer/`, `doc/evidence/ISSUES.md`.

**I-2. leanVM ELF witness: instruction sizes shift after a zero-byte `.p2align`. CONFIRMED
(one sub-step inferred).** LLVM 23.1.1 and GNU 2.42 emit 0 bytes for the in-body `.p2align 4` of
`xmss_verify` and of `wots_leaf`, and `elf_witness.py`'s layout differs from the linked ELF after
them (166 of 219 and 140 of 588 directives misplaced); that `flatSecsOk` still passes on the
generated witness is inferred, not executed. `Encodable` is unsatisfiable at the true layout for
these two functions (decision D-B). I-2 does not arise at 3a2085219b (`headline_990_layout`).
Fixed in leanEthereum/leanVM#992, merged into the branch of #990.
`issues/2-elf-witness-align-drift/`.

**I-3. Reproducibility.** The translator and generated Sail were not under version control.
*Closed by round 4 stage U1* (§4.4; doc/design/EXTEND-4.md, "Stage U1 as landed").

**I-4. Kraken: `.align a, p` with a non-NOP fill byte is a no-op in Kraken, code on x86.
CONFIRMED (Lean proof on the Kraken side, `R` proved, model executed, native hardware).** `pad` is
the `.align` fill byte: GNU `as` repeats it unless its low byte is 0x90, the CPU executes it, and
Kraken steps over it (`.align 16, 0` becomes `00 00` = `add %al,(%rax)`). `not_stepSim_of_run`
derives `¬ StepSimFor` for every set containing the form from two facts about the model run that
are evaluated by `#eval`, so the compiled evaluator is trusted for them. Such forms are excluded
from every proved set (`S_nopAlign`, §3.8; `NopAlignFill`, §4.3). leanVM is not affected. Upstream
report: AeneasVerif/kraken#303. `issues/3-nopalign-fill/`.

**I-5. Kraken: the Intel printer prints a symbolic shift count without `OFFSET`. CONFIRMED (fork
and upstream `120924f9`).** GNU as 2.42 rejects the printed text; LLVM MC 23.1.1 silently
assembles a different instruction. Small impact (the count is 8 bits); not in leanXMSS. Found by
gate G-enc (`doc/evidence/genc.md`, F5). Reported as AeneasVerif/kraken#310 (README, "Bugs
found"). `issues/4-intel-shift-count-offset/`.

**I-6 (F1). x86isa model as translated to Lean: 8- and 16-bit rotates by a count above the width
shift instead of rotating. CONFIRMED (Lean, both ends of the step).** Kraken agrees with the SDM and
an AMD EPYC 9254; attribution to the Sail translation rather than ACL2 x86isa is by inspection.
Excluded statically in round 1 (D-L (i)); *round 4 stage P4 fixed it in the translator* (I-200,
TCB item P4-a, §4.4), and the narrow rotates by every count are proved (`S_rot816X`,
`S_rmwShiftNAll`). rems-project/sail-x86-from-acl2#8 stays open; the fix text is not posted.
`issues/6-model-narrow-rotate/`.

**I-7. x86isa model as translated to Lean: the VEX.256 store `vmovups`/`vmovdqu [m256], ymm`
writes the low 128 bits and 16 zero bytes. FOUND BY READING (EXTEND-ABC §3.5); CONFIRMED ON
HARDWARE at stage E15.** Excluded statically in round 1 (D-Q (i), `not_extX_ymm_store`); *round 4
stage P4 fixed it in the translator* (I-201, TCB item P4-b), and the ymm stores are proved
(`S_vexStoreY`), with the guard narrowed to the forms still out. rems-project/sail-x86-from-acl2#9
stays open; the fix text is not posted. `issues/7-model-vex256-store/`.

**I-8. x86isa model as translated to Lean: `bts` (and, by the same code, `btr`/`btc`) with a
register base writes a wrong value. CONFIRMED (native hardware; cause by reading).** The cause was
lean-sail v6's `set_slice_int`; attribution to the Sail translation rather than ACL2 x86isa is by
inspection. *Fixed upstream* (rems-project/lean-sail `aa16711`) *and consumed in round 2 stage
S3*; `bts` and `btc` with a register base are proved (`S_bts`, `S_bts16`). `issues/8-model-bts/`.

**I-9. x86isa model as translated to Lean: a misaligned `movaps`/`movdqa` with a memory operand
completes instead of raising #GP. CONFIRMED (native hardware, Kraken and the model executed; cause
by reading).** The same holds for `paddd`/`pshufd` with a memory source and for the VEX aligned
moves (round 3 stage T2). No exclusion: Kraken's step is `False` there. ACL2 x86isa checks
alignment only when #AC checking is enabled; filed as acl2/acl2#2122. `issues/9-model-sse-align/`.

**I-110. x86isa model as translated to Lean: `btc [m], r` accesses one byte where the CPU
accesses the operand-size word (round 3, stage T4). CONFIRMED (native hardware; cause by
reading).** Kraken fails where they differ, so no refinement is contradicted; round 4 stage P2
proved the form at address size 64 with a register base (`wrN_one_btc`). ACL2 x86isa holds the
one-byte access (the SDM permits it); filed as acl2/acl2#2126.
`issues/110-model-btc-bitstring-width/`.

**I-111. x86isa model as translated to Lean: `btc [m], r` at address size 32 does not wrap the
bit address (round 3, stage T4). CONFIRMED (native hardware; cause by reading).** The simulation of
this form is false, so it is excluded (`not_extX_upstream_ops`). ACL2 x86isa holds the defect;
filed as acl2/acl2#2125. `issues/111-model-btc-addr32-wrap/`.

**I-130. Kraken vs this AMD CPU: `sha256rnds2`/`sha256msg1`/`sha256msg2` with a misaligned memory
source (round 3, stage U2). CONFIRMED (native hardware).** Kraken raises #GP, Zen 4 completes;
Kraken is the stricter side, so no proved property is contradicted. An Intel Core i7-12650H
raises #GP as Kraken does, so the difference is AMD-specific; not filed.
`issues/130-kraken-sha-align-amd/`.

**I-131. Hand-written semantics (`KrakenRefinement/Manual/`, round 3, stage U2): the VEX/EVEX #UD
for CR4.OSXSAVE = 0 or XCR0 not enabling the state was not modelled. FOUND BY REVIEW; CLOSED
(round 4 stage S, user decision 2026-12-10).** `faultM` models the check and the pin has
CR4.OSXSAVE = 1, XCR0 = 0x2E7 (D-K (c), §3.3). `issues/131-manual-osxsave-xcr0/`.

**I-140. Two theorem statements of round 3 stage U2 became false when the model gained the legacy
three-byte maps (round 4, stage U1). RESOLVED IN THIS REPOSITORY.** Not a defect of the model,
Kraken or the hardware. Both were replaced by narrower true statements; `headline_extM` keeps its
statement. `issues/140-three-byte-maps-translated/`.

**I-160. x86isa model (ACL2 x86isa 7b6e9d0703 and its translation): no VEX/EVEX #UD for
CR4.OSXSAVE = 0 or XCR0 lacking the state (round 4, stage S). CONFIRMED (Lean, model execution);
not observable on hardware.** Harmless for the statements: the pin satisfies the SDM's condition.
Filed as acl2/acl2#2127 (2026-12-11). `issues/160-model-no-osxsave-ud/`.

**I-200. Translator fix for I-6 (round 4, stage P4). FIXED LOCALLY; upstream text ready, not
posted.** `rotate_left_bits`/`rotate_right_bits` reduce the count modulo the width (TCB item
P4-a, §4.4). Not posted (user decision: upstream reports wait).
`issues/200-translator-rotate-mod-width/`.

**I-201. Translator fix for I-7 (round 4, stage P4). FIXED LOCALLY; upstream text ready, not
posted.** `wme-size`'s value is forced to `bits(256)` (TCB item P4-b, §4.4). Not posted.
`issues/201-translator-wme-size-256/`.

**I-300. Kraken vs this AMD CPU: a 512-bit EVEX store at address size 32 whose upper half crosses
2^32 (sweep K, 2026-12-11). CONFIRMED (native hardware, Kraken executed).** Kraken writes the 64
bytes linearly; Zen 4 wraps the upper half at 2^32 and faults. No SDM text known to us defines the
case, and an Intel AVX-512 CPU was not tried. No proved set contains these forms. Filed as
AeneasVerif/kraken#370 (2026-12-15).
`issues/300-kraken-a32-zmm-store-4g-wrap/`.

**I-301. Kraken: a numeric literal with a leading zero is read as decimal (gate G-parse,
2026-12-14). CONFIRMED (both assemblers, Kraken's parser executed).** Kraken's x86-64 and AArch64
parsers take literals from Lean's `num` token: `$010` is ten, while GNU as and LLVM MC read eight
(`movq $010, %rax` → `48 c7 c0 08 00 00 00`; `add x0, x1, #010` → `91002020`). Kraken also accepts
`1_000` and `0o17`, which both assemblers reject. No statement is affected: Claim E compares the
ELF's bytes with `encode` of the parsed program, so such a literal fails that check. Fixed upstream after our pin: AeneasVerif/kraken#217, #354 and 5b0489cc read a leading `0` as
octal in `getAsmNat` (`Kraken/Parser.lean:53`, main 2d43729d). Main still accepts `08`, `09`,
`1_000` and `0o17` (fallback to `n.getNat`), which both assemblers reject; not to be filed (dropped
2026-12-15).
`issues/301-kraken-leading-zero-octal/`.

## 8. Decisions (one table; replaces round 0's Q1–Q4)

Each row gives the question, the options with their cost, the decision with its reason, and its
state. Decisions taken in the extension rounds without an id are in §10, and §8.1 dates every
change.

| ID | Question | Options (cost) | Decision and reason | State |
|---|---|---|---|---|
| **D-A** | Canonical-successor gap (I-1) | (a) `step1C` side condition: leanVM proves `Eventually step1C`; cost measured in §2.5 (no line of leanVM's proofs changed; `DomMargin` and a canonical return address stay hypotheses). (b) Weaker disjunctive conclusion (no leanVM cost; weak result). (c) Fix Kraken and target the fixed revision: a Kraken change plus the same canonicity facts in leanVM; equal to (a)'s cost if the old `step1` is kept alongside the fixed one (the lift applies), otherwise inside leanVM's proofs (*inferred*). | (a), because it is sound whatever the cost; I-1a (branch targets only) reported to Kraken so that (c) can follow. (c) removes only the pc half: the rsp half is an x86isa artefact (§2.5). The choice between (a) and (c) rests on timing and ownership of the fix, not on cost. (b) rejected as too weak. | (a) in force in every statement. (c) is Kraken's: AeneasVerif/kraken#301, fix proposed in #313 (open). |
| **D-B** | Zero-byte alignment vs `instrSize_pos` (I-2) | (i) leanVM re-ingests without empty aligns, plus a count check in the witness (leanVM tooling change; proofs re-run, generated). (ii) Kraken allows size-0 `.nopalign`, or makes alignment a directive (Kraken change; leanVM rebuild; `inert_of_size_zero`-style lemmas need revisiting). (iii) Erase empty aligns in our theorem plus a transfer lemma: **not feasible as a pure transfer**, because erasing a size-1 directive shifts every later label address and every pushed return address, so `Eventually` at leanVM's (wrong) layout implies nothing at the ELF layout (ISSUES.md's option 3 is the same idea; it would work only if leanVM's proofs were redone at the erased program's layout, which is option (i)). (iv) Build with `-C llvm-args=-align-loops=1`, which removed all in-body aligns in a one-function rustc 1.99.1 test (ISSUES.md; not tried on the corpus); the pinned assembly changes, so leanVM re-pins and re-checks its proofs. | (i), plus the count check, which turns silent drift into an error; (iv) if leanVM prefers changing flags to changing ingest. Report I-2 to leanVM. | leanVM's witness script at 3a2085219b has a count check that catches the pattern, and leanVM #992 (`elf_witness.py` uses `instrByteLen`) fixes I-2 on #990's branch. At ae850bda the gap stays (`headline_i2`). |
| **D-C** | Load bias | (a) ∀ b via `encode_shift` + `PositionIndependent` (one lemma + one check). (b) ET_EXEC / one bias only (no cost; weaker Claim E). | (b) first, then (a). | Open with (b) as default; no image loader is built (M7). |
| **D-D** | Freeze timing and the parametric statement | (1) Freeze at M0 with `Supported` = the full target (no program result before M6; a dropped form breaks the frozen file). (2) `StepSimFor S`/`RefinementFor S` parametric; draft at M0, freeze after M3 and the M5 pilot; program results allowed for any proved `S`. | (2): it lets results for proved sets come early and a dropped form break nothing. | (2) in force (§2.2). No freeze sign-off is recorded in the repository. |
| D-E | Adopt `Frame` (former Q1) | Adopt (catches missing writes; needed for confinement) / drop. | Adopt. | Adopted. |
| D-F | Exact literal `userInit` with CPL 3 (former Q4, revised) | Literal pin (§3.3) / per-bit pins. | Literal pin: one constant, satisfiable by construction, cannot miss a dependency (§3.3). | Adopted; the pinned values changed with D-K (c) (round 4 stage S). |
| **D-G** | Pilot go/no-go thresholds (§6.3) | As proposed (≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines per form, marginal) / the user's numbers. | As proposed. | Pilot **GO**: worst values 1.99 CPU-s, 1.75 GB, 125 lines (`doc/evidence/pilot-model.md`). |
| **D-H** | Address size 32 (settled decision 5 kept it in scope; reviews E-4, F-5, G-4, H-9) | Narrow to W64 (the corpus uses no addr32) / keep addr32 (cost: an encoder 0x67 path under G-enc, and a decision on `repString`'s W32 count-0 `undefined` case). | First (round 3): narrow, in `S` only; the compiled `ProgIn` unchanged. Re-opened for the extension (EXTEND-ABC §3.4): include, because the encoder already had the 0x67 path and Kraken's count-0 `undefined` is harmless under ∀. | Included: `S_addr32` (E5), `S_string` at address size 32 (E6), and most memory forms since (§10). `S_xmss` has none. |
| **D-I** | Kraken target (CONTEXT settled item 10 left it open; former Q3) | Fork `6930e39c` on v4.36.0 / upstream (cost: port the statements, since `step1`, `Labels` and `Layout` change shape; R and the model side carry over). | First (round 3): the fork, because leanVM's proofs depend on it (§6.2). Reversed on 2026-12-09: upstream Kraken. | Upstream `scaraven/kraken@f714b538` (§6.2, `doc/PORT-KRAKEN-MAIN.md`); `compose/` stays on the fork, parked. |
| D-J | Signals and the red zone (Kraken #92; §3.9) | (1) Keep `RefinementFor` only (no signals; the §4.2 idealisation). (2) Add `RefinementSigFor W` as an additional, stronger-hypothesis variant with `W` a parameter, clobbers at Kraken step boundaries, in the data-memory domain only. (3) Model signal delivery inside x86isa (not possible: the model has no signals). | (2), with `W` chosen per deployment (Linux x86-64 frames with AVX-512 XSAVE state are a few KB); the main theorem is unchanged, and leanVM may keep proving `Eventually step1C`. | Done: `refinementSig_of_stepSim`, `headline_sig`. |
| D-K | R's CR4/XCR0 pin for VEX (EXTEND-ABC §4.3) | (a) keep (OSXSAVE = 0, XCR0 = 0) and document the gap; (b) a parametric pin in a separate statement stage; (c) pin OSXSAVE = 1 and the host's XCR0. | First (2026-12-08): (a), because the model's VEX path reads neither CR4.OSXSAVE nor XCR0, so nothing proved depended on it; round 3 stage U2 extended the same gap to the hand-written VEX/EVEX handlers (I-131). Then (2026-12-10, user decision; round 4 stage S): (c), so the pin is the state a Linux process runs under. | (c): CR4.OSXSAVE = 1, XCR0 = `0x2E7` (§3.3); `Manual/` models the #UD (I-131 closed); the model's own omission is I-160. |
| D-L | I-6 policy (narrow rotates) | (i) static exclusion; (ii) a guarded `RefinementForG` (changes the shape of `RefinementFor`); (iii) a postprocess patch (adds a trusted edit and re-opens the proved 32- and 64-bit rotate proofs). | (i) in round 1: `S_rot816` (E7). Superseded in round 4 stage P4: the defect is fixed in the pinned translator (I-200), which regenerates the model rather than editing it (§10). | The excluded rotates are proved (`S_rot816X`, `S_rmwShiftNAll`). |
| D-M | Tier-2 widths (A-12/A-13) | yes, as E8 / defer. | Yes. | `S_narrow` (E8), `S_narrowRI` (E11). |
| D-N | How SSE/VEX enter the encoder | (a) a separate `Enc.encX` plus transfer lemmas; (b) edit `Enc.encodeAt` in place (changes a constituent of every existing statement). | (a): existing statements keep their text. | `instrSim_transfer` proved in E9; `KR/Encoder/Core.lean` unchanged. |
| D-O | Literal-only counts for narrow rotates | literal only / also kernel-decided label values. | Literal only. | Adopted (moot since P4 proved every count). |
| D-P | The §1.7 residue of EXTEND-ABC (269 cells, 94 addressing-mode variants) | leave out and record / add stages. | Leave out and record in round 1 (EXTEND-ABC §5.1 "Final coverage"); later rounds added stages. | One residue cell left: `bswap r16`, which Kraken leaves undefined. |
| D-Q | I-7 policy (the model's ymm store) | (i) static exclusion; (ii) a guarded statement; (iii) a postprocess patch. | (i) in round 1: `not_extX_ymm_store`. Superseded in round 4 stage P4: fixed in the pinned translator (I-201). | The ymm stores are proved (`S_vexStoreY`); `not_extX_ymm_store` is narrowed to the forms still out. |
| D-R | The step1 route for the forms `rspKind` calls `other` | (a) a parallel `rspKindX`/`StackDisciplineX`; (b) an in-place edit of `KR/Lift/Kinds.lean`; (c) leave out. | (a): the old step1 headlines stay derivable and their files unchanged. | Stage EL. |

**Dropped:**
- *Q2 (`univChoice`)* is moot: T2 already makes the model generic over `SailChoice`, and the
  theorem is `∀ [SailChoice]`.
- *Q3 (fork vs upstream)* became row D-I.

### 8.1 Decision log

Every change to a decision or to the design after round 0, in order, with the section that now
states it. The design-review rounds themselves are itemised in `doc/DEFENCE.md` ("Amendments,
round 1", "round 2", "round 3").

Tables: REFERENCE.md §8.1 (each change with its date and the section that now states it).

### Risks (as ranked in round 3, with their outcome)

The fifteen risks ranked in round 3, each with its trigger, milestone, mitigation and outcome:
REFERENCE.md §8.

---

## 9. Glossary

Tables: REFERENCE.md §9.

---

## 10. The extension rounds and the port: design

The leanXMSS headlines (§6.7) cover exactly the forms leanXMSS uses. Four extension rounds widened
the proved instruction set, and the Kraken pin moved from leanVM's fork to upstream (§6.2). This
section states the design those rounds share and every decision they took, with its reason and
the rejected alternative. What each round and stage proved is in `doc/RESULTS.md`; the stage
records are in `doc/design/` (EXTEND-ABC for round 1, EXTEND-2, EXTEND-3, EXTEND-4). The port is
described in `doc/PORT-KRAKEN-MAIN.md`; its statement-by-statement record (old and new text of
every changed statement) is `doc/evidence/port-statements.md`.

### 10.1 Statements: grow the set, not the hypotheses

- **New sets are disjunctions of batches** (EXTEND-ABC §2.1): `S_ext = S_xmss3a20 ∨ S_A ∨ S_B`
  under `Enc.enc`, `S_extX = S_ext ∨ S_sse ∨ S_C` under `Enc.encX`, and `S_extM = S_extX ∨ S_D`
  over `xstepM` (§10.4). Each batch has a Bool classifier with a soundness lemma, and a stage adds
  a batch by appending one line, so `S_ext`, `instrSim_ext` and every statement of
  `KR/HeadlineExt.lean` keep their text across stages ("The E0 shape as landed").
- **No new hypothesis on `RefinementFor`.** Exclusions are part of the batch predicates, never
  hypotheses; `refinementFor_mono` and `refinementSigFor_mono` derive the original headlines from
  the extended ones (EXTEND-ABC §2.2).
- **A separate encoder for SSE and VEX (D-N (a)).** `Enc.encX` adds the SSE and VEX encodings and
  is `Enc.enc` on every other instruction; `instrSim_transfer` carries scalar proofs to it, so a
  program may mix scalar and vector instructions. Rejected: editing `Enc.encodeAt` in place, which
  changes a constituent of every existing statement.
- **A parallel step1 route (D-R (a)).** `rspKind` calls 85 of the 216 planned forms `other`; a new
  classifier `rspKindX` and discipline `StackDisciplineX` cover them, with
  `StackDiscipline p → StackDisciplineX p`, so the old step1 headlines stay derivable and their
  files unchanged. An indirect `jmp` is admitted only directly after a push, a pop or a small `rsp`
  access (the `pop; jmp *%reg` tail-call shape), the cheapest sound rule. Rejected: editing
  `KR/Lift/Kinds.lean` in place; leaving the forms out.
- **When an existing statement may change.** Each round compares every theorem header and
  definition with the previous round (a statement diff; EXTEND-4 "Statement changes against round
  3" has the command and every change of round 4) and justifies each changed or removed one. The
  kinds that occurred:
  - a guard theorem that set growth makes false is narrowed to the forms that stay out
    (`not_extX_upstream_ops`, `not_extX_ymm_store`, `btc_mem_reg_not_extX`), and a feature bound
    grows with its set (`.adx` in round 4);
  - a set or dispatch definition grows by an appended disjunct or arm (`S_A`, `S_B`, `S_C`, `S_D`,
    `u2Forms`, `manualStep`), and a lemma about such a definition gains the hypothesis the growth
    needs (`xstepM_of_not_intercepted` gains `interceptMemM σ = none`, round 4 stage P3);
  - the pinned state changes by user decision (§10.6: `userInitVal`, `UserMode64.ctrs`, `faultM`);
  - a model regeneration changes a helper's signature, and the statement is restated at the fixed
    argument (27 statements gain `.Mode_64bit`, round 4 stage U1; each says what it said);
  - a statement that becomes false when the model changes is removed and replaced by a true one:
    statements of a model defect once the defect is fixed (the I-6 exactness lemmas of
    `KR/Sim/Forms/Rot816/Excluded.lean`, `model_rol8_9`, `store_ignores_upper`, `i7_store_step`;
    round 4 stage P4) and statements of the model's old behaviour (`dispatch_three_byte_error`,
    `xstep_none_legacy`, I-140);
  - the port changed bodies and the domain of `∀ [Host]` to upstream Kraken's API
    (`doc/PORT-KRAKEN-MAIN.md` and `doc/evidence/port-statements.md` give old and new text and why
    each means the same or more).

  The headers of `headline`, `headline_ext`, `headline_extX`, `headline_extM`, `RefinementFor`,
  `RefinementForM` and `R` have kept their text since they were introduced, across the port and
  all four rounds (the port changed bodies and the `Host` class, PORT-KRAKEN-MAIN §2); after the
  port, what the theorems mean changed only through the grown sets, the pinned state, and the
  model's regenerations (round 4 stages U1, P4) and lean-sail update (round 2 stage S3):
  REFERENCE.md §0 (pinned inputs) and §4.3, §4.4 here.
- **Upstream-only operations** (the port). Upstream Kraken has twelve operations the fork lacked
  (`tzcnt`, `lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, `vmovaps`,
  `vmovdqa`). At the port they were kept out of every set (`extX_not_upstreamOp`) so that the port
  changed no meaning; rounds 2–4 then proved forms of each and narrowed the guard
  (`upstreamOpB`, `not_extX_upstream_ops`) to the forms that stay out.

### 10.2 Model defects: exclude, then fix where the model is built

When the model is wrong on a form Kraken gets right (I-6, I-7, I-8), the form is first excluded
statically from the batch predicates (D-L (i), D-Q (i)). Rejected: a guarded statement (changes
the shape of `RefinementFor`) and a hand edit of the generated model (a new trusted edit). The
fix then goes where the model is built: lean-sail's fix for I-8 was vendored (round 2 stage S3),
and I-6 and I-7 are fixed in the pinned translator's patch (I-200, I-201; round 4 stage P4), from
which `scripts/regen-model.sh` regenerates `vendor/x86isa` byte for byte. The vendored model is
never edited by hand. A defect that only makes the model complete where Kraken has no step (I-9)
needs no exclusion. Where the model accesses different bytes but completes whenever Kraken has a
step (I-110), the proof relates the two stores (`wrN_one_btc`, round 4 stage P2).

### 10.3 CPU features

The model reports every CPUID feature present (§4.4). `S_xmss` keeps feature-dependent forms
out (§3.8). From round 2 stage S1 the extension sets instead **assume** the features their forms
need: this is what admits `tzcnt`, `lzcnt`, `popcnt`, BMI2 and ADX forms at all, and the price is
that a program using them is covered only on a CPU that has them (without BMI1/LZCNT the
`tzcnt`/`lzcnt` bytes silently run as `bsf`/`bsr`). The `bsr` forms assume that a zero source
leaves the destination unchanged, which AMD documents; Intel documents it as undefined, and an
Intel i7-12650H left it unchanged for `bsr r32` (a named idealisation, §3.8). Round 4 stage F
made the assumption checkable: `featuresNeeded` and one bound per batch and set
(`features_ext`, `features_extX_low`, `features_extM`, …, `KrakenRefinement/Features/`), each
bound attained. Whether to keep the assumption or return to exclusion is an open decision
(EXTEND-2, "Round 2 summary").

### 10.4 Instructions the model lacks: `xstepM`

The model has no semantics for `pshufb`, `palignr`, `pblendw`, the SHA instructions, VEX
`vmovd`/`vmovq`, `vpsrld` by an immediate and every EVEX instruction (round 3 stage U2). For
these, `KrakenRefinement/Manual/` transcribes the SDM's Operation sections, and `xstepM` runs the
model first and uses the transcription only where the model fails on an intercepted pattern.
Rejected: intercepting first, which would let a hand-written handler override a model step and
change the meaning of existing statements. Hence every model run is an `xstepM` run
(`runNM_of_runN`), `RefinementFor E S → RefinementForM E S` for every encoder and set, and
`headline_extM` adds to the existing theorems without changing them. The transcription is
trusted for `headline_extM` only and is tested, not proved: against an independent Python
transcription, the CPU, Kraken, and the FIPS 180-4 SHA-256 known answers (EXTEND-3 "Stage U2 as
landed"; the memory path of round 4 stage P3 has no independent Python reference).

### 10.5 The model's provenance

Round 4 stage U1 regenerated the model at ACL2 x86isa master `7b6e9d0703` with the legacy
three-byte maps translated (MOVBE, ADCX and ADOX now execute; `adcx`/`adox` were then proved in
stage P5), pinned the translator and its full local patch in `vendor/translator/`, and added
`scripts/regen-model.sh`, closing I-3. Stage P4 added the I-6 and I-7 fixes to that patch (TCB
items P4-a and P4-b, §4.4). Each regeneration is followed by a port of the proofs, with the
statement diff of §10.1.

### 10.6 The pinned state

Until round 4 the pin had CR4.OSXSAVE = 0 and XCR0 = 0 (D-K (a)), which nothing proved depended
on, because the model's VEX path reads neither. Round 3's hand-written VEX/EVEX handlers made
that a fidelity gap (I-131: cells proved in states where the SDM raises #UD). By user decision
(2026-12-10, D-K (c)) the pin is now the state a Linux process runs under on the reference host:
CR4.OSXSAVE = 1 and XCR0 = `0x2E7` as measured with `xgetbv`, and `faultM` models the #UD. The
other CR4 bits Linux sets are left 0, because no proved path reads them (§3.3). The headline
statements kept their text; their meaning changed through `userInitVal`. A host with another
XCR0 is another instance.

### 10.7 Tests before proofs

Each stage that added forms ran one-instruction hardware vectors for them (CPU, Kraken and the
model or `xstepM`; `test/hw/README.md`; several stage records say the vectors were written before
the proofs), and a kernel-checked witness that applies the headline to a Kraken step through the
new forms. The vectors found I-8, I-110, I-111 and I-130, and confirmed I-7 and I-9, whose
behaviour had first been read in the model's source (§7); sweep K found I-300.
