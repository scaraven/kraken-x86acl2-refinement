# Kraken ↔ x86isa refinement: design

Status: **round 3, close-out** (revised after adversarial reviews A–D, E–F and G–H).
Lean blocks in §2.1, §2.2, §3.1 and §3.3 are **quoted from compiled code**
(`KrakenRefinement/Statement/`, commit `e3f4c08`). All other Lean blocks are **sketches, not
compiled**. "Verified" means I read the cited line or ran
the cited command. "Inferred" means I reasoned about it but did not check it in code or by
running it. All evidence agents have reported (CORPUS, TOOLCHAIN, SATISFIABILITY,
ISSUE-CONFIRMATION, STATEMENT-DRAFT, SATISFIABILITY-2), and no PENDING markers remain. The
round-1 text is at `doc/evidence/fix-r1/DESIGN-r1.md`; round 2 is in git (`a6ffb1c`).
Items the user must decide are marked **DECISION NEEDED (user)**. The rest of the design
assumes my recommended option, labelled *provisional*. The round-0 text is at
`doc/evidence/fix-r1/DESIGN-r0.md`, and every change is listed in `doc/DEFENCE.md`, sections
"Amendments, round 1", "round 2" and "round 3".

Pinned inputs (as of 2026-12-07):

| Artifact | Revision | Path / evidence |
|---|---|---|
| Kraken (target) | `scaraven/kraken@f714b538` = AeneasVerif/kraken `main` 5b3a3cbd + PR #274 (branch `refinement/main-plus-274`), Lean `v4.36.0` | `kraken-refinement/lakefile.toml` requires it (since 2026-12-09; the port is `doc/PORT-KRAKEN-MAIN.md`) |
| Kraken (leanVM's fork, previous target) | `kevaundray/kraken@6930e39c`, Lean `v4.36.0` | pinned by `compose/` (parked until leanVM moves to upstream Kraken); copies in `doc/evidence/fork/` |
| Kraken (upstream, reference only) | `566929d1`, `nightly-2026-09-21` | `/home/devops/riscv-fuzz/kraken` |
| leanVM | PR #992 on #990 on #989, head `554e31c203` | `/home/devops/leanEthereum/leanVM` |
| x86isa model | ACL2 `78cd95e` → translator (**uncommitted**, §4.4) → Sail 0.20.3 → lean-sail `main` `e4745c82` (tag v10; v6 `c816ea7a` until round 2 stage S3; + `vendor/lean-sail-v4.36.patch`, the toolchain only) → post-processing T1–T4 (`scripts/postprocess_model.py`) | `kraken-refinement/vendor/x86isa`, committed in `kraken-refinement` `fc9cfe4`; `PROVENANCE` records the input sha256 `68e4d98b…` |
| Issues | reproductions of I-1 and I-2; I-4 (`.align` fill byte, Kraken #303) | `kraken-refinement/issues/`, commit `29c11ba` (I-1, I-2); `issues/3-nopalign-fill/` (I-4); `doc/evidence/ISSUES.md` |
| Corpus | leanVM recipe reproduced byte-identically (sha256 `4cd020e3…` = leanVM's pin) | `kraken-refinement/corpus/`, commit `6fcce96`; `doc/evidence/CORPUS.md` |

**After the port (2026-12-09).** The sections below were written for the fork target
`kevaundray/kraken@6930e39c` and were not rewritten. Where they name the fork pin, a fork API
(`addr_determines_offset`, a global `Layout`, total `Labels`, `straightline`) or a decision taken
before the port (the "Decided: fork `6930e39c`" line of the toolchain section, decision row D-I,
the layout listing that shows `lakefile.toml` requiring the fork), `doc/PORT-KRAKEN-MAIN.md`
supersedes them: it gives the upstream API and the old and new text of every changed statement.
D-I was decided the other way on 2026-12-09: the target moved to upstream Kraken.

All evidence the document cites is copied into the repository under `doc/evidence/` (agent
reports, review files, small probe outputs, the axiom audit). Large traces stay out of git and are
not cited.

---

## 0. Overview for human reviewers (no Lean needed)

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
mode.

**First results, before any proof** (§7; reproductions in `kraken-refinement/issues/`).
- **I-1, confirmed, in two halves (corrected after the hardware test, §7).** Kraken lets
  `ret`, `call` and `jmp` transfer control to *non-canonical* addresses (the top bits not a sign
  extension of the highest implemented address bit). Lean proofs on both the fork and upstream
  Kraken show `ret` and `jmp` reaching such an address. The model faults on the same bytes, and
  so does real hardware: #GP at the branch instruction. That half is a genuine Kraken bug.
  As a consequence, leanVM's XMSS theorem "proves" a return to any 64-bit address `retAddr`,
  although hardware faults for non-canonical ones. The other half, RSP becoming non-canonical
  after `ret`/`pop`/`push`, is **not** a Kraken bug: hardware only faults (#SS) on a later
  stack access, which Kraken's `dmem` check already rejects. x86isa is stricter than hardware
  there, and the theorem must still carry the condition because it is stated against x86isa.
  The fix is a user decision (§8, D-A). Until then the theorem carries an explicit "successor
  addresses are canonical" condition (§2.1, §2.5).
- **I-2, confirmed by running LLVM.** leanVM's ELF witness gives `xmss_verify` and `wots_leaf`
  a layout that differs from the linked ELF after an empty alignment directive. User decision
  D-B.
- **I-4, confirmed (Kraken #303).** `.align a, p` with a fill byte `p` other than 0x90 is a
  no-op in Kraken, but GNU `as` fills the gap with `p` repeated and the CPU executes those
  bytes (`00 00` is `add %al,(%rax)`). Kraken side proved in Lean, model executed, native run.
  Such forms are to be excluded from every proved set (`NopAlignFill`, §4.3; no statement uses
  it yet, so a chosen `S` must be disjoint from it); leanVM's ingest never emits them.

**Extension: signals and the red zone (§3.9).** `RefinementSigFor W` is a variant of the theorem
in which an asynchronous environment (a signal handler) may overwrite the `W` bytes below the
128-byte red zone before every Kraken step and after the last one. The implication from `step_sim` is proved
(`refinementSig_of_stepSim`; with `step_sim` proved for the leanXMSS set, `headline_sig` gives
the variant for `S_xmss`, §6.7), and two
small witnesses show that it separates red-zone-safe code from code that keeps live data below
the red zone (Kraken #92).

**Evidence so far (tests, not proofs).** An executable re-implementation of the relation as now
written is satisfied by real code (§5.6). On the fork and the v4.36 model, 25 programs, including
leanVM's `keccak_f` and `Hasher::update`/`finalize` (which call through GOT slots), ran in
lockstep:
- 524 runs from the literal CPL-3 start state, under three choice sources and random start
  states;
- R, `Frame`, `SameDom` and `CanonSucc` held at every one of 138,033 Kraken steps (138,148 model
  steps);
- every final state met an independent Python postcondition.

Three further deliberate tests (I-1 ×2, C-10) behaved as predicted. These are runs, not proofs.
The bytes came from GNU `as`. The checker is a hand transcription of R in the harness, checked
by mutation but not yet linked to the compiled `Statement/` (§5.6). §5.1 lists which hypotheses
are kernel-proved, which tested, and which missing. Every instruction in the leanXMSS,
leanSPHINCS and DA verifiers is in the shared slice at mnemonic level (§5.4).

**Proved since (§6.6, §6.7).** `step_sim` is proved for `S_xmss`, a set that covers all 1819
instructions of the eight leanXMSS functions, so the refinement theorem holds for every program
over it (`headline`, `KrakenRefinement/Headline.lean`; `doc/evidence/headline.md`). For six of the
eight functions its program and layout conditions are discharged at the layout of an ELF this
project linked from leanVM's assembly text (not a leanVM-built binary); for xmss_verify and
wots_leaf the layout condition is false (I-2). What remains for a user is a matching start state
(shown possible for six synthetic entry states) and a Kraken proof under `step1C`; no leanVM proof
has yet been carried through the lifting lemma (G4a; the generic lift `headline_step1` exists,
`doc/evidence/lift.md`). The statements stay provisional on D-A,
D-D, D-E and D-F.

**Since 2026-12-08 (stages ELF, LIFT, HW, COMPOSE; §6.6).** The paragraph above describes leanVM
PR #990 at ae850bda and stays true for it. At the PR's later head 3a2085219b (six functions, 1,624
instructions; wots_leaf and LayerSignature::read inlined into xmss_verify) the same theorem shape
holds over `S_xmss3a20 = S_xmss ∨ MovMI32` (`headline_990`), and `ProgIn` and `Encodable` are
discharged for xmss_verify and its five callees together (`verifyHost`) at the layout of the ELF
leanVM's own link recipe builds (`doc/evidence/claimE.md`); I-2 does not arise there. A leanVM
proof has been carried through the lift: `compose/` composes leanVM's `verify_correct` and its five
callee contracts with `headline_990_ret` (`verify_refines`, `verify_model`, `<f>_refines`) and
proves model runs to the return from synthetic start states for memcpy, memset, keccak_f and
xmss_verify (`*_reached`; `doc/evidence/compose.md`). `DomMargin` and a canonical return address
stay hypotheses of the composed theorems. The model was also run against this machine's CPU
(`doc/evidence/hw-model.md`): no common-mode error on the inputs run, and I-6 confirmed on
hardware.

**What it does not cover.**
- **Bugs that Kraken and x86isa share.** Only hardware testing can catch these. (Since stage HW,
  `doc/evidence/hw-model.md` runs the model, Kraken and one AMD Zen 4 CPU on the same
  one-instruction inputs; it found no shared bug on those inputs. That is testing evidence for
  the inputs run, not a proof.)
- **Places where Kraken is too cautious.** These are cases where Kraken says "fails" or
  "unknown" and x86 defines the outcome. That is later work (progress and precision).
- **Instructions outside the shared slice.** Examples: PSHUFB, SSE floating point, AVX-512.
  An explicit hypothesis excludes them.
- **Errors in the Kraken parser that map assembly text to the wrong instruction.** The
  general theorem cannot see these. Only the per-binary byte check and an encoder-versus-
  assembler test can (§4.3).
- **The parts we trust.** These are listed in §4: R, the user-mode configuration, the
  generated model and its toolchain, the ELF loader model, and the idealised process.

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

**Claim G** (general, the theorem) says: for every program `p` in the supported set, x86isa
running `encode(p)` realises Kraken's semantics of `p`. The encoder cannot make Claim G false,
because the theorem itself checks the encoder's bytes against x86isa. **Claim E** (per binary)
adds a check that the shipped ELF holds exactly those bytes. Once Claim E exists (milestone
M7), rustc, the assembler, the parser and leanVM's Python checkers drop out of the trusted
base. Until then they stay trusted, exactly as they are today.

---

## 1. The two semantics as they really are

### 1.1 Kraken: the fork (target) and upstream (reference)

Line numbers below are for upstream `566929d1` unless they cite a `doc/evidence/fork/` file. The two
revisions agree on everything in this subsection except the fork differences listed at its
end.

**State.** `MachineState = {data : MachineData, pc : Int64}` (`Kraken/X64/Semantics.lean:372-374`;
fork `Semantics-fork.lean`, same shape). `MachineData` (`:345-351`) has
`regs : Reg64s` (16 `UInt64`), `zmms : RegZmms`, `status : StatusFlags` (`cf pf af zf sf of`,
`:334-341`), `df : Bool`, and `dmem : ExtHashMap (BitVec 64) UInt8` (`:343`, `Kraken/Mem.lean:21`).
There are no control or segment registers, and **code is not in memory**.

**Programs and layout.** A `Program` is a `List Directive`. A directive is `instr`, `label`,
`byteArray`, or `word bytes e` (`Kraken/Layout.lean:19-29`). Every `instr` has size at least 1
(`instrSize_pos`, upstream `Layout.lean:47-50`, fork `Layout-fork.lean:40-43`). That includes
the alignment pseudo-instruction `.nopalign`, whose semantics is `next s`
(`Syntax.lean:246`, `Semantics.lean:947`). `Executable.addrOf n` is `start + Σ sizes before n`,
wrapping in `Int64` (`Layout.lean:173-174`).

**Fetch.** `directivesAtAddress a` (`Layout.lean:153-155`) returns the first maximal run of
directives at address `a`. `Executable.step` (`Semantics.lean:1096-1097`) interprets that run
(`Directives.interp`, `:1065-1071`). Three consequences follow, all verified:
- A pc that is no directive's address gives `[]`, which is a **no-op step** (state unchanged).
- Labels, an empty `byteArray` and `word 0` are inert. A non-empty data directive is
  `.unimplemented`, hence `False` (`:1053-1063`).

**Effects.** `Effects.All post` (`Kraken/X64/OmniSemantics.lean:15-27`) is demonic:
- `done` gives `post`;
- `unimplemented`, `gp_unaligned`, `nonmem_load` and `nonmem_store` give `False`;
- `undefined k` gives `∀ v, (k v).All post`;
- `require_*` passes through.

Upstream also has `resolve_label`, which is `False` on failure. Upstream defines
`step1 e s post := (e.step s .done).All post` at `OmniSemantics.lean:74-76`.

**Memory.** `load` (`Semantics.lean:423-430`) and `store` (`:451-456`) need `Mem.loadInt` at
the same address and width to succeed; otherwise they go to `nonmem_*`, which is `False`.
Only `store` (`:455`) and `storeAvx` (`:465`) build a new `dmem` (reviewer C traced every
writer). So **`dom dmem` is invariant**, and a successful step touches only `dom dmem`.
Addresses wrap at 2^64 (`Mem.lean:23-24`).

**Control transfers have no canonicity check.** Verified in both revisions:
- `jmp`: `tgt.interp … jmp (.ofBitVec a)`.
- `call`: pushes, then `jmp (.ofBitVec a)`.
- `ret`: loads 8 bytes at rsp, then `jmp (.ofBitVec ra)` with rsp increased by 8.
- `push`/`pop`: move rsp by the operand width.

Locations: upstream `Semantics.lean:934-944` and `push`/`pop` near `:650`; fork
`Semantics-fork.lean:636-644, 931-941`. This is issue I-1 (§7).

**rep.** `repeatString` (`Semantics.lean:629-635`) runs all `count` iterations in **one** step.
With address size 32 and count 0, the write-back of rcx and the pointers is `undefined` (`:636-645`).

**Eventually** (`Kraken/OmniSemantics.lean:13-21`) is inductive, so it means total correctness.
`Executable.eval` (`Semantics.lean:1101-1118`) is a hash-resolving interpreter for tests, not
the semantics.

**Fork differences** (`doc/evidence/fork/`, fetched with `gh api … ?ref=6930e39c`):
- `class Layout (Instr Const)` is **not program-indexed** (`Layout-fork.lean:40-43`). There is
  **no `WellFormedLayout`**, and so no `no_overflow` and no `unique_labels`
  (`grep -n 'WellFormed\|no_overflow' Layout-fork.lean` finds nothing).
- `class Labels` has a total `label` and a `gotSlot` (`Semantics-fork.lean:467-470`).
  `Executable.labels e slots` resolves a label to the *first* matching directive, and to
  `-1` if there is none (`:1078-1081`). There is no `resolve_label` effect.
- `step1 [Layout] [labels : Labels] e s post` (`Kraken_X64_OmniSemantics.lean:36-38`) takes
  `Labels` as a free instance.
- `class Host` (`Kraken_X64_WP_Host.lean:24-30`) bundles `prog`, `layout`, `gotSlot` and
  `addr_determines_offset`, and it fixes the instances: `Layout := Host.layout` and
  `Labels := Executable.labels Host.exe Host.gotSlot` (`:32, :38`). This plays the role of
  upstream's `WellFormedLayout`: two directives at one address have the same offset.
- `Placed` is defined in leanVM, not in the fork (`formal/elf/Elf/X64/Basic.lean:94`).

### 1.2 The generated x86isa model (vendored, post-processed)

**Line numbers** (review F-8). Unless marked *vendor*, model line numbers in this document refer
to the v4.29 checkout `sail-x86-from-acl2/lean/Out`. The vendored copy
(`kraken-refinement/vendor/x86isa/Out`, which the proofs import) is shifted by T1/T2, usually by
1–7 lines. Examples: `SailM` vendor `Defs.lean:358` (v4.29 :351); RET fault vendor
`Subroutine.lean:206`, CALL `:123`; jump checks vendor `JumpAndLoop.lean:103, 232, 375`;
`add_to_sptr` vendor `DecodingAndSpecUtils.lean:150-158`; the catch vendor `Main.lean:107`. The
frozen `Statement/` cites vendor lines only.

**Monad and state.** After post-processing step T2, `abbrev SailM := PreSailM RegisterType
SailChoice.src exception`. Here `@[nospecialize] class SailChoice where src : ChoiceSource`,
and every module opens `variable [SailChoice]` (`scripts/postprocess_model.py`, T2). So the
model is **generic over the choice source**, as settled decision 3 asked.
`PreSailM … := EStateM (Sail.Error ue) (SequentialState RegisterType c)` (lean-sail
`ConcurrencyInterfaceV1.lean:109-110`). `SequentialState` (`:101-107`) holds `regs`
(`ExtDHashMap`), `choiceState`, `mem : ExtHashMap Nat (BitVec 8)`, `tags`, `cycleCount` and
`sailOutput`.

**Registers.** `Register` and `RegisterType` are at `Out/Defs.lean:262-345`. Some details:
- EFER is `msrs[0]` (`Out/Main.lean:41-45`).
- `readReg` throws `Unreachable` on an absent key (`ConcurrencyInterfaceV1.lean:173-176`).
- CPL is the RPL of `seg_visibles[1]` (`Out/DecodingAndSpecUtils.lean:512-517`).

**Errors are exceptions.** These all throw:
- `x86_model_error` and `x86_fault` (`Out/Prelude.lean:48-56`);
- `readByte` on a missing key, with `OutOfMemoryRange` (`ConcurrencyInterfaceV1.lean:218-222`).
  `writeByte` does not throw: it inserts the key (`:194-196`), so a model store never fails, and
  `Frame` is what excludes stores outside `L` (hardware check: doc/evidence/hw-model.md);
- `readReg` on an absent register (`Unreachable`);
- the 51 `assert`s (`Assertion`);
- two `throw Error.Exit` (`Bit.lean:444`, `PushAndPop.lean:258`, per reviewer C);
- SYSCALL (`OpcodeExt.lean:208`).

`sailThrow` appears on 11 lines of `Out/*.lean`: 10 call sites plus its definition. The only
catch is `sailTryCatchE` in the hand-written `x86_run_halt` (`Out/Main.lean:106`), and the
step does not reach it. Nothing reachable from `x86_fetch_decode_execute` writes `ms_reg` or
`fault_reg`. Only `initialize_registers` in the root `Out.lean:45-46` writes them. So **`.ok`
means success**: no fault, no model error, no stub, and every byte read was loaded.

**The step.** `x86_fetch_decode_execute` (`Out/Step.lean:12551-12657`):
- If `ms` or `fault` is set, it is a no-op (`:12552-12553`).
- Otherwise it fetches byte by byte through `rme08` at `signExtend temp_rip 64`, then
  dispatches through `one_byte_opcode_execute`. Reviewer D measured that function at 381,796
  term nodes, a chain 255 levels deep.

**Instruction and stack pointer.**
- `read_rip` truncates to 48 bits, and `write_rip` sign-extends (`Prelude.lean:428-429`,
  `RegisterAccessors.lean:43-44`).
- `add_to_iptr` model-errors on a non-canonical next RIP (`DecodingAndSpecUtils.lean:63-70`).
- `add_to_sptr` model-errors on a non-canonical new RSP (`:149-157`). PUSH, POP, CALL and RET
  go through it. **This is stricter than hardware** (native test, §7 I-1: `ret $0x2000` leaving
  RSP non-canonical does not fault; the next `push` raises #SS). x86isa's own doc string for
  `add-to-*sp` calls the check a deliberately "safe" choice because the manuals are unclear.
- RET faults with #GP on a non-canonical return address (`Out/Subroutine.lean:196-206`).
  Indirect CALL does too (`:113-123`).
- Jumps check that the target is canonical (`Out/JumpAndLoop.lean:102, 231, 374`).

**Memory keying** (path verified by reviewer C and by me):
1. `rme*`/`wme*` call `ea_to_la`, which checks the start address against 64-bit canonicity
   (`Segmentation.lean:105-106`).
2. `rml*` truncates to 48 bits (`TopLevelMemory.lean:52-53`; `rml_size` also checks the last
   byte, `LinearMemory.lean:1166`).
3. `rb`/`wb` (`Prelude.lean:1057-1106`) check each byte with
   `canonical_address_p (toInt addr + offset)`. In app-view the key is
   `zeroExtend (mask_signed 48 addr + offset) 52`, i.e. **`(a + offset) mod 2^48`** as a `Nat`.
   The loop range `[0:n-1]i` is inclusive (`Sail/IntRange.lean:1, 11`).

**Undefined values.** `undef_flg` → `undef_read` → `undefined_nat` → `choose .nat`
(`RegisterReadersAndWriters.lean:352-360`). `choose` applies `c.choose` and `c.nextState` to
`choiceState` (`ConcurrencyInterfaceV1.lean:132-135`).

**rep** (`Out/String0.lean:50-56, 88-94`). With an F3 prefix and a non-zero counter, a step
does one iteration, decrements the counter and holds RIP. When the counter is 0, the step only
writes RIP. So a count `c` takes **`c + 1` steps**.

**Module count.** 76 modules in `Out/` plus the root `Out.lean` (verified with `ls … | wc -l`).
Round 0 wrongly said 83.

---

## 2. The theorem (fork-shaped)

### 2.1 Vocabulary (compiled)

**Source of truth: `kraken-refinement/KrakenRefinement/Statement/` (commit `e3f4c08`).** It builds
under `lake build` (195 jobs) with no `sorry`, and every theorem in `Statement/` depends only on the standard
axioms. The round-3 audit (`doc/evidence/stmt-work/AxiomsAll.lean`, output `axioms-all.out`) walks
every theorem constant declared in a `KrakenRefinement.Statement.*` module: 209 constants,
including the 50 declared theorems, private helpers and compiler-generated equation lemmas. None
uses an axiom outside the standard three. (Round 2's "35 theorems" was the public list in
`axioms.out`.) The blocks in §2.1, §2.2, §3.1 and §3.3 are quoted
verbatim from that code. Where this document and the code disagree, the code wins. The other Lean
blocks (§3.8, §4.3) are still sketches, not compiled. Every change the compiler forced on the
round-1 sketches is listed in `doc/evidence/STATEMENT-DRAFT.md` §"Every place". The main ones:
- `R.regs` was ill-typed; it is now `gprGet?`, one clause per GPR (E-6);
- the encoder is an explicit parameter `E : Encoder` (provisional, §4.3);
- `Encodable` includes the length check, and `ProgIn` excludes `PopToRsp` (§2.5);
- `userInit` is a dependent function `userInitVal`, with no hash map in the specification;
- `UserMode64` dropped `∀ r, r ∈ σ.regs`, because the other clauses cover every register;
- `RTotalStatement` gained `CodeConsistent` (E-5) and `Nonempty SailChoice.src.α` (new: an empty
  choice-state type admits no model state at all).

`KrakenRefinement/Statement/Defs.lean`:

```lean
section Model
variable [SailChoice]

/-- A state of the x86isa model, for the ambient choice source. -/
abbrev XState := SequentialState RegisterType SailChoice.src

/-- One successful x86isa step. It calls `x86_fetch_decode_execute` directly, never
`x86_run_halt`, because only the latter catches exceptions (vendor `Out/Main.lean:107`). -/
def xstep (σ : XState) : Option XState :=
  match (Out.Functions.x86_fetch_decode_execute ()).run σ with
  | .ok () σ' => some σ'
  | .error _ _ => none

/-- `n` successful model steps. -/
def runN : Nat → XState → Option XState
  | 0, σ => some σ
  | n + 1, σ => (xstep σ).bind (runN n)

end Model

/-! ## Addresses -/

/-- App-view memory key of a linear address: its low 48 bits (`Prelude.lean:1057-1106`). -/
def memKey (a : BitVec 64) : Nat := a.toNat % 2 ^ 48

/-- A canonical 64-bit address: bits 63..47 are all equal. -/
def Canonical (a : BitVec 64) : Prop := (a.setWidth 48).signExtend 64 = a

instance : DecidablePred Canonical := fun _ => inferInstanceAs (Decidable (_ = _))

/-- Kraken's stack pointer. -/
def rspOf (d : MachineData) : BitVec 64 := d.regs.get64 .rsp

/-! ## The Kraken side: the strengthened step and the instruction-set hypothesis -/

/-- PROVISIONAL (D-A option (a)): the Kraken successor has a canonical pc and rsp. Kraken itself
never checks this (issue I-1), while x86isa faults or model-errors. -/
def CanonSucc (s' : MachineState) : Prop :=
  Canonical s'.pc.toBitVec ∧ Canonical (rspOf s'.data)

instance (s' : MachineState) : Decidable (CanonSucc s') := inferInstanceAs (Decidable (_ ∧ _))

/-- The two states have the same data-memory domain. -/
def SameDom (s s' : MachineState) : Prop := ∀ a, a ∈ s'.data.dmem ↔ a ∈ s.data.dmem

/-- `pop` into (a sub-register of) `rsp`. Excluded from every statement: the model checks the
intermediate `rsp + w`, which `CanonSucc` cannot see, so `step_sim` is false for this form
(review r2-E A-1; Kraken side `Witness.popRsp_step1C`, model side executed). -/
def PopToRsp : Instr → Prop
  | .regular _ _ (.pop (.reg r)) => r.base = .rsp
  | _ => False

/-- Every instruction of `p` is in `S` and is not an excluded form. -/
def ProgIn (S : Instr → Prop) (p : Program) : Prop :=
  ∀ (k : Nat) (i : Instr), p[k]? = some (.instr i : Directive) → S i ∧ ¬ PopToRsp i

section HostSection
variable [Host]

/-- PROVISIONAL (D-A (a)): Kraken's step under `Host`, strengthened by `CanonSucc`. -/
def step1C (s : MachineState) (Q : MachineState → Prop) : Prop :=
  step1 Host.exe s (fun s' => Q s' ∧ CanonSucc s')

end HostSection
```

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

/-- `R` pins the Kraken state, given the data-memory domain. -/
def RDeterminesStatement (E : Encoder) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s₁ s₂ : MachineState) (σ : XState),
    R E hints s₁ σ → R E hints s₂ σ → SameDom s₁ s₂ → s₁ = s₂

/-- Kraken's `step1` is conjunctive in its postcondition (review r2-E E-2 (3)). -/
def Step1ConjStatement : Prop :=
  ∀ [Layout] [Labels] (e : Executable) (s : MachineState) (Q Q' : MachineState → Prop),
    step1 e s Q → step1 e s Q' → step1 e s (fun x => Q x ∧ Q' x)

/-- Non-vacuity of `R`: every reasonable Kraken state has a model partner. `CodeConsistent`
is review r2-E E-5's fix; `Nonempty` is needed because a choice source may have an empty
state type, and then no model state exists at all. -/
def RTotalStatement (E : Encoder) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState),
    Nonempty SailChoice.src.α → Encodable E hints → CodeConsistent E hints →
    (∀ a ∈ s.data.dmem, Canonical a) → Canonical s.pc.toBitVec →
    CodeDisjoint E hints s.data.dmem → ∃ σ, R E hints s σ
```

**Proved** (same file and siblings; standard axioms only):

| Theorem | Content | File |
|---|---|---|
| `refinement_of_stepSim E S : StepSimFor E S → RefinementFor E S` | induction on `Eventually`, via `runN_trans`, `frame_refl`, `frame_trans` (needs `SameDom`), `sameDom_trans` | `Main.lean:158` |
| `rDetermines E : RDeterminesStatement E` | R + R + `SameDom` give equal Kraken states | `Main.lean:231` |
| `step1_conj : Step1ConjStatement` | from `Effects.all_and` | `Main.lean:84` |
| `eventually_step1C_of_inv` | `Eventually (step1 Host.exe) post s` plus a per-step invariant that re-establishes itself with `CanonSucc` gives `Eventually step1C post s` (§2.5) | `Main.lean:90` (kept; its invariant must hold forever, which review G-1 showed is unusable for a callee) |
| `eventually_step1C_of_inv_until` (round 3) | the same with the weaker hypothesis `Inv s → ¬ post s → …`: the invariant need only hold until `post` (review G-1). This is the route for leanVM (§2.5). | `Main.lean:107` |
| `leaf_eventually_step1C` | `Eventually step1C` for `push %rbx; pop %rbx; ret` under a concrete hand-made `Host` | `Witness.lean:173` |
| `popRsp_step1C`, `popRsp_intermediate_not_canonical` | the `pop %rsp` residual (§2.5) | `Witness.lean:227, 244` |
| `userMode64_userState c` | the literal `userInit` state satisfies `UserMode64`, for every `[SailChoice]` | `UserInit.lean:54` |
| `memKey_inj`, `getElem?_toDMem`, `getElem?_toXMem`, `memAgree` | region-built memories (§5.2) | `MemSpec.lean` |
| `refinementSig_of_stepSim W E S : StepSimFor E S → RefinementSigFor W E S` | the red-zone/signal variant follows from `step_sim` for every window `W` (§3.9) | `RedZone.lean:352` |
| `refinement_of_refinementSig`, `refinementFor_of_refinementSig_zero E S : RefinementSigFor 0 E S → RefinementFor E S` | for every `W` the variant gives `RefinementFor`'s conclusion from `Eventually (step1H W) (PostH W post)`; at `W = 0` it implies the original statement (§3.9) | `RedZone.lean` |
| `sigRun_final`, `envOK_id`, `envFF_ok`, `envFF_at` | a run's final states are `R`-related; the identity and a 0xFF-writing environment are admissible for every `W`, and the latter writes 0xFF at every mapped clobberable key (§3.9) | `RedZone.lean` |
| `eventually_step1H_mono` | `Eventually (step1H W') (PostH W' post)` implies it for every `W ≤ W'` (§3.9) | `RedZone.lean` |
| `reach_store`, `not_reach_stuck` | `Reach` holds for a real successor and fails from a stuck state (§3.9) | `Witness.lean` |
| `redzone_safe`, `redzone_unsafe_step1C`, `redzone_unsafe_small`, `redzone_unsafe_not_step1H`, `redzone_unsafe_not_postH` | non-vacuity of `step1H W`: red-zone code is safe for every `W < 2^64 - 127` (tight: at `W = 2^64 - 127` the window reaches `rsp - 1`); code using `rsp-200` is safe under `step1C` and for `W < 65`, unsafe for every `W ≥ 65` (§3.9) | `Witness.lean:493-591` |
| `alignPad_length`, `alignGap_lt` | the `.align` padding convention has the requested length (§4.3) | `Align.lean` |

**Open:** `StepSimFor` (M5/M6). `RTotalStatement` is proved (`rTotal`, stage D0).

The final target is `StepSimFor SupportedTarget`. `SupportedTarget` is a decidable
enumeration of encoding forms in a reviewed file (§3.8), and it is frozen with the statement.
Program-level results can use any `S` already proved (D-D).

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
`[Host]`. Under the provisional D-A it needs `Eventually step1C …`, which is an extra leanVM
obligation (§2.5).

### 2.3 Hypotheses, one by one

| Hypothesis | Why it is needed | What breaks without it |
|---|---|---|
| `[Host]` | It fixes the layout and labels that `step1` uses, and `addr_determines_offset` makes one instruction sit at one address. | A layout with an instruction of size `2^64` would run two directives in one Kraken step. |
| `ProgIn S Host.prog` | Restricts to the instructions proved, and always excludes `PopToRsp` (§2.5). Exclusions are hypotheses, never `sorry`. | PSHUFB: Kraken defines it, and x86isa model-errors (REGEN item 18). |
| `Encodable E hints` (`E` the encoder, a parameter until the verified encoder exists) | Every instruction encodes to exactly `instrSize k` bytes at its address, and every address from the first byte to one past the last is canonical (`CodeFits`, §3.1). | R's code clause would have no bytes to name. Code ending at `0x7FFF_FFFF_FFFF` fails in `add_to_iptr`. |
| `R hints s σ` | The relation (§3). | — |
| `step1C s Q`, `Eventually step1C post s` | What Kraken proved, plus `CanonSucc` (provisional D-A). | Without `CanonSucc` the statement is **false**: see §2.5. |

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

### 2.5 The canonical-successor gap (reviews A-1, C-1) — **DECISION NEEDED (user)**: D-A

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
| (a) Side condition `CanonSucc` | Theorem over `step1C` (§2.1). | Not measured; G4a (M3) measures it. Lower bound, if G4a succeeds through `eventually_step1C_of_inv_until`: leanVM keeps its ~300 `Eventually (step1 …)` lemmas and proves one inductive canonicity invariant per function, re-established at every program point (which return-address slots hold canonical values, the frame offset at each pc, that no store overwrites them), plus canonical-stack, canonical-`retAddr` and canonical-code hypotheses on the top theorems. Upper bound, if it does not: about 300 statements and the fork's step tactics change. **Update (stage LIFT):** the generic lift `eventually_step1C_of_step1` (`doc/evidence/lift.md`) removes the per-function invariant. leanVM's `step1` lemmas stay as they are; what is left is the hypotheses of `headline_step1`: `ProgIn` and `Encodable` as before, a kernel-decided `stackCheck` per program, a start state with `rsp` within 4 KiB of mapped memory (`StackNear`) and an address-space margin (`DomMargin`), and a postcondition with a canonical pc and rsp (a canonical return address). Not yet measured on a leanVM proof. **Update (stage COMPOSE, 2026-12-08):** measured on leanVM's proofs at 3a2085219b (`doc/evidence/compose.md`): no line of leanVM's proofs changed; `stackCheck` passes in the kernel on the six programs and on `verifyHost`; a mapped rsp follows from leanVM's `StackOk`; `DomMargin` and a canonical return address are not implied by leanVM's preconditions and stay hypotheses of the composed theorems, shown satisfiable on synthetic start states. | Sound and honest. The obligation is visible. It does not fix Kraken. |
| (b) Weaker conclusion | Disjunction: "R-related good state, or x86isa raised a canonicity fault at a transfer or stack update". | None for leanVM. | Weak. It lets every leanVM result say "or it faulted". **Not recommended.** |
| (c) Fix Kraken | Report to Kraken (fork and upstream): non-canonical targets and rsp go to `False`/`unimplemented`. State the theorem against the fixed revision with plain `step1`. | A Kraken PR and fork bump, plus the same canonicity facts in leanVM. If the old `step1` stays available next to the fixed one, the same lifting lemma applies and the leanVM cost equals (a)'s; if it is replaced in place, the facts go inside leanVM's existing proofs (*inferred*). | The principled fix. Kraken becomes sound here. Timing depends on others. |

**Recommendation (round 3):** (a) as the provisional default, which the rest of this document
assumes, and report I-1 to Kraken anyway so that (c) can follow. (a) is sound whatever the cost
turns out to be. The choice between (a) and (c) does **not** rest on cost, because the same
canonicity facts are needed either way. It rests on timing and on who owns the fix. (Round 1
recommended (c) as the end state. Round 2 switched to (a) on a cost argument that round 3 withdraws;
see below.) A simpler `CanonSucc` (canonical pc and rsp in *every* successor) is
stronger than strictly needed: `mov rsp, X` with a non-canonical X does not fault on x86. It
costs nothing for real programs, though, and it is easy to discharge. The precise variant
(rsp only after push, pop, call and ret) is the alternative if leanVM objects.

**Which half is whose (hardware test, §7 I-1).** `CanonSucc` has two conjuncts with different
standing. *Canonical pc* covers a real Kraken over-approximation: hardware raises #GP at a
near branch to a non-canonical target, and Kraken steps. *Canonical rsp* covers only an x86isa
over-strictness: hardware leaves a non-canonical RSP alone until the next stack access, and
Kraken then fails too, because a non-canonical address is never in a canonical `dmem`. The rsp
conjunct, and the `pop %rsp` exclusion below, are therefore **artefacts of the reference model**,
not of Kraken. They stay because the theorem is stated against x86isa. Removing them would need
a TCB edit to the model's `add_to_sptr` (check canonicity at the access, not at the update),
which is not proposed now. Option (c) fixes only the pc half: the Kraken report should ask for
a canonicity check on branch targets, not on RSP updates.

**Residual: `pop %rsp` (review E A-1; an x86isa artefact, see above).** `CanonSucc` looks at the *final* rsp. The model checks
the *intermediate* rsp + 8 in `add_to_sptr` (vendor `DecodingAndSpecUtils.lean:150-158`), and
for `pop %rsp` the final rsp is the popped value (fork `Semantics-fork.lean:640-644`). With rsp =
`0x0000_7FFF_FFFF_FFF8` and `0x1000` stored there, `step1C` holds and the model throws. **Confirmed on both sides:** in Lean,
`popRsp_step1C` proves `step1C` for exactly this state, and `popRsp_intermediate_not_canonical`
shows that rsp + 8 is not canonical (`Witness.lean:227, 244`). The model run
(`doc/evidence/stmt-work/XPopRsp.out`, round-0 harness state) gives `:NON-CANONICAL-STACK-ADDRESS`, with
`pop %rsp` from rsp = 0x1000 as the passing control. **Decision taken (STATEMENT-DRAFT; I agree):
exclude the form, not change `CanonSucc`.** `PopToRsp` (any `pop` whose destination has base
`rsp`, every width) is excluded inside `ProgIn`, so it applies for every `S` (§2.1). The precise
alternative needs the pre-state (`Canonical (rsp + w)`), which a successor-only `CanonSucc`
cannot express, and it would add a data-dependent obligation to every leanVM step for a form
rustc does not emit. More generally, *`CanonSucc` suffices for form F* is a per-form obligation,
checked when F enters `targetForms` and recorded in `Supported.lean`.

**The cost of (a) and (c)** (reviews E-2, G-1, H-3, H-11). **Not measured; G4a measures it.**
**Update (stage LIFT):** the lower bound below is superseded. The generic lift
(`eventually_step1C_of_step1`, `doc/evidence/lift.md`) needs no per-function invariant; it
leaves the hypotheses of `headline_step1` (item 2 below and the D-A decision row). The text
below is the cost as estimated before stage LIFT.

- `step1C` is a different transition relation. leanVM has about 300 `Eventually (step1 …)`
  statements (304 by reviewer E's grep over leanVM `formal`), and the fork's step tactics are
  keyed on `step1`. leanVM's top theorems also gain hypotheses (a canonical stack range, a
  canonical `retAddr`, code at canonical addresses), because nothing in `Xmss.lean:154-169`
  implies them.
- **Lifting lemmas** (proved, `Main.lean`):
  - `eventually_step1C_of_inv` asks the invariant `Inv` to be re-established by *every* step,
    forever. Review G-1 showed that this is unusable where it matters: after `post` (e.g. `pc =
    retAddr` in the caller) the run continues in code the lemma knows nothing about, and
    `verify_correct`'s `retAddr` is unconstrained. It is kept, but is not the route.
  - **`eventually_step1C_of_inv_until`** (round 3, from reviewer G's compiled proof) only asks
    `Inv s → ¬ post s → step1 Host.exe s Q → step1 Host.exe s (Inv ∧ CanonSucc)`. It turns
    leanVM's existing `Eventually (step1 Host.exe) post s` plus `Inv s` into `Eventually step1C post s`.
    It has the standard three axioms only (`doc/evidence/stmt-work/axioms-all.out`).
- **What `Inv` must say.** Reviewer E: to give `CanonSucc` after `ret`, after `jmp`/`call` through
  a register or GOT slot, and after arithmetic on rsp, `Inv` must say which stack slots hold
  canonical return addresses, the frame offset at each pc, and that no store overwrites a
  return-address slot. That is an inductive safety invariant per program point, including memory
  safety of stores through pointers: **a second proof about each function**, not a fact per
  instruction form.
- **Range:**
  - lower bound (G4a succeeds through the `_until` lemma): one such invariant per function, plus
    the top-level hypotheses, with the ~300 lemmas untouched;
    stage LIFT came in below this bound: the invariant is built once, generically, and leanVM
    owes only the top-level hypotheses of `headline_step1` (`doc/evidence/lift.md`);
  - upper bound (it does not): about 300 statements and the step tactics change.
- **(c)** costs the same facts. It equals (a) if the old `step1` stays available next to the fixed
  one, because the same lifting lemma then applies. If the fixed `step1` replaces it in place, the
  facts go inside leanVM's existing proofs (*inferred*, not shown).

Evidence so far:
1. `leaf_eventually_step1C` (`Witness.lean:173`, proved) gives `Eventually step1C` for
   `push %rbx; pop %rbx; ret` under a concrete hand-made `Host`, from rsp = 0x7FFF_0000_1000 with
   return address 0x401100. It is proved by three direct steps, **not** through a lifting lemma, so
   neither lemma's hypothesis has a witness yet. **Limits:** concrete values; the layout is
   hand-made, not ELF-derived; the proof is not in leanVM's style.
2. Guard **G4a** (M3, before the freeze) remains. It proves `Eventually step1C post s` for a
   corpus leaf (`memcpy`) from a plain `Eventually (step1 Host.exe)` proof **via
   `eventually_step1C_of_inv_until`**, records the lines changed, and so gives D-A a measured cost.
   Re-deriving `leaf_eventually_step1C` through the `_until` lemma is its first step.
   Stage LIFT did that generically (`leaf_eventually_step1C_generic`, `doc/evidence/lift.md`):
   the invariant is built once, for every program that passes `stackCheck`, so leanVM's
   `step1` proofs need no change. What remains is composing one of them with `headline_step1`.
   Stage COMPOSE did that at leanVM 3a2085219b (`verify_refines`, `<f>_refines` through
   `headline_990_ret`; `doc/evidence/compose.md`); nothing is composed for ae850bda.

### 2.6 What it catches and misses

| Kraken defect | Example | Caught? |
|---|---|---|
| Wrong result value | `shr` CF from the wrong bit | **Yes** (R fails) |
| Kraken succeeds where x86isa faults | `div` by zero returns a value | **Yes** (`runN = none`), except canonicity, which D-A turns into a hypothesis plus issue I-1 |
| Kraken fixes a value x86isa leaves undefined | AF after `and` | **Yes** (`∀ [SailChoice]`) |
| Missing side-effect write | x86 writes 8 bytes, Kraken writes 4 | **Yes**, through `Frame` |
| Kraken too cautious | `unimplemented` on a legal case | No (progress/precision) |
| Shared bug with x86isa or the translator | both misread the SDM | No (hardware testing, gate GT-hw; partly run since stage HW, `doc/evidence/hw-model.md`, no shared bug on its inputs) |
| Kraken parser/printer maps text to the wrong AST | AT&T operand order in `sub`/`cmp`/`shld`; `imul` destination | **Never by step_sim**: the AST semantics and the encoder agree. Caught only by the per-binary byte check (Claim E) and the encoder differential test (§4.3, gate G-enc) |
| Kraken omits an SSE alignment check | `movaps` from an unaligned address succeeds in Kraken | **No.** x86isa checks alignment only under AC (CR0.AM ∧ rflags.AC ∧ CPL 3), and R pins AC = 0, so the model does not fault either. Only GT-hw catches it. The corpus is built with SSE off, so leanVM's programs are not affected (§3.2). |
| Kraken matches a feature the target CPU lacks | `rep bsf` read as TZCNT | **No**, because `feature_flag_fn = 1` (§4.4). Handled by keeping such forms out of `targetForms` and `S_xmss`. Since round-2 stage S1, `S_ext`/`S_extX` contain `tzcnt`, `lzcnt`, `popcnt` and BMI2 forms: for those sets it is a stated assumption that the CPU has BMI1, LZCNT, POPCNT and BMI2 (§3.8, `doc/design/EXTEND-2.md`) |
| Out-of-slice instruction | PSHUFB | No (excluded by `ProgIn S`) |
| Kraken runs a VEX/EVEX form the OS has not enabled | AVX with CR4.OSXSAVE = 0 or XCR0[2] = 0 | **No.** `R` pins CR4.OSXSAVE = 1 and XCR0 = 0x2E7 (round 4 stage S, §3.3), and the model omits this #UD anyway (I-160); `faultM` models it for the manual cells. A host with another XCR0 is another instance |
| Errors in R, `UserMode64`, the loader model | — | No (TCB, §4) |
| Kraken skips bytes the CPU executes | `.align 16, 0` (I-4) | **Yes**: `step_sim` is refuted for `.align 16, 0` given the executed model run (`not_stepSim_of_run`, conditional on two `#eval` facts, §7 I-4), so such forms are to be excluded (`NopAlignFill`, §4.3; not yet used by a statement) |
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

`KrakenRefinement/Statement/Defs.lean`, quoted verbatim. Encoder interface and code predicates:

```lean
/-! ## The encoder interface -/

/-- What the encoder may look at for directive `k`. `size` is checked, never used to pick a
form. Labels and GOT slots come from the `Labels` instance that `Host` fixes. -/
structure EncCtx (Hint : Type) where
  addr : Int64
  size : Nat
  hint : Hint

/-- PROVISIONAL: an abstract encoder (DESIGN §4.3). It is replaced by the verified encoder before
the statement is frozen; `Hint` selects among equivalent encodings (LLVM MC's choices). -/
structure Encoder where
  Hint : Type
  encode : Labels → EncCtx Hint → Instr → Option (List UInt8)

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- The encoder context of directive `k`. -/
def ctxAt (k : Nat) : EncCtx E.Hint :=
  ⟨Host.addrOf k, Host.layout.instrSize k, hints k⟩

/-- The bytes of directive `k`: its encoding if it is an instruction, otherwise none. -/
def codeBytes (k : Nat) : List UInt8 :=
  match Host.prog[k]? with
  | some (.instr i : Directive) => (E.encode inferInstance (ctxAt E hints k) i).getD []
  | _ => []

/-- Address of byte `j` of directive `k` (wrapping, as Kraken's `addrOf`). -/
def byteAddr (k j : Nat) : BitVec 64 := (Host.addrOf k + .ofNat j).toBitVec

/-- Every address from the first byte of an instruction to one past its last is canonical. -/
def CodeFits : Prop :=
  ∀ (k : Nat) (i : Instr), Host.prog[k]? = some (.instr i : Directive) →
    ∀ j ≤ Host.layout.instrSize k, Canonical (byteAddr k j)

/-- Every instruction encodes, to exactly its layout size, and the code fits in canonical space. -/
def Encodable : Prop :=
  (∀ (k : Nat) (i : Instr), Host.prog[k]? = some (.instr i : Directive) →
    ∃ bs, E.encode inferInstance (ctxAt E hints k) i = some bs ∧
      bs.length = Host.layout.instrSize k) ∧
  CodeFits

/-- Code bytes never collide: two instruction bytes at one address agree (review r2-E E-5;
needed by `R_total` only). -/
def CodeConsistent : Prop :=
  ∀ k j k' j', j < (codeBytes E hints k).length → j' < (codeBytes E hints k').length →
    byteAddr k j = byteAddr k' j' → (codeBytes E hints k)[j]? = (codeBytes E hints k')[j']?

/-- Code bytes are outside the data memory (accepted choice 2: no self-modifying code). -/
def CodeDisjoint (m : DataMem) : Prop :=
  ∀ k j, j < (codeBytes E hints k).length → byteAddr k j ∉ m

end Code
```

Registers:

```lean
/-! ## Registers -/

/-- The model register that holds Kraken's GPR `r`. -/
def gpr : Reg64 → Register
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rsp => .rsp | .rbp => .rbp
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- GPR `r` of a model register file, at its type `BitVec 64`. Stated per constructor because
`RegisterType (gpr r)` does not reduce for a variable `r` (review r2-E E-6). -/
def gprGet? (m : Std.ExtDHashMap Register RegisterType) : Reg64 → Option (BitVec 64)
  | .rax => m.get? .rax | .rbx => m.get? .rbx | .rcx => m.get? .rcx | .rdx => m.get? .rdx
  | .rsi => m.get? .rsi | .rdi => m.get? .rdi | .rsp => m.get? .rsp | .rbp => m.get? .rbp
  | .r8 => m.get? .r8 | .r9 => m.get? .r9 | .r10 => m.get? .r10 | .r11 => m.get? .r11
  | .r12 => m.get? .r12 | .r13 => m.get? .r13 | .r14 => m.get? .r14 | .r15 => m.get? .r15

/-- Kraken's 32 vector registers as the model's `zmms` vector (index i = `zmm i`). -/
def zmmVec (z : RegZmms) : Vector (BitVec 512) 32 :=
  #v[z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm6, z.zmm7,
     z.zmm8, z.zmm9, z.zmm10, z.zmm11, z.zmm12, z.zmm13, z.zmm14, z.zmm15,
     z.zmm16, z.zmm17, z.zmm18, z.zmm19, z.zmm20, z.zmm21, z.zmm22, z.zmm23,
     z.zmm24, z.zmm25, z.zmm26, z.zmm27, z.zmm28, z.zmm29, z.zmm30, z.zmm31]

/-- The registers `R` tracks. Everything else is pinned by `UserMode64` or kept by `Frame`. -/
def tracked : Register → Bool
  | .rax | .rbx | .rcx | .rdx | .rsi | .rdi | .rsp | .rbp | .r8 | .r9 | .r10 | .r11
  | .r12 | .r13 | .r14 | .r15 | .rip | .rflags | .zmms => true
  | _ => false

/-- The registers `R` tracks, as a predicate. -/
abbrev Tracked (r : Register) : Prop := tracked r = true

/-- The rflags bits `R` tracks: 0, 2, 4, 6, 7, 10, 11 (CF PF AF ZF SF DF OF). -/
def flagMask : BitVec 32 := 0x0000_0CD5
```

The relation and the frame (`UserMode64` is in §3.3):

```lean
/-! ## The relation, clause by clause -/

/-- The 16 GPRs and the 32 vector registers agree. -/
def RegsAgree (d : MachineData) (σ : XState) : Prop :=
  (∀ r, gprGet? σ.regs r = some (d.regs.get64 r)) ∧ σ.regs.get? .zmms = some (zmmVec d.zmms)

/-- rflags bits 0, 2, 4, 6, 7, 11 are Kraken's status flags; bit 10 is `df`. -/
def FlagsAgree (d : MachineData) (σ : XState) : Prop :=
  ∃ f : BitVec 32, σ.regs.get? .rflags = some f ∧
    f[0] = d.status.cf ∧ f[2] = d.status.pf ∧ f[4] = d.status.af ∧
    f[6] = d.status.zf ∧ f[7] = d.status.sf ∧ f[11] = d.status.of ∧ f[10] = d.df

/-- rip is Kraken's pc, and it is canonical. -/
def PcAgree (s : MachineState) (σ : XState) : Prop :=
  σ.regs.get? .rip = some s.pc.toBitVec ∧ Canonical s.pc.toBitVec

/-- Every data byte is at a canonical address and sits at its app-view key in the model. The
model may own more memory. -/
def MemAgree (m : DataMem) (xm : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ a v, m[a]? = some v → Canonical a ∧ xm[memKey a]? = some v.toBitVec

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- The model memory holds every instruction byte at its app-view key. -/
def CodeAt (σ : XState) : Prop :=
  ∀ k j (h : j < (codeBytes E hints k).length),
    σ.mem[memKey (byteAddr k j)]? = some ((codeBytes E hints k)[j]).toBitVec

/-- The refinement relation between a Kraken state and a model state. -/
structure R (s : MachineState) (σ : XState) : Prop where
  regs : RegsAgree s.data σ
  flags : FlagsAgree s.data σ
  pc : PcAgree s σ
  dmem : MemAgree s.data.dmem σ.mem
  code : CodeAt E hints σ
  disj : CodeDisjoint E hints s.data.dmem
  mode : UserMode64 σ

end Code

/-- PROVISIONAL (D-E): what a model run from `σ` to `σ'` may change, given the Kraken state `s`:
only memory at keys of `dmem`, the tracked registers, and the tracked rflags bits. -/
def Frame (s : MachineState) (σ σ' : XState) : Prop :=
  (∀ k, (∀ a ∈ s.data.dmem, k ≠ memKey a) → σ'.mem[k]? = σ.mem[k]?) ∧
  (∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) ∧
  (∃ f f' : BitVec 32, σ.regs.get? .rflags = some f ∧ σ'.regs.get? .rflags = some f' ∧
    f &&& ~~~flagMask = f' &&& ~~~flagMask)
```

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
  (`NativeRustcX64/Rodata.lean`) and the `GotAt` facts (`Elf/X64/Got.lean`).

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

| Register | Value | Reason |
|---|---|---|
| `app_view` | `true` | app-view, no paging |
| `ms_reg`, `fault_reg`, `handle_exceptions`, `enable_peripherals`, `inhibit_interrupts_one_instruction`, `implicit_supervisor_access`, `marking_view`, `log_register_writes` | `false` | all Booleans pinned |
| `ctrs[0]` (CR0) | `0x8005_0033` (PE MP ET NE WP AM PG) | what a Linux process runs under |
| `ctrs[4]` (CR4) | `0x0004_0620` (PAE, OSFXSR, OSXMMEXCPT, OSXSAVE) | SSE and XSAVE enabled, as Linux sets them (round 4 stage S; it was `0x620`, OSXSAVE = 0) |
| `ctrs[16]` (XCR0) | `0x2E7` (x87, SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM, PKRU) | what `xgetbv` (ECX = 0) returns to a Linux user process on the reference host (AMD EPYC 9254, kernel 7.0.0-42-generic; `test/hw/r4-S/run.out`); it was 0. A host whose kernel enables other state components (e.g. no AVX-512 state, XCR0 = `0x7`) is a **different instance**: the theorems do not speak about it |
| other `ctrs` | `0` | the other CR4 bits Linux sets (PGE, UMIP, FSGSBASE, SMEP, SMAP, PKE, PCIDE, ...) are left 0, see below |
| `msrs[0]` (EFER) | `0xD01` (SCE, LME, LMA, NXE) | 64-bit mode |
| `seg_visibles` (ES CS SS DS FS GS) | `0, 0x33, 0x2B, 0, 0, 0` | CS RPL = 3, so **CPL 3** |
| `seg_hidden_attrs[1]` (CS) | `L=1, D=0, P=1, DPL=3, code/read` (built with the generated `_update_code_segment_descriptor_attributesbits_*`) | 64-bit code segment |
| other segment vectors, `strs`, `ssr_*` | `0` (FS/GS bases free, see below) | ignored in 64-bit mode (inferred) |
| `rflags` | `0x202` | bit 1, IF |
| `haltAddrReg` (`BitVec 48`) | `0` | not Tracked, so Pinned; only `x86_run_halt` reads it (review E-8, F-10) |

Compiled (`Defs.lean`; the table above is the commentary, this is the definition):

```lean
/-! ## The initial control state (PROVISIONAL, D-F) -/

/-- CS attributes: readable code (r, type msb), S, DPL 3, present, L = 1 (64-bit), D = 0. Built
with the model's own field updaters. -/
def csAttr : BitVec 16 :=
  open Out.Functions in
  _update_code_segment_descriptor_attributesbits_l
    (_update_code_segment_descriptor_attributesbits_p
      (_update_code_segment_descriptor_attributesbits_dpl
        (_update_code_segment_descriptor_attributesbits_s
          (_update_code_segment_descriptor_attributesbits_msb_of_type
            (_update_code_segment_descriptor_attributesbits_r 0 1#1) 1#1) 1#1) 3#2) 1#1) 1#1

/-- PROVISIONAL (D-F, DESIGN §3.3): the literal register file of a 64-bit user process. Values
of tracked registers are irrelevant to `UserMode64` (they are placeholders for witnesses). -/
def userInitVal : (r : Register) → RegisterType r
  | .haltAddrReg => 0
  | .ssr_hidden_attrs => #v[0, 0]
  | .ssr_hidden_limits => #v[0, 0]
  | .ssr_hidden_bases => #v[0, 0]
  | .ssr_visibles => #v[0, 0]
  | .strs => #v[0, 0]
  | .zmms => Vector.replicate 32 0
  | .seg_hidden_limits => #v[0, 0, 0, 0, 0, 0]
  | .seg_hidden_bases => #v[0, 0, 0, 0, 0, 0]
  | .seg_hidden_attrs => #v[0, csAttr, 0, 0, 0, 0]
  | .r15 => 0 | .r14 => 0 | .r13 => 0 | .r12 => 0 | .r11 => 0 | .r10 => 0 | .r9 => 0
  | .r8 => 0 | .rbp => 0 | .rsp => 0 | .rdi => 0 | .rsi => 0 | .rdx => 0 | .rcx => 0
  | .rbx => 0 | .rax => 0
  -- EFER = SCE | LME | LMA | NXE
  | .msrs => #v[0xD01, 0, 0, 0, 0, 0, 0]
  -- ES CS SS DS FS GS; CS RPL = 3, so CPL 3
  | .seg_visibles => #v[0, 0x33, 0x2B, 0, 0, 0]
  | .rflags => 0x202
  -- CR0 = PE MP ET NE WP AM PG; CR4 = PAE OSFXSR OSXMMEXCPT OSXSAVE; ctrs[16] = XCR0 = 0x2E7
  -- (x87 SSE AVX opmask ZMM_Hi256 Hi16_ZMM PKRU: `xgetbv` on the reference host, DESIGN §3.3)
  | .ctrs => #v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7]
  | .fault_reg => false
  | .ms_reg => false
  | .log_register_writes => false
  | .handle_exceptions => false
  | .enable_peripherals => false
  | .inhibit_interrupts_one_instruction => false
  | .implicit_supervisor_access => false
  | .marking_view => false
  | .app_view => true
  | .rip => 0

/-- The registers pinned exactly to `userInitVal`. `msrs` (all but EFER) and the FS/GS bases are
free (DESIGN §3.4). -/
def Pinned (r : Register) : Prop := ¬ Tracked r ∧ r ≠ .msrs ∧ r ≠ .seg_hidden_bases

section State
variable [SailChoice]

/-- PROVISIONAL (D-F): 64-bit user mode, app view. Every register is present: tracked ones by
`R`, the rest here. -/
def UserMode64 (σ : XState) : Prop :=
  (∀ r, Pinned r → σ.regs.get? r = some (userInitVal r)) ∧
  (∃ m : Vector (BitVec 64) 7, σ.regs.get? .msrs = some m ∧ m[0] = 0xD01) ∧
  (∃ b : Vector (BitVec 64) 6, σ.regs.get? .seg_hidden_bases = some b ∧
    b[0] = 0 ∧ b[1] = 0 ∧ b[2] = 0 ∧ b[3] = 0) ∧
  (∃ f : BitVec 32, σ.regs.get? .rflags = some f ∧ f[1] = true ∧ f[8] = false ∧ f[18] = false)
```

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
- **The control bits Linux sets, and who reads them (round 4 stage S).** Every read of `ctrs` in
  the vendored model is listed by `test/hw/r4-S/ctrs_census.out`. On the paths of the proved
  forms the model reads CR0.TS, CR0.EM, CR4.OSFXSR (`chk_exc_fn`) and CR0.AM
  (`alignment_checking_enabled_p`), and no other `ctrs` reader; this rests on the census (a regex
  scan) and on execution (`test/hw/r4-S/PinCheck.lean`), not on a theorem. The other readers of
  these bits are off the proved paths: the x87 escapes of `one_byte_opcode_execute` (CR0.TS/EM,
  under `":FPU"` feature tests) and the inline checks of `two_byte_opcode_execute` for EMMS,
  FXSAVE/FXRSTOR, MOVQ2DQ/MOVDQ2Q (F3/F2 0F D6), a 0F 01 /3 register cell (rm = 111) and the XSAVE-family cells; the
  hand-written semantics (`Manual/Exec.lean` `faultM`) reads CR0.TS, CR0.EM, CR4.OSFXSR, CR4.OSXSAVE and XCR0.
  The pin has the Linux values of all of them: TS = EM = 0 (eager FPU), AM = 1, OSFXSR = 1,
  OSXSAVE = 1 (CPUID.1:ECX.OSXSAVE[27] = 1 on the host), XCR0 = `0x2E7` (measured). CR0.MP/NE and
  CR4.OSXMMEXCPT are set and read by nobody. Bits the model reads only off the proved paths are
  left 0, although Linux sets them on this host (CPUID.7 and `/proc/cpuinfo` show UMIP, FSGSBASE,
  SMEP, SMAP, OSPKE): CR4.UMIP (`two_byte_opcode_execute`, SGDT/SIDT/SLDT/STR/SMSW), CR4.FSGSBASE
  (RD/WRFSBASE), CR4.DE (MOV DR), CR4.PCE (RDPMC), CR4.OSXSAVE in the XSAVE-family opcodes,
  CR0.PE, and CR0.WP/CR4.SMEP/SMAP/CR3 (`ia32e_la_to_pa_without_tlb`, paging, unused in the app
  view). A user process cannot read CR4, so these values would be inferred, not measured; none
  of them changes a step of a proved form. One consequence: the pin has XCR0.PKRU = 1 (bit 9,
  measured) with CR4.PKE = 0, a combination Linux never runs with; nothing on a proved path reads
  either bit. The model never reads XCR0 at a literal index and
  never checks CR4.OSXSAVE/XCR0 for VEX/EVEX (I-160). `Model.XsavePin.chk_exc_fn_pin_agree` and
  `alignment_checking_enabled_p_pin_agree` prove that these two `ctrs`-reading functions have
  the same outcome under the round-3 pin (`ctrsR3`) and this one, and
  `ctrs_pin_diff` states the exact change.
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

- `RTotalStatement` (§2.2; proved for every encoder, `rTotal` in `Statement/RTotal.lean`, doc/evidence/start.md) builds σ from `userInitVal` plus the R-named values. Compared
  with round 1 it has two more hypotheses:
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

```lean
/-- One constructor per (operation, operand shape, width) encoding form. Decidable.
    Every form has address size W64: `formOf` returns `none` for `address_size ≠ .W64`. -/
inductive Form | addRR (w : Width) | addRM (w : Width) | movRM (w : Width) | jcc | callRel | ret | …
def formOf : Instr → Option Form
def SupportedTarget (i : Instr) : Prop := ∃ f ∈ targetForms, formOf i = some f
```

`targetForms` is the corpus forms, intersected with Kraken and the translated x86isa slice.
CORPUS (§5.4) gives the mnemonic-level answer. Every leanXMSS, leanSPHINCS and DA instruction is
in all three. The current verifier also needs `bsr`, `div`, TZCNT (`rep bsf`), `ud2` and a
`rep movsq` syntax variant. All of these are in the x86isa slice, but not in the fork. So
`targetForms` should be fixed at form level from the signature corpus first. Extending it to the
verifier needs Kraken changes. CORPUS is mnemonic-level, so form-level membership is computed
in M2. It lives in `KrakenRefinement/Supported.lean` and is frozen with the
statement. Proved subsets are `S := fun i => ∃ f ∈ provedForms, formOf i = some f`.

**Explicit exclusions** (round 2), because the general theorem quantifies over every `Instr`:
- **Address size.** Every fork instruction carries `address_size` (`Instr.regular address_size
  operation_size …`, fork `Syntax-fork.lean:291-293`), and the semantics computes effective
  addresses and string pointers in that width (`Semantics-fork.lean:481-489`, zero-extended at
  `:496`). So 0x67-prefixed forms *are* representable, and round 1's DEFENCE claim that they are
  not was wrong (reviews E-4, F-5). `formOf` returns `none` for `address_size ≠ W64`, so
  `S = SupportedTarget` excludes it. The compiled `ProgIn` does **not** exclude it (it follows
  settled decision 5); W8/W16 address sizes have no 64-bit encoding and fail `Encodable`. If the
  user confirms the narrowing, `address_size = .W64` joins `PopToRsp` in `ProgIn`. This narrows
  settled decision 5, which kept addr32 in scope; the corpus contains none (`grep -cE
  'addr32|\(%e[a-z]{2}\)|\(%r[0-9]+d\)'` gives 0 on the verifier and signatures asm). Adding
  W32 later needs an encoder 0x67 path under G-enc and a decision on repString's W32 count-0
  `undefined` case.
- **`.nopalign a (some p)` with `p ≠ 0x90`** (fork `Syntax-fork.lean:252`): to be excluded
  (`NopAlignFill`, `Statement/Align.lean`; not yet referenced by a statement: `formOf` and
  `SupportedTarget` are to use it, and until then a chosen `S` must be disjoint from it). **Correction:** earlier rounds called `p` a max-skip
  bound. It is the `.align` **fill byte**: Kraken prints `.align a, p` (fork `PrintATT.lean:133-134`),
  and GNU `as` then fills the gap with `p` repeated, which the CPU executes while Kraken steps over
  it (I-4). `.nopalign a none` and `.nopalign a (some 0x90)` are padded with NOPs and stay in scope
  (§4.3). The corpus has no fill byte in code: ingest maps `.p2align k` to `.align 2^k`
  (`RustcIngest/X64.lean:28-31`); the two `.p2align 3, 0x0` in the signatures file are in
  `.rodata` (I-4).
- **`pop %rsp`**: excluded (§2.5).
- **`rep bsf` / TZCNT** (verifier only): kept out until Kraken's `rep bsf` is the intersection of
  BSF and TZCNT, i.e. `undefined` wherever they differ (zero source; CF/ZF). Reason: the model
  runs TZCNT (`feature_flag_fn = 1`), a baseline x86-64 CPU runs BSF, and a Kraken that matched
  TZCNT would pass Claim G and be wrong on a `target-cpu=x86-64` machine (review F-6). The
  alternative, a BMI1 assumption in Claim E, is not recommended. For `S_xmss` and
  `targetForms` this narrows scope only and needs no user decision. **Since round-2 stage S1
  the exclusion holds for `S_xmss` and `targetForms` only.** The extension sets
  `S_ext`/`S_extX` contain `tzcnt`, `lzcnt` and `popcnt` (18 cells) and the BMI2 forms
  `shlx`/`sarx`/`shrx`/`rorx` (8 cells), proved against the model, which runs them
  unconditionally. A theorem about a program using these 26 forms carries the assumption that
  the CPU has BMI1, LZCNT, POPCNT and BMI2. Without BMI1/LZCNT the `tzcnt`/`lzcnt` bytes run
  silently as `bsf`/`bsr`; without POPCNT/BMI2 the other forms raise #UD. The 6 `bsr` cells of
  S1 need no feature but assume that a zero source leaves the destination unchanged, as Kraken,
  the model, AMD's documentation and this machine's AMD CPU do; Intel documents the destination
  as undefined then, and no Intel CPU was tested (`doc/design/EXTEND-2.md`, "Stage S1 as
  landed"). Whether these assumptions are acceptable for the extension sets, or the forms
  should leave them, is an open decision for the coordinator.

**Named idealisation: `bsr` (and `bsf`) with a zero source at 32 bits.** When the source is 0,
Kraken (`.bsr` in `Kraken/X64/Semantics.lean`: `if zf then s else s.setReg dst …`) and the model
(`x86_bsr`, `vendor/x86isa/Out/Bit.lean:489`: no register write when the source is 0) both leave
the whole 64-bit destination unchanged, also for `bsr r32`. AMD documents the destination as
unchanged, and this machine's AMD EPYC 9254 agrees: CPU, Kraken and the model agree on the three
vectors `bsr32_zero_*` of `test/hw/s1/`, two of which start with the upper half of the
destination set (the third uses one zero register as source and destination). Intel's SDM says the destination is undefined. The Linux kernel
(`arch/x86/include/asm/bitops.h`) records an Intel architect's statement that Intel CPUs write the
old value with the upper 32 bits cleared. So on an Intel CPU a `bsr
r32` with a zero source would zero the upper half of the destination, and the theorem does not
see this divergence: the proved `bsr` cells assume the AMD behaviour. It was not tested on an
Intel CPU here (Intel SDE runs `bsr` natively on the host, so it cannot show this). The 64-bit and
16-bit forms are not affected (a 64-bit destination has no upper half; a 16-bit write never
touches bits 63:16). `bsf` is not a Kraken operation and is in no set; the same would hold for it.

**Round 3 stage U2 (hand-written SDM semantics).** Statements over `xstepM`
(`RefinementForM`, `headline_extX_M`; `Manual/`, doc/design/EXTEND-3.md) run the model extended
by hand-written semantics for the register forms of `pshufb`, `palignr`, `pblendw` (SSSE3,
SSE4.1), `sha256rnds2`, `sha256msg1`, `sha256msg2` (SHA), VEX `vmovd`/`vmovq` and `vpsrld` by an
immediate (AVX, AVX2), and EVEX `vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd`, `vpsrld`
(AVX512F, AVX512VL). The handlers raise #UD when `feature_flags_fn` reports the feature absent,
but the model reports every feature present, so a theorem using these forms assumes a CPU with
SSSE3, SSE4.1, SHA, AVX, AVX2, AVX512F and AVX512VL. Since round 4 stage S they also raise the
SDM's VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state (XCR0[2:1] for VEX,
XCR0[7:5] and [2:0] for EVEX; SDM Vol. 2A §2.5 exception Types 4/5/7 for VEX, §2.8 classes
E1/E4/E9NF and Table 2-39 of §2.7.11.1 for EVEX; the VEX mask follows the exception tables'
bits 2:1, not Table 2-39's bit 0, which is architecturally 1), reading CR4
(`ctrs[4]`, OSXSAVE is bit 18) and XCR0 (`ctrs[16]`, ACL2 x86isa's `*XCR0*` = 16). `R` pins
CR4.OSXSAVE = 1 and XCR0 = 0x2E7 (§3.3), where none of them fires (`Manual.faultM_user`,
`pinned_xsave_enabled`); with OSXSAVE = 0 every VEX/EVEX cell faults (`faultM_osxsave0`,
`xstepM_osxsave0`, `vmovdqu32_xsave_faults`; on a concrete `R`-related state of the EVEX witness:
`Manual.OldPin.headline_extM_e_old_pin`). So `headline_extM` now also assumes an OS that
enabled the x87/SSE/AVX/opmask/ZMM state, as Linux does on the reference host (I-131, closed).
The vendored model itself still omits this #UD for the VEX forms it executes (I-160); under the
pin it would not fire. The forms with manual semantics in a proved set are all
26 register cells of `S_D` (`headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D)`): so
`headline_extM` assumes SSSE3, SSE4.1, SHA, AVX, AVX2, AVX512F and AVX512VL.

**Proved feature bounds (round 4, stage F).** `featuresNeeded` (`KrakenRefinement/Features/`,
doc/design/EXTEND-4.md "Stage F as landed") lists the CPUID features an instruction needs beyond
baseline x86-64, and the following theorems say which features each proved set can use:
`features_xmss` and `features_xmss3a20` (`S_xmss`, `S_xmss3a20`: none), `features_ext` (`S_ext`:
at most BMI1, LZCNT, POPCNT and, since stage P5, ADX; the BMI2 forms are in `S_C`, so only in
`S_extX`), `features_extX_low` (`S_extX` with `usesHighVex i = false`: at most BMI1, LZCNT,
POPCNT, BMI2, AVX, AVX2 and ADX) and `features_extM` (all of `S_extM`, no hypothesis: at most
those and SSSE3, SSE4.1, SHA, AVX512F, AVX512VL, each needed even with `usesHighVex i = false`),
with one lemma per batch and every feature of each bound attained (`features_*_attained` for
every feature but ADX, `features_*_adx_attained` for all of them, ADX included). `usesHighVex i` says that a VEX-form operation has a register among
xmm/ymm16-31, which GNU as assembles as EVEX; `usesHighVex_of_encodable` proves that every
instruction of a program `Encodable` under `Enc.encX` has `usesHighVex i = false`, so
`features_extX_low` holds for every program the `headline_extX` hypotheses admit (the EVEX-only
operations of `S_D`, on any of the 32 registers, also have `usesHighVex i = false`; they give the
AVX512F and AVX512VL of `features_extM`). `features_extX` (all of `S_extX`) adds AVX512F and AVX512VL for the VEX members on
16-31 that no headline covers. SHA and legacy SSE operations on xmm16-31 have no encoding and keep
the value of the operation (the EVEX map-4 SHA form GNU as 2.42 emits was removed from the APX
specification and from GNU as 2.43). They are outside the frozen
statements: the CPU-feature assumptions above are unchanged; the theorems make them checkable per
batch. `test/hw/intel-probe/` is the probe for the `bsr r32` idealisation (and I-130) to be run on
an Intel CPU.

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

**Proved.** `refinementSig_of_stepSim : StepSimFor E S → RefinementSigFor W E S` for every `W`
(the environment is mirrored into a Kraken clobber by `mirror_clobber`, then `step_sim` is
applied). For every `W`, `refinement_of_refinementSig` gives `RefinementFor`'s conclusion from
the stronger hypothesis `Eventually (step1H W) (PostH W post)` (run it with the identity
environment, `envOK_id`); at `W = 0`, `refinementFor_of_refinementSig_zero : RefinementSigFor 0 E S
→ RefinementFor E S` (`step1H 0` is `step1C`, `step1H_zero_iff`).
`eventually_step1C_of_step1H`: the new Kraken obligation implies the old one, so it is strictly
an extra obligation for leanVM.

**Non-vacuity.** `rzProg D = movq %rax,D(%rsp); movq D(%rsp),%rbx`, postcondition
`rbx = rax` at the end:
- (a) `D = -8` (inside the red zone): `redzone_safe` proves `Eventually (step1H W) (PostH W rzPost)`
  for every `W < 2^64 - 127` (tight: at `W = 2^64 - 127` the window reaches `rsp - 1`).
- (b) `D = -200` (below it): `redzone_unsafe_step1C` proves the plain `Eventually step1C`, so the
  old statement accepts it; `redzone_unsafe_small` still proves it for `W < 65`; and
  `redzone_unsafe_not_step1H` refutes `Eventually (step1H W) post` for every `W ≥ 65` and every
  `post` implying `rzPost` (the clobber writes 0xFF to `rsp-193`, so `rbx` becomes
  `0xFF22334455667788`). The threshold 65 is exact for this program.

**Choosing `W`.** `W` is a parameter. A Linux x86-64 signal frame (`ucontext`, `siginfo`, and the
XSAVE area, which grows with AVX-512; sizes not measured here) is a few KB, and `sigaltstack` removes the frame
from the stack altogether. A deployment picks `W` to cover its frame size; any `W` follows from
`step_sim`.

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
| lean-sail v4.36 patch | Since round 2 stage S3 only `lean-toolchain` (v4.34.1 → v4.36.0); the former explicit `Nat.decLt` instance in `ArchSemSequential.interpretSailEffects` (an interpreter the model does not use, TOOLCHAIN.md §2) is upstream `30af7f4` | none expected | patch file |
| Statement definitions: **every definition in `KrakenRefinement/Statement/Defs.lean`**, by name `XState`, `xstep`, `runN`, `memKey`, `Canonical`, `rspOf`, `CanonSucc`, `step1C`, `SameDom`, **`PopToRsp`** (excluded in every statement), `ProgIn`, `EncCtx`, `Encoder`, `ctxAt`, `codeBytes`, `byteAddr`, **`CodeFits`, `Encodable`** (too strong narrows Claim G silently), `CodeConsistent`, `CodeDisjoint`, `gpr`, `gprGet?`, `zmmVec`, `tracked`/`Tracked`, `flagMask`, `csAttr`, `userInitVal`, `Pinned`, `UserMode64`, `RegsAgree`, `FlagsAgree`, `PcAgree`, `MemAgree`, `CodeAt`, `R`, `Frame`; the statements in `Main.lean`; `NopAlignFill` (`Align.lean`, the excluded `.align` forms); for the red-zone variant, every definition in `RedZone.lean` (`InSigWindow`, `ClobberMem`, `Clobber`, `step1H`, `Reach`, `PostH`, `SigKey`, `XClobber`, `EnvOK`, `SigRun`, `RefinementSigFor`); and `SupportedTarget` (not yet written) | They define what is claimed | A too-weak R gives a weak theorem | Review, frozen, guard theorems |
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
the true layout because of the empty aligns. (Since stage ELF, 2026-12-08: this holds for
ae850bda. At 3a2085219b wots_leaf is inlined, no `.align` of xmss_verify is empty at its address
in the ELF leanVM's recipe links, and `verify_encodable` holds for `verifyHost`;
`doc/evidence/claimE.md`. The composition glue row above is what stage COMPOSE built for that
host; no image loader is modelled.)

**Leaves the TCB once M7 exists:** rustc, the assembler, the linker, Kraken's parser and
printer, `faithful.sh`/`compare.py`, `check-linked-elf.py` and `elf_witness.py`. **Until M7
exists** they are exactly as trusted as today, for any statement about a binary.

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
admitted hint, on random operands, `encode` must equal the bytes GNU `as` produces for the
text Kraken's printer emits, and LLVM MC's bytes (available via rustc `global_asm!`, as
ISSUES.md did; clang is not installed). **Exception:** Kraken prints `nop n` as `nop n`, which
GNU `as` reads as an 8-byte `nopl` with a memory operand (§5.5). For `nop n` and `.nopalign` the
gate compares against `.nops n` (review E-8). The round trip `parse (print i) = i` must also hold. Coverage is recorded
next to each family theorem. Any encoder change after a family's proof has started is logged
together with the assembler evidence. This closes the incentive problem: "fix the encoder to
make the proof go through" now needs the assembler to agree.

**Encoder arms for unproved forms.** `Enc.enc` may encode forms that no instruction set admits;
they widen `Encodable` but carry no headline consequence, and G-enc is their only check. Round 3
stage T4 added one: `Enc.btcAnyOp`'s `btc [m], r` arm (`0F BB /r`, `test/genc/t4/`), a form with
two recorded model defects (I-110, I-111) that stays outside every set (`not_extX_upstream_ops`).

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
  (`KrakenRefinement/Statement/Align.lean`), which transcribes what GNU `as` 2.42 emits after an
  instruction. `pad` is the fill byte, not a max-skip bound.

  ```lean
  def nopPad (n : Nat) : List UInt8 :=
    if n < 88 then nopFill n                                -- 11-byte NOPs, then one shorter
    else if n ≤ 129 then 0xeb :: (n - 2).toUInt8 :: nopFill (n - 2)   -- jmp rel8 over the rest
    else 0xe9 :: le32 (n - 5) ++ nopFill (n - 5)                       -- jmp rel32 over the rest

  def alignPad (pad : Option Nat) (n : Nat) : List UInt8 :=
    match pad with
    | none => nopPad n
    | some p => if p % 256 = 0x90 then nopPad n else List.replicate n p.toUInt8
  ```

  `issues/3-nopalign-fill/AlignGas.lean` checks it with 1200 `#guard`s against GNU `as` output for
  `pad ∈ {none, 0x90, 0, 0xcc}` and gaps 1–300, plus 22 for `pad ∈ {0x190, 0x100}` (low byte used:
  0x190 gives NOPs, 0x100 gives zeros). `a` is a power of two in every in-scope form (GNU `as`
  rejects others). **In scope:** `pad ∈ {none, some 0x90}` (NOPs,
  possibly one `jmp`). **Out of scope:** every other `pad` (`NopAlignFill`, to be used by
  `formOf`/`SupportedTarget`; no statement references it yet): the bytes are in general not NOPs,
  Kraken skips them and the CPU executes them, so `step_sim` fails (shown for `pad = 0`, I-4). `some 0x190` is excluded too, although
  GNU `as` truncates it to 0x90; nothing in the corpus needs it. The encoder uses the address, not
  `ctx.size` (which is only checked). After a data directive GNU `as` emits one `90` and then the
  NOP fill of the rest; that variant is left to the hints, and G-enc must cover it.

### 4.4 The hand-written Sail layer, versioning, and the model test gates

**Inventory** (from `grep -oE '^(function|val) +\w+' translator/handwrittenSupport/*.sail`).
"Re-checked" means re-checked against ACL2 in 2026, per the REGEN notes.

| File | Hand-written functions | Re-checked |
|---|---|---|
| `prelude.sail` (759 lines) | loghead/logtail/logbitp/logbit (int and bits), logapp, binary_logapp, logcons, lognot_int, logand_int, logior_int, logxor, logcount, binary_logext, ash_int, ash_left_int, abs, floor2, mod, trunc, trunc_signed, bitslice, signed_bitslice, bits_of_int, check_range, nat_of_int, nfix, pos_fix, pow2, changeSlice_int/bits (= part-install), genericBitstructAccessor/Updater (every bitfield: rflags, prefixes, modr/m, sib), rotate_*, merge_*, fits_in_*, signed/unsigned_byte_p, canonical_address_p, sail_mask_signed, eq_bits_nat, memi, bang_memi, rb, wb, x86_read_ram/x86_write_ram, ia32e_la_to_pa, ms, fault, x86_model_error, x86_fault, undef_read_logic, n64_bit_modep, **feature_flag_fn = 1** | rb, wb, memi (vs `rb-1`/`wb-1`); logcount and logand (200k random values vs Python); rotate_left_bits, rotate_right_bits (vs `rotate-left`/`rotate-right`, fixed in round 4 stage P4, TCB item P4-a below). **All others: no.** |
| `memory_accessors.sail` | select_segment_register, select_address_size, select_base_register, select_moffset_size, load_bytes_from_ea, store_bytes_to_ea, check_linear_memory_access, address_aligned_p (declaration only) | select_segment_register, select_address_size: yes. Others: no. |
| `registers.sail` | read_gpr, write_gpr (**GPR index → register map**, `:46-88`) | no |
| `register_accessors.sail` | rgfi, write_rgfi, read_rip, write_rip, read_msr, write_msr | no |
| `opcode_ext.sail` | **x86_operation_mode** (only 64-bit or compatibility), the `prefixes` bitfield layout, mode predicates, `ext_*` hooks (all `false`), the out-of-slice stubs | no |
| `main.sail`, `init.sail`, `config.sail`, `logging.sail`, `register_types.sail` | initialise_64_bit_mode, x86_run_halt, initialize_model, config and logging | n/a (not on the step path) |

The Python side also holds hand-written semantics:
- `specialTokens.py` (3212 lines), `handwritten_tokens.py` (409) and `manualInterventions.py`
  (527);
- `config_patterns.py`: forced types, `replaced_bodies` and `exclude_lisp`;
- the REGEN "Primitive translations" table.

**Deliberate semantic assumptions:**
- `feature_flag_fn = 1`: every CPUID feature is reported present.
- `x86_operation_mode` is hand-written.
- The forced types.
- **`zp x` is translated as `x == 0`.** This is FA-capable for negative `x`, since ACL2's
  `(zp -1)` is `t`.

**Round 4 stage P4: two translator fixes (TCB items P4-a, P4-b).** Both are in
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
  (LZCNT vs BSR) are handled the same way when they enter `targetForms`. The extension sets
  `S_ext`/`S_extX` do contain `tzcnt`, `lzcnt`, `popcnt` and BMI2 forms since round-2 stage S1;
  for them the CPU is assumed to have BMI1, LZCNT, POPCNT and BMI2 (§3.8);
- `bsr` with a zero source: Kraken and the model leave the destination unchanged (AMD's
  documented behaviour, seen on this machine's AMD CPU); Intel documents it as undefined. The 6
  `bsr` cells of `S_ext`/`S_extX` (round-2 stage S1) assume the CPU leaves it unchanged (§3.8);
  at 32 bits an Intel CPU is reported to clear the upper half (§3.8, named idealisation);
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

**Versioning (review B-3; settled decision 9): the four items this section listed as missing are closed by round 4 stage U1 (below).**
- **Done** (TOOLCHAIN agent, verified):
  - `vendor/x86isa/PROVENANCE` records the sha256 of the generated Lean input, the
    post-processing steps, and the import time.
  - The vendored, post-processed model is **committed** (`git ls-files vendor/x86isa` lists
    `Out/*.lean`; commit `fc9cfe4`).
  - A fresh import, post-processed, is byte-identical to the vendored copy (TOOLCHAIN.md §2).
  - The diffs are in `doc/evidence/model-postprocess.diff` (since round 4 stage U1 the generated
    input of the current model against `vendor/x86isa`: 1,328 lines, 192 of them `+`/`-` lines
    other than file headers; the round-3 file had 191 by that count, which TOOLCHAIN.md gives
    as 189; the new ones are one more `variable [SailChoice]` for the new module, and the
    `prelude.sail` line numbers in assert strings moved by `cpuid_flag_fn`) and `doc/evidence/lean-sail-v4.36.diff` (the patch of lean-sail v6; since round 2 stage S3 the vendored lean-sail is `main` `e4745c82` and its only local change, the toolchain line, is `vendor/lean-sail-v4.36.patch`).
- **Was missing before round 4 (all four closed by stage U1, next bullet):**
  1. commit the translator, `scripts-2026/` and the REGEN notes in `sail-x86-from-acl2`
     (`git status` lists 15 modified translator files and untracked `lean/`, `scripts-2026/`,
     `patches-2026/`);
  2. version or hash the generated Sail (`output/` is git-ignored);
  3. record the ACL2 build (Lisp, commit, whether the books were certified) and the Sail opam
     lock;
  4. (now covered by git for the vendored text; still record the per-file sha256 in the pinned
     table).

  The model-edit check needs no regeneration: vendored hashes plus an idempotent
  `postprocess_model.py` with counted transformations.
- **Round 4 stage U1 (doc/design/EXTEND-4.md, "Stage U1 as landed"): items 1-3 done.**
  `vendor/translator/` pins the translator: the upstream commit `0c6c023`, the full local patch
  (`local.patch`: the 2026 changes as found, the scripts made location-independent and the
  three-byte dispatch), copies of `scripts-2026/`, a config template, and `PROVENANCE` with ACL2
  `7b6e9d0703`, the ACL2 build commands (SBCL 2.6.11, `cert.pl` on
  `projects/x86isa/tools/execution/top`), Sail 0.20.3 and the sha256 of the generated Sail.
  `scripts/regen-model.sh ACL2_DIR WORKDIR` rebuilds `vendor/x86isa` from these inputs and from a
  fresh clone. From a clean copy it reproduces the vendored model byte-for-byte: the Sail, input
  and vendored sha256 match, and so does every file. The model is now generated at ACL2 master
  `7b6e9d0703` with the legacy three-byte maps translated. Hand-written additions:
  `cpuid_flag_fn` in `prelude.sail` (a transcription of ACL2's `default-cpuid-flag-fn`, used by the
  INVPCID gate), and the out-of-slice stub for `0F 38`/`0F 3A` is removed from `opcode_ext.sail`.
  Item 4 is done too: `doc/evidence/x86isa-input-sha256.txt` and
  `doc/evidence/x86isa-vendored-sha256.txt` list the sha256 of every generated and every vendored
  file (78 each). Each list is the `sha256sum` output that `scripts/import-model.sh` hashes, so
  `sha256sum` of the list file is the input or vendored sha256 in `vendor/x86isa/PROVENANCE`.

**Test gates for the model chain:**
- **GT-acl2 (M3; round 1 called it T1):** a differential test of the Lean model against ACL2 x86isa execution, on random
  instruction streams covering every form in `S` × operand classes. Pass criterion: no mismatch
  in registers, flags, memory or fault kind over ≥ 10,000 cases per form.
- **GT-hw (M6; round 1 called it T2):** the Lean model against hardware (native execution) on the same forms. Pass
  criterion: no mismatch except values that x86isa leaves undefined. (Partly delivered by stage
  HW, `doc/evidence/hw-model.md`: every census form of the ae850bda programs, the shift/rotate
  count space and sampled leanXMSS states on one AMD Zen 4 CPU, by ptrace single-step rather than
  native runs; the only semantic mismatch is I-6. Round 4 stage P4 fixed I-6 in the translator, P4-a above. Not run: ≥ 10,000 cases per form, other CPUs, fault kinds beyond a
  few `mov` vectors.)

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
- **Load bias (review B-5): DECISION NEEDED (user), D-C.** leanVM's artifacts may be ET_DYN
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
| G4a | `Eventually step1C post s` for one corpus leaf with stack traffic and `ret` (`memcpy`), in leanVM's proof style, with the lines changed recorded (§2.5). **Not delivered** (E1): the lifting lemma has one instance, on the toy leaf with the concrete run as invariant (`Headline/Lift.lean`). Generic part delivered (stage LIFT, `doc/evidence/lift.md`): `eventually_step1C_of_step1` and `headline_step1` need no per-function invariant, only a kernel-checked stack discipline and start-state hypotheses; composition with a leanVM proof is open. Since stage COMPOSE (2026-12-08): composed with leanVM's `verify_correct` and callee contracts at 3a2085219b, leanVM's proofs unchanged (`doc/evidence/compose.md`); not for ae850bda | M3 (before the freeze) |
| G4 | `Eventually step1C post s` for the leanVM entry (the D-A obligation), or its replacement under D-A option (c) | M7 |

`RTotalStatement` is the general lemma. Checking R at the single point `toX s` would only repeat it at
one point, so it is not a vacuity check on its own (review D-7). **§5 is the gate for freezing
the statements.**

**Status of each hypothesis of `StepSimFor`/`RefinementFor`** (review G-3; as of `e3f4c08` plus
round 3). The hypotheses are witnessed one at a time, never together. G0 closes that.

| Hypothesis | Kernel-proved, for which instance | Tested (programs, stack) | Missing |
|---|---|---|---|
| `[Host]` | the leaf Host (`Witness.lean`, hand layout, `addr_determines_offset` proved) | 25 programs, layouts from GNU `as` (§5.6) | an ELF-derived Host (G2b, G3) |
| `ProgIn S` | — | — (no fixed S) | `targetForms` (M2), G0/G1 |
| `Encodable E hints` | — (no `Encoder` value exists) | `CodeFits` half only, 25 programs | the encoder (M2), G0/G1 |
| `R E hints s σ` | parts: `UserMode64 (userState c)` for every source; `MemAgree` for region-built memories | a hand transcription of R, 25 programs, 524 runs (§5.6) | any `∃ σ, R …` theorem (`RTotalStatement` proved: `rTotal`; sixHost start states: `Programs/Start.lean`), G0, G2a |
| `step1C s Q` / `Eventually step1C post s` | the 3-instruction leaf (`leaf_eventually_step1C`), direct proof | `CanonSucc` at every step of the 25 programs | through a lifting lemma (G4a), the leanVM entry (G4) |
| all jointly | — | the 25 programs (tested, transcription) | **G0** |

### 5.2 How checks are computed (review D-4)

The kernel cannot evaluate even one concrete model step: reviewer D's probe A ran for more
than 145 s and reached 76 GB before being killed. The same run compiled with `#eval` takes
1.0 s. Per-binary checks are therefore designed for the kernel:
- They are `Bool` functions with soundness lemmas (`checkEncodable p hints = true → Encodable hints`,
  and likewise for `ProgIn` and the byte and data checks). Each program's checks are decided
  once, as a single conjunction.
- Images are `Array UInt8`/`List`-backed, with a lemma that bridges to the `ExtHashMap` view.
  No hashing happens in the kernel.
- Address prefix sums are built once, with one lemma `prefixSums[k] = Host.addrOf k`. Without
  this, `addrOf` is quadratic over about 5k instructions.
- **Budget** (review F-2): the XMSS guard module (G2a plus G1's checks) must build in ≤ 10 CPU-min
  and ≤ 16 GB. If the first measurement exceeds this, the M2 exit criterion becomes "measured and
  recorded", and the budget is reset from the measurement with the user.

**Region-based memory specifications** (review F-1). Round 1 claimed the 64 MiB `.bss` needs
"region-based `dmem`" without designing it. Every program needs it, not only the verifier,
because "no hashing in the kernel" rules out evaluating *any* `ExtHashMap` (XMSS's G2 `dmem` is
already about 10 KB: `xmssStackSize = 7392`, `Xmss.lean:98`, plus the return address, 192 B
rodata, 2,468 B inputs and 2 GOT slots). Compiled in `KrakenRefinement/Statement/MemSpec.lean` (STATEMENT-DRAFT):
- `Region := bytes base bs | zero base len`; `MemSpec := List Region`, where the first region
  containing an address wins;
- `toDMem` and `toXMem` are folds of inserts (the latter at `memKey`);
- side conditions: `WF` (no region longer than 2^64) and `AllCanonical`;
- proved lemmas: `getElem?_toDMem` (lookup = `MemSpec.get?`), `getElem?_toXMem` (lookup at the
  key of a canonical address), `memKey_inj`, and `memAgree : MemAgree m.toDMem m.toXMem`.
R's `dmem` clause stays pointwise over `ExtHashMap`; `MemSpec` is the witness builder.

- G2 is proved from these lemmas plus small decidable facts about region bounds, never by
  `decide` on a map. Kernel evaluation of these maps gets *stuck*, not just slow (STATEMENT-DRAFT
  measured this on the register map), so this is forced.
- The leanVM side is stated through leanVM's own region predicates `Mapped`/`BytesAt`
  (`Elf/X64/Basic.lean:57-61`) and `restrictMemory_inside` (`Elf/ReadRegions.lean:14-22`), which
  `verify_correct`'s hypotheses already use.
- `userInit` is a dependent function `userInitVal` with a closed-form lemma `get?_regsOf`
  (`UserInit.lean`, proved), so no register map is evaluated.
- Zero regions model `.bss` here and the loader's zero-fill in M7.
- Milestone: M2, for every program.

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
  satisfiability evidence into evidence for the frozen R.

### 5.4 Programs

Source: `doc/evidence/CORPUS.md`, `corpus/analysis/results/SUMMARY.md`. "Supported" there means the fork
parses the line, its form has no `unimplemented` branch, and the mnemonic's x86isa semantic
function is defined and dispatched. This is a **mnemonic-level** check. Per-form agreement is
what G1, G-enc and lockstep must establish.

| Program (leanVM flags, fork) | Instructions Supported | Core fns fully Supported | Status |
|---|---|---|---|
| leanXMSS `xmss_verify` (+7 callees) | 1803/1803 | 8/8 | instruction level OK; G1 blocked by I-2 (two empty aligns) until D-B; lockstep run only for its callee `keccak_f` (§5.5) |
| leanSPHINCS `sphincs_verify` | 3047/3047 | 6/6 | instruction level OK |
| leanDA `verify_cell` | 1568/1568 | 5/5 | instruction level OK (a copy of `verify_cell`, not a `lean_da` build) |
| historical no_std VM verifier | 15769/15769 | 137/137 | instruction level OK (old protocol) |
| current `crates/verifier`, no_std port | 59030/59096 (99.9%) | 139/161 | missing: 38 `bsr`, 13 `div`, 4 `rep bsf` (TZCNT), 6 `rep;movsq …%es:` (syntax), 5 inline `ud2`. All four instruction kinds are in the x86isa slice. |
| Kraken examples (upstream; 20 files) | 89/89 | — | the fork lacks `Memcpy.lean` and `CallConv/*` |
| Kraken asm tests (67 files) | 1081/1166 (92.7%; CORPUS.md:156 says 1167, but SUMMARY.md's 67 rows sum to 1,166) | — | misses are exactly the out-of-slice features (PSHUFB, PALIGNR, PBLENDW, SHA, AVX-512, SSE FP, VEX movd/q, ADCX/ADOX via the 0F 38 stub) |
| Prover | — | — | excluded |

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

**Which R was checked (review F-3/E-1).** The harness checked the **round-0** relation: σ came
from Smoke's setup (`sail_model_init` under the trivial source, then CR4 |= 0x600, so CPL 0), and
its `UserMode64` was the per-bit check (`satisfiability/XDriver.lean:137-150`). It did not check
the literal `userInit` at CPL 3 (§3.3), `Frame`, `SameDom`, or `CodeFits`' one-past-the-end
canonicity. The rerun on the fork and the v4.36 package with the round-1 R is §5.6.

**What was run.** 22 programs:
- 16 Kraken examples (memcpy, memcpy_n0, swap, p2, p2_jump, p3, p5, p6, p7,
  move_2_regs_to_heap, sib_example, alu_mem_example, dynamic_stack_example, sysv_inc, win64_inc,
  win64_spill — source copied verbatim from `Examples.lean`);
- `flags_mix`;
- 5 functions cut from the leanVM corpus (sha256 `4cd020e3…`): `memcpy`, `memcpy_aligned`,
  `memset`, `memset_aligned`, `keccak_f`.

Each program is run from one related start state. R is checked at the start and at every Kraken
step boundary. x86isa runs until RIP equals the Kraken pc.

**Results.**
- R(s₀, σ₀) held for all 22 programs.
- 6,457 Kraken steps against 6,462 x86isa steps (round 1 printed 6,473/6,478, an arithmetic slip:
  `results/summary.json` sums to 6,457/6,462, as SATISFIABILITY-2 noticed), with 0 mismatches, 0 x86isa errors, and
  `ms`/`fault` clear after every step.
- The 5 extra x86isa steps are all in `flags_mix` (27 against 32). Its `rep movsb` with rcx = 5
  takes 6 x86isa steps, which agrees with the count+1 reading in §1.2 (review C-3).
- The final states meet postconditions computed independently in Python. For `keccak_f`
  (6,004 steps) the reference is a Python Keccak-f[1600].
- `checkR` is not vacuous: it reported each of 27 single-clause mutations, in every program.
- Fault injection: `swap` with its first `xor` patched to `sub` was caught at step 1. Patching
  `xor` to `add` was **not** caught, because the operands have no carries and the flags
  coincide. A single start state cannot tell similar instructions apart.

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

**What was hard (and is now a known part of the witness, G2/G3):**
- **Rodata is both directives and `dmem`.** R allows this, because only *instruction* bytes must
  be outside `dmem`. R does not tie the `dmem` bytes to the directive values. That is the
  loader's job, which Kraken's own `p7_correct` assumes as `h_mem`. Here the two were checked
  equal (`loader_vs_dmem_diff = []` for p7 and keccak_f). For corpus code the rodata must be
  pulled into the Program: `extract_fn.py` turns `.Lanon` data into local `.quad` labels.
- **The red zone must be mapped.** `keccak_f` writes below rsp before `subq $112`.
- **The return address** must be in `dmem` at `[rsp₀]`, canonical, outside code, and never
  fetched.
- **rsp alignment.** `win64_spill`'s `movaps` needs rsp₀ ≡ 8 (mod 16). DF = 0 comes from the
  calling convention.
- **Printer.** Kraken prints `nop n`, which GNU `as` reads as `nopl` with an absolute memory
  operand (8 bytes). The harness printed `.nops n` instead. This matters for G-enc (§4.3): the
  encoder must follow Kraken's *semantics* of `nop n`, not its printer.
- **Upper-half addresses.** The agent noted that `memKey` would alias upper-half addresses onto
  the lower half. That cannot happen between canonical addresses: canonical upper-half addresses
  have bit 47 set and lower-half ones do not, so `memKey` is injective on canonical addresses
  (§3.2, dmem). This is why R requires canonical `dmem`.

**Next steps from round 1:** items 1–4 (port to the fork and v4.36, random start states,
non-canonical-return test, literal `userInit` with `Frame`/`SameDom`) are **done** in §5.6.

### 5.6 SATISFIABILITY-2: the round-1 R on the target stack

Source: `doc/evidence/SATISFIABILITY-2.md`; harness `kraken-refinement/satisfiability/` (`Lockstep.lean`,
`run2.py`, README "Round 2"); results `satisfiability/results/{summary2,postcheck2,fault-injection2,i1-and-c10}.json`.
The round-2 harness and results are committed in `kraken-refinement` `1e2022c`; the report itself
is in `doc/evidence/`.

**Setup.**
- One Lean process on the fork `6930e39c` and the vendored v4.36 model. Kraken's step is
  evaluated as `Host.exe`'s step under `Executable.labels exe gotSlot`. Equality with `step1
  Host.exe` is checked by `rfl` in `Lockstep.lean`.
- σ₀ = the literal `userInit` (§3.3) plus the R-named values. `sail_model_init` is not called.
- The checker covers all of R (including the exact `UserMode64` pin over all 40 registers),
  `Frame`, `SameDom`, `CanonSucc` at every Kraken step boundary, and `CodeFits` once per layout.
  **It is an independent hand transcription** (reviews G-2, H-2). `Lockstep.lean` imports only
  `Out.Main` and Kraken, not `KrakenRefinement.Statement`, and re-defines `memKey`, `tracked`,
  `flagMask`, `csAttr`, `userInit`, `Canonical`, `checkR` and `checkFrame`. Reviewer G compared
  the constants by reading and found them equal today. The mutation self-test shows each clause
  is live. Nothing ties the checker to the compiled clauses, and there is no `check = true → R`
  lemma. One visible divergence, harmless: the checker still demands all 40 registers present,
  which the compiled `UserMode64` dropped. Also, σ₀ loads the data-directive bytes as well
  (§5.3). The fix is the §5.3 checker task.
- Kraken `undefined` is resolved **by search** (§5.3): Bools and flags enumerated; words tried at
  0, all-ones and every register value of σ'. No masks.
- Choice sources: `trivial`, `ones` and seeded `random`.
- Start states: base, plus 20 random per small program (3 for keccak-based ones), within each
  program's precondition.
- Bytes from Kraken's printer and GNU `as`/`ld`. `sym@GOTPCREL` is printed as an absolute slot
  symbol, so that `ld` cannot relax the load into `leaq`, which would change the semantics against
  Kraken.

**Results.**
- **The 25 real programs:** 524 runs; 138,033 Kraken against 138,148 model steps. R, `Frame`,
  `SameDom` and `CanonSucc` held at every step. R(s₀, σ₀) held in 524/524 runs, with 0 model
  errors and 0 Kraken errors. 524/524 Python postconditions hold (reference Keccak and sponge;
  32-byte digest for `finalize`).
- **The 3 deliberate tests** (9 runs: `i1_ret_noncanonical_target`, `i1_ret_noncanonical_rsp`,
  `c10_movaps_unaligned`) behaved as predicted. In the I-1 runs, `CanonSucc` fails and the model
  faults (6 runs). In the C-10 runs, Kraken's `step1` is `False` (3 runs). The harness's totals
  (28 programs, 533 runs, 138,042/138,151 steps) include them; its "0 violations" excludes these
  expected outcomes (review H-1).
- New corpus programs: `Hasher::update` (with and without absorb) and `Hasher::finalize`. They
  read GOT slots (`movq memcpy@GOTPCREL(%rip)`, `callq *memset@GOTPCREL(%rip)`) placed in `dmem`
  with the callee addresses, plus keccak_f's rodata in `dmem`. This is the G2 shape on real
  leanVM code, and no clause needed adjusting.
- 55,206 steps had a Kraken `undefined`, all flags, and every one was matched by search.
- Mutation self-test: 64 single-clause mutations from each of 84 base states (5,376), each
  reported under its expected clause.
- Fault injection:
  - `xor`→`add` caught from all 20 random states, missed only from the 3 base states;
  - `xor`→`sub` 23/23;
  - flipping Kraken's CF after `add`/`inc` 23/23.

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

### 6.1 Package layout (as the TOOLCHAIN agent has started it, plus the planned modules)

```
kraken-refinement/
  lakefile.toml          Kraken fork 6930e39c; out = vendor/x86isa (path)       [exists]
  lean-toolchain         v4.36.0                                                 [exists]
  vendor/x86isa/         post-processed model + PROVENANCE                       [exists]
  vendor/lean-sail/ + lean-sail-v4.36.patch                                      [exists]
  scripts/               import-model.sh, postprocess_model.py                   [exists]
  KrakenRefinement/
    Statement/           [exists, e3f4c08] Defs (vocabulary, R, Frame, userInitVal, UserMode64),
                         MemSpec, Main (5 statements + proofs), UserInit, Witness; frozen after the pilot (D-D)
    Encode/              the verified Encoder instance, encode per form, encode_length, Bool checkers
    Supported.lean       Form, formOf, targetForms
    Bridge/Model/        layer (a): model step = clean function, per form (generated dispatch modules)
    Bridge/Kraken/       layer (b): Kraken step = clean function through R (BitVec)
    BitVecLib/           parity8, AF, OF add/sub, LE bytes-to-word (generic in width)
    Proof/               per-family step_sim (refinement_of_stepSim is already in Statement/Main.lean:158)
    Binary/              ELF image, loader, byte/data checks
    Test/                guards G1–G4, lockstep harness, G-enc
  corpus/, satisfiability/   (CORPUS, SATISFIABILITY agents)
  doc/DESIGN.md
```

### 6.2 Toolchain

**Decided: fork `6930e39c` on Lean `v4.36.0`** (TOOLCHAIN.md §1; pinned in `lakefile.toml`).
- Why: leanVM's proofs use the fork (`Labels` ×678, `step1` ×313, `Host.*` ×~800, `gotSlot` ×42
  in leanVM), and the leanVM assembly needs `gotSlot` and `bt`/`bts`, which upstream lacks.
  Against upstream, only 3/9 of the faithful signature core functions are fully supported
  (CORPUS §0).
- The fork is 4 commits on merge-base `bf9a5e33`. Upstream is 48 commits past that base.
- Cost: if leanVM moves to upstream, the statements must be ported (`step1`, `Labels`,
  `Layout` change shape), while R and the model side carry over.
- **Build** (cold, all `.lake` removed, 183 jobs, shared host): 55.5 s wall, 190 s CPU,
  **2.40 GB** peak RSS. Warm, after editing a leaf, the
  rebuild takes 0.95 s. The model's modules account for 141 s of the summed per-module times (TOOLCHAIN.md:240-241; that sum is not CPU time). Biggest modules: `Out.EvexOpcodesDispatch` 19–72 s (load-dependent),
  Vex 12 s, Step 9 s.
- Kraken has no Mathlib dependency.
- Residual risk: fork drift (personal repository, leanVM may bump it).

### 6.3 Proof strategy and cost model (reviews D-1, D-2, D-3, D-12)

**Measured so far** (reviewer D, v4.29 model, `doc/evidence/probe-D/`):

| Probe | Result |
|---|---|
| Term size of `one_byte_opcode_execute` | 381,796 nodes, depth 255 |
| Concrete step by `decide +kernel` | did not finish (> 145 s, 76 GB) |
| Same step by compiled `#eval` | 1.0 s |
| Dispatch lemma `one_byte_opcode_execute … 0x01 …` (symbolic modrm/sib/prefixes) by `simp` | 58.2 s, and needs a raised `maxRecDepth` |
| Same for `0x8B` | 54.7 s |
| `rgfi` from `regs.get?` | works, except for a residual `assert true` match (needs a lemma) |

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

**Pilot and go/no-go (M5): DECISION NEEDED (user), D-G.**
- Forms: `add r64,r64`, `mov r64,[base+disp]`, `mov [base+disp],r64`, `jcc rel32`, `call rel32`
  and `ret`.
- **First pilot step:** re-run probes C1/C2 (dispatch lemmas) on the vendored v4.36 model. The
  table above is from the v4.29 model, and T4 shows v4.36 elaborates `do` differently, so the
  55–58 s numbers may not carry over (review F-7).
- Record per lemma layer: CPU-s, peak RSS, and hand-written lines.
- **Per-form cost** means the marginal modules for that form. The once-proved libraries (rb/wb
  induction, `get_prefixes` equations, `@[x86_simp]`, the BitVec library) are reported separately.
- Proposed thresholds: ≤ 2 CPU-min and ≤ 8 GB per form. Lines: ≤ 300 hand-written lines per form,
  measured on the last two pilot forms as the marginal estimate.
- If the thresholds are missed, stop and re-plan (cheaper dispatch, a narrower `S`) before M6.

### 6.4 Milestones

| | Milestone | Exit criterion |
|---|---|---|
| M0 | This design; `Statement/` as **draft** | review clean, **and** the `Statement/` draft elaborates with every definition of §2.1–§3.3 present and no `sorry` in definitions; reviewers read the elaborated file (review E-6). **The draft part is done** (`e3f4c08`). |
| M1 | Toolchain port (**done**, `fc9cfe4`), remaining model versioning (§4.4) | build green (done); translator committed |
| M2 | (Definitions of R, `userInitVal`, `Frame`, `MemSpec` and `rDetermines` are **done**, `e3f4c08`.) `RTotalStatement`; encoder for the corpus forms; Bool checkers; lockstep checker on the compiled clauses (§5.3); gate G-enc; guards G0, G1 (SPHINCS first), G2a; `n64_bit_modep` lemma | G1 (non-XMSS programs) and G2a within the §5.2 budget. G1/G2b for XMSS are gated on D-B, which is external. |
| M3 | Lockstep (§5.3), GT-acl2, guard G4a | GT-acl2 ≥ 10,000 cases per form; lockstep coverage minimum of §5.3 per form. **Already met by SATISFIABILITY-2:** fork + v4.36 harness, search walker for `undefined`, three choice sources, random start states, per-clause mutation self-test. **Still to do:** coverage counts per form, checker on compiled clauses, data bytes out of σ₀, top functions. |
| M4 | `refinement_of_stepSim` | **proved early** (`e3f4c08`); M4 now only re-checks it against the frozen statement |
| M5 | Pilot (§6.3) | go/no-go decision. **Done: GO** (stage M, model side; stage B2, `stepSim_pilot`), §6.6 |
| — | **Freeze** `Statement/` and `SupportedTarget` (D-D) | user sign-off |
| M6 | Families covering leanXMSS; GT-hw | `StepSimFor S` with S ⊇ XMSS forms |
| M7 | Image loader and checks (G3), D-A obligation (G4), composition with `verify_correct` | end-to-end Claim E theorem |

### 6.5 Review discipline

- Once frozen, `Statement/` and `Supported.lean` changes fail CI without a recorded review.
- `#print axioms` gives the standard three only. Lexical ban on `sorry`, `admit`, `axiom`,
  `native_decide`, `bv_decide`, `implemented_by` and `extern`.
- A build check that no module in the cone of `x86_fetch_decode_execute` mentions `sailTryCatch`.
- Every hypothesis has a guard (§5.1). Model edits only through `postprocess_model.py`.

### 6.6 Execution status (headline campaign, 2026-12-07)

Each stage ran the implement / adversarial review / fix / re-review lifecycle and was merged into
`main` only when its last review was clean. Evidence files are the record; this table points to them.

| Stage | Result | Evidence |
|---|---|---|
| A | `.align` fill byte corrected (I-4); red-zone signal-clobber extension `RefinementSigFor` with `refinementSig_of_stepSim` and `refinement_of_refinementSig` proved (§3.9) | `Statement/RedZone.lean`, `Statement/Align.lean`, `issues/3-nopalign-fill/` |
| G | Program-level glue: `stepSim_of_instrSim : InstrSimFor E S → StepSimFor E S`, `instrSim_or`, the converse `stepSim_iff_instrSimProg` | `doc/evidence/glue.md` |
| B1 | Concrete encoder `Enc.enc` (`enc_length`, `enc_size_independent`); 1817 / 1819 leanXMSS instructions byte-equal to the LLVM and GNU ELFs (the 2 are I-2); gate G-enc flags #290, #291 in instructions and data words; new printer finding I-5 | `doc/evidence/encoder.md`, `doc/evidence/genc.md` |
| M (M5) | Model-side step lemmas for the pilot forms, semantic flags incl. PF, little-endian memory, `UserMode64` preservation; **GO**: worst form 1.4 CPU-s, 1.73 GB, 121 lines | `doc/evidence/pilot-model.md` |
| EV | Kraken's `eval` / runner linked to `step1`: total mirrors, leaf soundness, straight-line = iterated steps, uniqueness for undefined-free fuzz steps; mirror fidelity by differential test (TCB) | `doc/evidence/exec-link.md`, `test/exec-diff/` |
| B2 | `stepSim_pilot : StepSimFor Enc.enc S_pilot`, `refinement_pilot`, concrete non-vacuity witness; no Statement definition was in the way | `doc/evidence/pilot-bridge.md` |
| C1 | Census of leanXMSS forms, shared bridge library, batch plan (merge `9d12214`) | `doc/evidence/census.md`, `doc/evidence/stageC-plan.md` |
| C2 B1 | `S_aluReg`: register-register test, 32-bit ALU, moves, cmovcc, imul; 213/213 of the census (merge `67e94fc`) | `doc/evidence/c2-aluReg.md` |
| C2 B2 | `S_aluImm`: 22 predicates, 190/190; finding F1 (`rol r8` in the model) (merge `2d63cbd`) | `doc/evidence/c2-aluImm.md` |
| C2 B3 | `S_memAlu`: 64-bit memory xor both directions, 64-bit lea; 202/202 (merge `277436f`) | `doc/evidence/c2-memAlu.md` |
| C2 B4 | `S_narrowMem`: 13 predicates, 46/46 (merge `b0eb621`) | `doc/evidence/c2-narrowMem.md` |
| C2 B5 | `S_control`: `jmp rel`, indirect call via register and GOT; 35/35 (merge `77e9169`) | `doc/evidence/c2-control.md` |
| C2 B6 | `S_nopAlign`: alignment padding (pad = none) as k model NOPs, both NOP styles; 16/16 (merge `992d297`) | `doc/evidence/c2-nopAlign.md` |
| C3-prep | Vendored leanXMSS programs and ELF facts; `Encodable Enc.enc` for six programs and `sixHost`; I-2 non-encodability theorems (merge `dc6f861`) | `doc/evidence/programs.md` |
| D0 | `RTotalStatement` proved for every encoder (`rTotal`); six `sixHost` start states with GOT words and `R` for them (merge `f4ace96`) | `doc/evidence/start.md` |
| C3 + D | `S_xmss` over all 1819 instructions (kernel census), `stepSim_xmss`, `refinement_xmss`; headline theorems; one-step memcpy witness (merge `e8d0f11`) | `doc/evidence/headline.md` |
| E1 | Final-review answers: ELF `.rodata` vendored and in the start memory (round constants checked against FIPS 202), `headline_sig`, one instance of the lifting lemma, honest provenance and TCB wording (merge after `0eee6ca`) | `doc/evidence/headline.md` §9, `doc/evidence/start.md` |
| lockstep | Three-way lockstep (Kraken `step1` leaves, Kraken `eval`/runner, x86isa under three choice sources) with Bool checkers proved sound against `R`/`Frame`/`SameDom` (`KrakenRefinement/Check`, `stepSim_at_of_checks`): 335,127 Kraken steps (167,793 of them on the leanXMSS programs), 0 failures, 0 mirror or block-eval differences, mutation self-test catches Kraken- and model-side perturbations. Not covered: 28 zero-count cells of the immediate shifts (none in the census; since stage HW covered on the CPU, 512 vectors, all agree, `doc/evidence/hw-model.md`), the KAT path of xmss_verify (merge `0eee6ca`) | `doc/evidence/lockstep3.md`, `test/lockstep3/` |
| ELF (2026-12-08) | leanVM PR #990's head 3a2085219b: six programs vendored (`vendor/leanxmss3a20`), the ELF built by leanVM's own link recipe (`scripts/leanvm-elf.sh`, Lean-bundled clang 23.1.1) transcribed; `S_xmss3a20 = S_xmss ∨ MovMI32` with `instrSim_movMI32`; `ProgIn` and `Encodable` for each function and for `verifyHost` (`headline_990*`); I-2 absent at this head (`headline_990_layout`); draft per-directive check for leanVM's `elf_witness.py` | `doc/evidence/claimE.md`, `issues/2-elf-witness-align-drift/drafts/` |
| LIFT (2026-12-08) | Generic `step1 → step1C` lift `eventually_step1C_of_step1` under a kernel-checked stack discipline; `headline_step1`, `headline_ret` (leanVM's `Spec` postcondition verbatim); `stackCheck` on the vendored programs (merge `ffc9bf7`) | `doc/evidence/lift.md` |
| HW (2026-12-08) | Model vs this machine's CPU with Kraken as third witness: 42,525 one-instruction vectors (ae850bda census forms, shift/rotate counts, sampled ae850bda leanXMSS states), no common-mode error, I-6 confirmed on hardware (`ror`, 16-bit, `%cl` too) (merge `b4f5e55`); later, 3a2085219b vectors: 13 `MovMI32` vectors, 11 agree and the 2 fault cases are in the known MODEL WRONG no-paging class; xmss_verify's first 9,000 steps and memcpy and memset to their return on `verifyHost`, all agree | `doc/evidence/hw-model.md`, `test/hw/`, `issues/6-model-narrow-rotate/` |
| COMPOSE (2026-12-08) | `compose/` (separate package): leanVM's `verify_correct` and five callee contracts at 3a2085219b composed with `headline_990_ret` on `verifyHost` (`verify_refines`, `verify_model`, `<f>_refines`); `headline_990_step1`/`headline_990_ret`; joint satisfiability (`*_nonvacuous`) and model runs to the return for memcpy, memset, keccak_f, xmss_verify (`*_reached`) (merge `88d04e6`) | `doc/evidence/compose.md` |
| EXT-BRIEF (2026-12-08) | Design brief for extending the instruction set to groups A, B and C: 216 planned forms inventoried against Kraken and the model (file:line) and the residue listed (269 cells, 94 addressing-mode variants), the statement design (`S_ext`, `refinementFor_mono`, `headline_ext`, the encoder transfer lemmas, the step1 route through `StackDisciplineX`, no new hypothesis on `RefinementFor`), designs for rep strings, I-6, the new model defect I-7 and address size 32, no change to `R` for VEX, and a 12-stage plan; one measured pilot form (`neg r64`: 1.6 CPU-s, 1.75 GB, 155 lines, not committed). No Lean change | `doc/design/EXTEND-ABC.md` |
| EXT (2026-12-08/09) | Stages E0-E15 and EL of the brief: `headline_ext : RefinementFor Enc.enc S_ext`, `headline_extX : RefinementFor Enc.encX S_extX` (extended encoder `Enc.encX` with the transfer lemmas `instrSim_transfer`, `refinementFor_enc_restrict`), the step1 route `headline_ext_step1X`/`headline_extX_step1X` over `StackDisciplineX`, the original headlines re-derived from them; 208 of 216 planned forms (A scalar 115/119, A-SSE 16/16, B 62/62, C 15/19); new model findings I-7 (confirmed on hardware), I-8, I-9; 3,786 new hardware vectors (the model executed on all but the 130 of `test/hw/sse/run.out` and `test/hw/vex/run.out`); no new hypothesis, no existing statement changed (merge `047a615`) | §6.8, `doc/design/EXTEND-ABC.md` §5.1 and §5.3, `test/hw/`, `issues/7-…`, `issues/8-…`, `issues/9-…` |
| PORT (2026-12-09) | Kraken pin moved from leanVM's fork `kevaundray/kraken@6930e39c` to upstream: `scaraven/kraken@f714b538` = AeneasVerif/kraken `main` 5b3a3cbd + PR #274, Lean v4.36.0 (port from `a9d2873`). Partial labels (`label?`), program-indexed `Layout`/`WellFormedLayout`, `step1 Host.exe Host.gotSlot`, step-based `eval`; every changed statement listed with old and new text and why it means the same or more; the headline headers are byte-identical; the twelve operations upstream added are kept out of every set (`extX_not_upstreamOp`); `compose/` stays on the fork, parked | `doc/PORT-KRAKEN-MAIN.md` |
| EXT-2 (2026-12-09) | Extension round 2, stages S1-S7 and S4b (integration `cc65055`): 256 new cells (S1 32, S3 12, S4 162, S4b 8, S5 18, S6 24) and 206 new (cell, addressing-mode) variants (S2 7; S7 139 at address size 64 and 60 at address size 32); all 216 planned forms of EXTEND-ABC now proved, 210 of its 269 residue cells and all 94 mode variants of EXTEND-ABC §1.7; lean-sail moved to `main` `e4745c82` (tag v10), consuming the I-8 fix; a CPU-feature assumption (BMI1, LZCNT, POPCNT, BMI2; `bsr` zero source) for S1's forms (§3.8); 12,515 new hardware vectors, the model executed on all; no new model or Kraken defect (I-70 was a set-design conflict, closed); no `RefinementFor` hypothesis added; the only existing statement changed is the upstream-operation guard `not_extX_upstream_ops`, narrowed to the forms that stay out | `doc/design/EXTEND-2.md` ("Round 2 summary"), `test/hw/s1/` … `test/hw/s7/`, `issues/8-…`, `issues/70-…` |
| EXT-3 (2026-12-10) | Extension round 3, stages T1-T5 and U2 (integration branch `ext3-int`): 63 new cells under `RefinementFor` (T1 `xchg` 8, T2 `vmovaps`/`vmovdqa` and BMI2 memory 18, T3 narrow forms 20, T4 17) and 754 new (cell, mode) variants (T1 16, T2 34, T5 704: the read-modify-write cells at every operand and address size 32, the bit counts at address size 32); §1.7 residue 59 → 25; stage U2's hand-written SDM semantics for 26 register cells and the statements `RefinementForM`/`headline_extM` over `xstepM`, implied by the existing ones; 36,098 new hardware vectors (1,820 of them the T1 flag rerun at the integration); new issues I-110, I-111 (model `btc [m], r`), I-130 (Kraken vs AMD, SHA alignment), I-131 (manual VEX/EVEX handlers omit the OSXSAVE/XCR0 #UD; decision needed); a named idealisation for `bsr r32` with a zero source (§3.8); the only existing statement changed is the upstream-operation guard `not_extX_upstream_ops` (with `upstreamOpB`), narrowed by T1, T2, T4 and T5 | `doc/design/EXTEND-3.md` ("Round 3 as integrated"), `test/hw/t1/` … `test/hw/t5/`, `test/hw/u2/`, `issues/110-…`, `issues/111-…`, `issues/130-…`, `issues/131-…` |

### 6.7 Headline

The result of the campaign is stated in `KrakenRefinement/Headline.lean` and explained, with its
hypotheses, trusted base, findings and what is not done, in `doc/evidence/headline.md`: `headline :
RefinementFor Enc.enc S_xmss` and its signal variant `headline_sig`; `headline_six` and
`headline_<p>Host` with `ProgIn` and `Encodable` discharged for six leanXMSS functions at the
layout of a locally linked ELF; `headline_start` (`R` satisfiable for six synthetic entry states);
`headline_i2` (nothing for xmss_verify and wots_leaf at the ELF layout). Not done (as of the
headline campaign, 2026-12-07): a whole-function Kraken run, G4a, I-2 (D-B), Claim E for a
leanVM-produced binary.

**Since 2026-12-08** (stages ELF, LIFT, HW, COMPOSE; rows above). For leanVM PR #990's head
3a2085219b: Claim E's side conditions on the ELF leanVM's own recipe links (`claimE.md`);
leanVM's `verify_correct` and callee contracts composed with the refinement (`compose.md`), which
supplies the Kraken runs and G4a's composition; I-2 does not arise at that head. Not done:
- for ae850bda, the four items above stay open, except G4a's generic part (`headline_step1`);
- a start state from a real process image (loader, `_start`, kernel); the composed theorems'
  start states are synthetic, and only one layout (`verifyHost`) is covered;
- the verdict of `verify_reached` on its all-zero inputs (not computed), a start state with a
  valid signature, and start states for Hasher::update and Hasher::finalize;
- `DomMargin` and a canonical return address are hypotheses of the composed theorems, not
  derived from leanVM's preconditions;
- D-A, D-B (I-2 upstream), D-C and the M7 image loader (G3);
- hardware and lockstep evidence for 3a2085219b beyond `MovMI32` vectors and xmss_verify's first
  9,000 steps (`hw-model.md`).

**Since 2026-12-09** (stage EXT; §6.8). The refinement covers a wider instruction set than the
leanXMSS census: `headline_ext` (scalar forms, `Enc.enc`) and `headline_extX` (plus legacy SSE and
VEX forms, `Enc.encX`), each with a step1 form over `StackDisciplineX`. `headline`, `headline_990`,
`headline_sig` and the step1/ret headlines are implied by them (`headline_of_ext` and the other
derivations), and keep their own proofs. Not done: 8 planned forms (`bts`, I-8; `vpaddd`/`mulx`
with a memory source), the residue of EXTEND-ABC §1.7 (D-P), lockstep3 directed cells for the
new forms, and new `compose/` theorems for programs that use them (EXTEND-ABC §7, "Out of
scope"). Extension round 2 (2026-12-09, `doc/design/EXTEND-2.md`) proved the 8 planned forms,
210 of the §1.7 residue cells and all 94 addressing-mode variants; its "Round 2 summary" lists
what is still not done.

### 6.8 Extension to groups A, B and C (2026-12-08 design, landed 2026-12-09)

`doc/design/EXTEND-ABC.md` plans the extension of the proved instruction set beyond `S_xmss3a20`:
216 planned forms (A 135 including 16 legacy-SSE forms, B 62, C 19 VEX forms including `mulx`'s
4), a chosen subset whose residue (269 further cells, mostly memory operands, plus 94
addressing-mode variants of memory cells) is listed with reasons (its §1.7, open decision D-P). It finds that C needs no change to `R` (the model's VEX path
reads neither CR4.OSXSAVE nor XCR0; fidelity gap D-K), and a new model defect I-7 (the
model's VEX.256 store writes only 128 bits; the two ymm store forms are excluded). It recommends
excluding I-6 and I-7 statically inside `S` with no new hypothesis, re-opening D-H for address
size 32, and adding VEX through a separate encoder `Enc.encX` with two transfer lemmas (one
proved in a scratch file, one stated; D-N). `headline_ext` implies `headline`, `headline_990` and
`headline_sig` through `refinementFor_mono` and `refinementSigFor_mono`. For the step1 form
(`RefinementStep1For`, used by `headline_ret` and `compose/`), 85 of the 216 forms are `other`
under `rspKind`; a parallel classifier `rspKindX`/`StackDisciplineX` in new files (stage EL,
D-R) covers them, with `StackDiscipline p → StackDisciplineX p` proved in a scratch file so the
old step1 headlines stay derivable. Decisions D-K to D-R, as adopted, are in §8.

**Status (2026-12-09, main `047a615`).** Stages E0-E15 and EL have landed. Proved, with the axioms
`propext`, `Classical.choice`, `Quot.sound` only (`test/headline/Axioms.lean`):
`headline_ext : RefinementFor Enc.enc S_ext`, `headline_extX : RefinementFor Enc.encX S_extX`,
their step1 forms `headline_ext_step1X : RefinementStep1XFor Enc.enc S_ext` and
`headline_extX_step1X : RefinementStep1XFor Enc.encX S_extX` (with `headline_ext_retX`), and the
derivations of the original headlines from them (`headline_of_ext`, `headline_990_of_ext`,
`headline_sig_of_ext`, `headline_step1_of_ext`, `headline_990_step1_of_ext`, `headline_ret_of_ext`,
`headline_990_ret_of_ext`, `headline_ext_of_extX`, `headline_990_of_extX`, `headline_of_extX`).
Of the 216 planned forms 208 are proved: A scalar 115 of 119, A-SSE 16 of 16, B 62 of 62, C 15
of 19. Not proved: `bts` (4, I-8) and `vpaddd`/`mulx` with a memory source (4, budget). The I-6
rotates and the I-7 ymm stores stay excluded, as planned; I-9 needs no exclusion. The coverage
table, counted from the batch predicates, and every residue with its reason (address sizes 32
and 16, rip-relative and base-less operands, the D-P cells) are in EXTEND-ABC §5.1 ("Final
coverage"). No `RefinementFor` hypothesis was added; the existing `.lean` files that changed are
the root import list, `test/headline/Axioms.lean`, `test/genc/Gen.lean` and
`test/hw/RunCases.lean`.

Per stage (stage order; EXTEND-ABC §5.3 has each stage's full record):

*Stage E0.* `KR/Ext/Mono.lean` (`refinementFor_mono`, `refinementSigFor_mono`,
`refinementStep1For_mono`), `KR/Ext/Set.lean` (`S_A`, `S_B`, both the empty disjunction until a
batch lands; `S_ext := S_xmss3a20 ∨ S_A ∨ S_B`; `xmss3a20_le_ext`) and `KR/HeadlineExt.lean`
(`headline_ext`, `headline_ext_sig`, `headline_ext_step1`, the derivations `headline_of_ext`,
`headline_990_of_ext`, `headline_sig_of_ext`, and the guards `headline_ext_memcpy_witness`,
`headline_ext_step1_hyps`). At E0 `S_ext` is equivalent to `S_xmss3a20`, so nothing new is claimed
yet; every existing module's `.olean.hash` is unchanged, except the root import file's. Stages E1-E8
and E11 extended it by one-line appends (EXTEND-ABC §2.1).

*Stage E1.* `S_A` gains `S_aluCarry` (the ten `adc`/`sbb` forms of A-1) and `S_reg32` (the
17 A-16 forms; EXTEND-ABC "Stage E1 as landed" lists them and what E1 did not test).
`KR/Ext/E1/` holds the embeddings, a 31-instruction test program with `ProgIn S_ext` and
`Encodable` by `decide +kernel`, and `headline_ext_e1_witness` (a two-step Kraken run through
`adc` and `sub r32` from an `rTotal` start). The `.olean.hash` of `Headline`, `Headline990` and
`Programs3a20.Set` is unchanged.

*Stage E2.* `S_unary2` (`KR/Sim/Forms/Unary2.lean`): `neg`, `dec`, `mul` and one-operand `imul`
on 64- and 32-bit registers (8 forms), appended to `S_A`, with `instrSim_unary2` appended to
`instrSim_A`. The embedding `unary2_le_ext` and a non-vacuity witness are in
`KR/Ext/Unary2.lean` and `KR/Ext/Unary2Witness.lean`. The witness applies `headline_ext` to one
Kraken step of `neg rax` and of `mul rcx` on a laid-out program. The A-3 imul1 obligation was
proved, and no form was excluded. There are 29 hardware vectors in `test/hw/unary2/`, all
agree (EXTEND-ABC, "Stage E2 as landed").

*Stage E3.* `S_shift2` (`KR/Sim/Forms/Shift2.lean`): `sar`, `ror`, `rcl`, `rcr` with an imm8 or
cl count, `rol` with cl, `shld` with imm8 or cl, and `shrd` with imm8, all on 64-bit registers;
the same on 32-bit registers, plus `shl`/`shr` with cl and `shrd` with cl (27 forms). The batch
is appended to `S_A`, and `instrSim_shift2` to `instrSim_A`. The embedding `shift2_le_ext` and a
non-vacuity witness are in `KR/Ext/Shift2.lean` and `KR/Ext/Shift2Witness.lean`. The witness
applies `headline_ext` to one Kraken step of `sar rax, 4` and of `rcl rax, 1` on a laid-out
program. The §3.2 count-0 obligation was proved, and no form was excluded. There are 1110
hardware vectors in `test/hw/shift2/`, all agree (EXTEND-ABC, "Stage E3 as landed").

*Stage E4.* `S_extMisc` (`KR/Sim/Forms/ExtMisc.lean`): 16 forms. They are `movsx`/`movsxd`
(A-6, 8 forms), `bswap r64`/`r32` (A-7), `cld`/`std` (A-9), `nop n` (A-10), and `jmp r64`,
`jmp [m]` and `call [m]` (A-11, the target's canonicity taken from Kraken's `CanonSucc`). The
batch is appended to `S_A`, and `instrSim_extMisc` to `instrSim_A`. The embedding
`extMisc_le_ext` and a non-vacuity witness (`headline_ext` applied to one Kraken step of `movsxd
rax, ecx` and of `jmp rax`) are in `KR/Ext/ExtMisc.lean` and `KR/Ext/ExtMiscWitness.lean`. Not
done: `bt` (4 forms, budget; stage E11 proved them as `S_bt`). Excluded: `bts` (4 forms), because the model writes a wrong value
(I-8). There are 54 hardware vectors in `test/hw/extmisc/` (EXTEND-ABC, "Stage E4 as landed").

*Stage E5.* `S_addr32` (`KR/Sim/Forms/Addr32.lean`): address size 32 (the `67` prefix) for
`lea`, `mov` loads and stores, `mov` with an immediate, `movzx` from memory, and `xor`/`cmp` with a
memory operand (18 forms covering the 22 B-3 predicates, each with an optional index register).
The batch is appended to `S_B`, and `instrSim_addr32` to `instrSim_B`. The embedding
`addr32_le_ext` and a non-vacuity witness are in `KR/Ext/Addr32.lean` and
`KR/Ext/Addr32Witness.lean`. The witness applies `headline_ext` to one Kraken step of
`lea rax, [ebx + 8]` whose 32-bit sum wraps. The address lemmas `effaddr_p4_run` and
`krAddrIx32_eq` prove the §3.4 reading. The `…AW` register variants (`movzx r32, r8/ah..bh/r16`
with `aw` free) are in `KR/Sim/Forms/Addr32/RegAW.lean` and in `S_addr32`. There are 37 hardware
vectors in `test/hw/addr32/`, all agree, and 2880 G-enc rows (`test/genc/results-addr32.txt`),
2848 agree and 32 rejected by encoder and assemblers alike (EXTEND-ABC, "Stage E5 as landed").

*Stage E6.* `S_string` (`KR/Sim/Forms/Rep.lean`): `movs` and `stos`, with and without `rep`, at
widths 8-64 and address sizes 64 and 32 (32 forms). A `rep` form is one Kraken step and
`count + 1` model steps, proved by induction on the count (`rep_loop`). The batch is appended to
`S_B`, and `instrSim_string` to `instrSim_B`. The embedding `string_le_ext` and a non-vacuity
witness are in `KR/Ext/Rep.lean` and `KR/Ext/RepWitness.lean`. The witness applies `headline_ext`
to one Kraken step of `rep movsb` with count 2; the §2.3 (6) joint witness of the step1 route is
in `KR/Ext/RepJointWitness.lean`. There are 181 hardware vectors in `test/hw/rep/`,
all agree, and 32 G-enc rows (`test/genc/results-string.txt`), all agree (EXTEND-ABC, "Stage E6
as landed").

*Stage E7.* `S_rot816` (`KR/Sim/Forms/Rot816.lean`): `rol`, `ror`, `rcl`, `rcr` on 8- and
16-bit registers with a literal count whose masked value is at most the rotation width (8 or 16;
9 or 17 for `rcl`/`rcr`); no `%cl` form (8 forms, I-6 option (i)). The batch is appended to
`S_B`, and `instrSim_rot816` to `instrSim_B`. The embedding `rot816_le_ext` and a non-vacuity
witness are in `KR/Ext/Rot816.lean` and `KR/Ext/Rot816Witness.lean`; the witness applies
`headline_ext` to one Kraken step of `rcr bl, 2` and of `ror r10w, 3`. `Rot816/Excluded.lean`
proves the count bound exact for the model's rotation primitive. There are 728 hardware vectors in
`test/hw/rot816/`: all at admitted counts agree; at excluded counts the model is wrong for every
form, `rcl`/`rcr` included (EXTEND-ABC, "Stage E7 as landed").

*Stage E8 (partial).* `S_narrow` (`KR/Sim/Forms/Narrow.lean`): `add or and sub xor cmp test r, r`
and `inc dec not neg r` on 8-bit (including `ah ch dh bh`) and 16-bit registers (22 forms,
21 new: `inc r8` was already `Inc8`),
appended to `S_A`, with `instrSim_narrow` appended to `instrSim_A`. The embedding `narrow_le_ext`
and a non-vacuity witness are in `KR/Ext/Narrow.lean` and `KR/Ext/NarrowWitness.lean`; the witness
applies `headline_ext` to one Kraken step of `add ah, bl` and of `neg ax`. The 12 `op r, imm`
cells of A-12 were not done at E8 (stage E11 did them). There are 44 hardware vectors in `test/hw/narrow/`, all agree
(EXTEND-ABC, "Stage E8 as landed").

*Stage E9.* The extended encoder `Enc.encX` (`KR/Encoder/Vex.lean`: legacy SSE for the A-SSE
forms, VEX for `vmovups`, `vmovdqu`, `vpaddd`, `vzeroupper`, and `mulx`; `Enc.enc` otherwise) and,
in `KR/Glue/EncTransfer.lean`, `EncExt`, `Enc.encExtX : EncExt Enc.enc Enc.encX Enc.IsVex`,
`instrSim_transfer` (proved by Host substitution, so a scalar result over `Enc.enc` holds over
`Enc.encX` in programs that also contain VEX instructions) and `refinementFor_enc_restrict`.
`KR/Ext/EncXScalar.lean` instantiates them: `instrSim_ext_encX` and `headline_ext_encX` for the
`S_ext` forms outside `IsVex`. Decision D-N stays (a); `KR/Encoder/Core.lean` is unchanged. Gate
G-enc mode x checks the new encodings against GNU as and LLVM MC (`doc/evidence/genc.md`).

*Stage E10 (partial).* `headline_extX : RefinementFor Enc.encX S_extX` with
`S_extX := S_ext ∨ S_sse ∨ S_C` (`KR/Ext/SetX.lean`, `KR/HeadlineExtX.lean`). `S_sse` holds
four of the 16 legacy SSE forms, the register-register moves (`movups`, `movaps`, `movdqu`,
`movdqa`, each through both its opcodes);
`S_C` (VEX) is empty. `instrSim_extX_scalar` carries `instrSim_ext` to `Enc.encX` through
`ext_not_vex`; `headline_extX_step1X`, the `Enc.enc` headlines re-derived from `headline_extX`,
and a witness through `add`, `movaps` and `movdqu` (`KR/Ext/SseWitness.lean`) are proved. Not done at E10: the SSE memory
forms, `paddd`, `pshufd` and all of group C (stages E12-E15 did all of it except `vpaddd`/`mulx`
with a memory source). There are 48 hardware vectors in `test/hw/sse/`,
CPU against Kraken executed (EXTEND-ABC, "Stage E10 as landed").

*Stage E11 (mop-up).* `S_narrowRI` (`KR/Sim/Forms/NarrowRI.lean`): `add or and sub xor cmp test
r, imm` on 8-bit (including `ah ch dh bh`) and 16-bit registers (14 forms, 12 new: `TestRI8`
and `AndRI8` were already proved; every encoding the encoder emits: accumulator, `80/81/F6/F7`,
`66 83 ib`), appended to `S_A`, with
`instrSim_narrowRI` appended to `instrSim_A`; A-12 is now complete. The embedding
`narrowRI_le_ext` and a non-vacuity witness (`headline_ext` applied to one Kraken step of `add al,
5`) are in `KR/Ext/NarrowRI.lean` and `KR/Ext/NarrowRIWitness.lean`. There are 43 hardware vectors
in `test/hw/narrowri/`, all agree. E11 also adds `S_bt` (`KR/Sim/Forms/Bt.lean`): `bt r, r` and
`bt r, imm8` with a 64- or 32-bit base (4 forms, A-8 without `bts`), appended to `S_A`, with
`instrSim_bt` appended to `instrSim_A`; the embedding `bt_le_ext` and a non-vacuity witness
(`headline_ext` applied to one Kraken step of `bt rax, rcx` that sets CF) are in `KR/Ext/Bt.lean`
and `KR/Ext/BtWitness.lean`. Its 19 hardware vectors in `test/hw/bt/`, run before the proof, all
agree (EXTEND-ABC, "Stage E11 as landed").

*Stage E12 (partial).* `S_C` holds `S_vex` (`KR/Sim/Forms/Vex.lean`): `vmovups`/`vmovdqu`
between xmm or between ymm registers and `vzeroupper`, on a model-side VEX decode library
(`KR/Model/Lib/Vex.lean`). The VEX.256 stores stay excluded (I-7, `not_extX_ymm_store`), with
Lean statements of the model's store step (`store_ignores_upper`, `i7_store_step`). A witness
through `add`, `vmovdqu ymm` and `vzeroupper` (`KR/Ext/VexWitness.lean`) is proved. There are 82
hardware vectors (distinct encodings) in `test/hw/vex/`, CPU against Kraken executed. Not done at E12 (later stages
did all but the memory-source `vpaddd`/`mulx`): `vpaddd`, `mulx`, the VEX and SSE memory forms,
`paddd`, `pshufd`, and model-executed ymm vectors (EXTEND-ABC, "Stage
E12 as landed", with costs).

*Stage E13a (partial).* `S_C` also holds `S_vexPadd` (`vpaddd` xmm/ymm, three registers, both
source orders) and `S_mulx` (`mulx` r64/r32 with a register source, including hi = lo). The
model's `simd_add_spec` at 32-bit lanes is proved equal to Kraken's `packedBinOp 32 (+)` at any
width `32*k`, `k < 1024` (`KR/Model/Lib/Simd.lean`). Classifier `extXCB` and an encoded program
with both batches (`KR/Ext/VexCWitness.lean`; no Kraken run). There are 56 `vpaddd` and 140
`mulx` hardware vectors in `test/hw/vex/`, CPU against Kraken executed and the model executed
against Kraken, all agree. Not done at E13a: the
VEX memory forms (E15 did the C-1 ones; `vpaddd`/`mulx` with a memory source stay open) (EXTEND-ABC, "Stage E13a as landed", with costs).

*Stage E13b (partial).* `S_sse` gains the legacy SSE moves with a memory operand
(`SseMovLoad`, `SseMovStore`, `KR/Sim/Forms/Sse/MoveMem.lean`): `movups`, `movaps`, `movdqu`,
`movdqa`, load and store, base register with optional index and displacement, address size 64.
A witness through `add`, `vmovdqu ymm`, an aligned `movaps xmm3, [rsi]` and an aligned
`movdqa [rsi], xmm1` (`KR/Ext/SseMemWitness.lean`) is proved. The model does not raise #GP on a
misaligned `movaps`/`movdqa` (I-9); Kraken's step there is `False`, so no exclusion is needed.
There are 384 hardware vectors in `test/hw/sse/mem/`, CPU, Kraken and the model executed. Not done at E13b: `paddd`,
`pshufd` (E14 did them), rip-relative and address-size-32 SSE memory operands (EXTEND-ABC, "Stage E13b as
landed", with costs).

*Stage E14.* `S_sse` gains legacy SSE `paddd` and `pshufd` between xmm registers (`SseArithRR`)
and with a base-register memory source at address size 64 (`SseArithM`,
`KR/Sim/Forms/Sse/Arith.lean`, `ArithMem.lean`). The model's `pshufd` is proved equal to Kraken's
`shuffleDwords` for every input, and its `paddd` lanes reuse `simd_add_spec_packed`. A witness
`add; paddd xmm1, xmm2; pshufd xmm3, xmm1, 0x1b; ret` (`KR/Ext/SseArithWitness.lean`) is proved
through `headline_extX`. There are 248 hardware vectors in `test/hw/sse/arith/`: all register
and aligned memory cases agree on the CPU, Kraken and the model; misaligned memory cases are I-9.
Not done: rip-relative, base-less and address-size-32 memory sources, and a `headline_extX`
witness through a memory-form step (EXTEND-ABC, "Stage E14 as landed").

*Stage E15 (partial).* `S_C` also holds `S_vexMem` (`KR/Sim/Forms/VexMem.lean`): `vmovups` and
`vmovdqu` loads into xmm and ymm and stores from xmm, base register with optional index and
displacement, address size 64. The ymm stores stay excluded (I-7). A witness through `add`,
`vmovdqu ymm1, [rsi]`, `vmovups xmm9, [rsi + r8*8 + 8]` (r8 = 1) and `vmovups [rsi + 0x10], xmm2`
(`KR/Ext/VexMemWitness.lean`) is proved.
There are 432 hardware vectors in `test/hw/vex/mem/`, CPU, Kraken and the model executed: 324
agree, and the 108 ymm stores show I-7 (the model writes 16 bytes and 16 zeros). Not done:
rip-relative, base-less and address-size-32 VEX memory operands, `vpaddd`/`mulx` with a memory
source (EXTEND-ABC, "Stage E15 as landed", with costs).

*Stage EL.* `KR/Ext/Lift/{Kinds,Step1,Check,Headline}.lean`: the classifier `rspKindX` (the 85
forms `rspKind` calls `other`, with an indirect `jmp` as the new class `jmpInd`),
`StackDisciplineX`, `stackDisciplineX_of`, the lift `eventually_step1C_of_step1X`, the checker
`stackCheckX` with its soundness, `headline_ext_step1X`, `headline_ext_retX` and the old step1
and ret headlines re-derived from them. `KR/Lift/` is unchanged (`doc/evidence/lift.md` §8).
The joint witness of EXTEND-ABC §2.3 (6) (an `Eventually` run through `mul`, `rep movsb` and
`jmp *%rax`) landed with E6 (`KR/Ext/RepJointWitness.lean`).

---

## 7. Issues found so far

**I-1. Kraken: control transfers are not checked for canonicity. CONFIRMED (Lean proof,
model execution, native hardware). Corrected in this revision: the RSP half is an x86isa
artefact, not a Kraken bug.**
(Round 1 said "found by reading code, not exhibited"; that is superseded.) Source:
`doc/evidence/ISSUES.md`; `kraken-refinement/issues/1-noncanonical-control-transfer/` (commit `29c11ba`),
hardware probe in its `hw/` folder.

*I-1a. Branch targets: a genuine Kraken over-approximation.*
- *Confirmed by Lean proof, on both Kraken targets* (no `sorry`, no `native_decide`; `#print
  axioms` = `propext, Classical.choice, Quot.sound`):
  - fork `6930e39c` (`ForkRet.lean`, v4.36.0): `ret_to_noncanonical_eventually` (`ret` from
    rsp = 0x1000 holding `0x0000_8000_0000_0000` reaches that pc), `jmp_to_noncanonical`
    (`jmp *%rax`), both for every `[Layout] [Labels]`, hence every `Host`;
  - upstream `566929d1` (`UpstreamRet.lean`): the same, plus a version over a concrete
    `Layout retProg`, the exact shape `refinement` would consume.
- *Confirmed by execution of the model* on the same bytes and a related state, on both the
  vendored v4.36 model (`XRet.lean`) and v4.29 (`XRet_v429.lean`): `ret` gives `#GP
  :BAD-RETURN-ADDRESS TOS`; `jmp *%rax` gives `JMP-ADDR`; `call *%rax` gives `CALL-RIP`. The
  counterexample state satisfies every clause of R, so the round-0 `step_sim` is false.
- *Confirmed on hardware* (`hw/probe.c`, AMD EPYC 9254, Zen 4, 5-level paging, so canonical is
  57-bit there): `jmp *%rdi`, `call *%rdi` and `ret` to 2^56 each raise #GP(0) **at the branch
  instruction** (REG_RIP = the branch). The faulting `call` pushes nothing and the faulting `ret`
  pops nothing. Control: the same three to the canonical, unmapped 0x1000 transfer and then raise
  #PF at the target, and that `call` pushes its return address. 2^47, the address in the Lean
  witnesses, is canonical on this host (#PF at the target), but not on a 4-level machine or in
  x86isa. Kraken accepts every 64-bit target, so the bug exists at both widths.
- *What the SDM says* (Vol. 2 instruction pages, from the felixcloutier.com transcription, not the
  official PDF): JMP pseudocode "IF 64-bit mode and tempRIP is not canonical THEN #GP(0);", and
  under 64-bit mode exceptions "#GP(0) … If target offset in destination operand is
  non-canonical."; RET "#GP(0) If the return instruction pointer is non-canonical."; CALL near
  "tempRIP := DEST; … Push(RIP); RIP := tempRIP;" (its exception list was not retrieved). Intel
  and the hardware agree. The AMD manual (APM), the relevant one for the test host, was not
  consulted.
- *Not proved on the Kraken side:* `call *%rax`. It runs through the same unchecked code
  (`Semantics-fork.lean:931-941`), so this is by reading.

*I-1b. RSP: x86isa is stricter than hardware; Kraken is right.*
- Kraken's `ret_rsp_noncanonical` (`ret` at rsp = `0x0000_7FFF_FFFF_FFF8` leaves rsp =
  `0x0000_8000_0000_0000`) is proved on both targets, and the model errors there
  (`:NON-CANONICAL-STACK-ADDRESS`, also for `pop %rax`).
- **Hardware does not fault.** `ret $0x2000` from rsp = 2^56 − 4112 leaves rsp = 2^56 + 0xff8 and
  execution continues. The next `push` raises #SS(0) at the push. The SDM agrees: RET's
  pseudocode updates "RSP := RSP + SRC" with no check, and POP/PUSH list "#SS(0) If the stack
  address is in a non-canonical form", which is a check on the access. x86isa's `add-to-*sp`
  doc string says the manuals are unclear and that faulting early is the "safe" choice. (The exact
  `ret`-at-top-8 state cannot be built in Linux user space, because the kernel never maps the
  last page below the boundary. `ret imm16` uses the same update rule.)
- Kraken behaves like the hardware here. A later access through the non-canonical rsp is not in
  `dmem`, because MemAgree requires `dmem` to be canonical, so Kraken fails exactly where the
  hardware faults.
- Cost to the theorem: the rsp conjunct of `CanonSucc` and the `pop %rsp` exclusion remain,
  relabelled as model artefacts (§2.5, §4.4).

*Common to both halves.*
- *Limits of the exhibit:* the issue folder's model runs used the trivial source and the round-0
  mode state (review E-7). SATISFIABILITY-2 then reproduced both `ret` cases through the round-1
  harness, from the literal `userInit` at CPL 3, under all three choice sources (§5.6, finding 5).
  Hardware: one AMD machine, user mode, near transfers only. Not tested: Intel hardware or Intel
  SDE, far transfers, `iret`/`sysret`, LAM/LASS.
- *leanVM theorem touched* (confirmed by reading): `verify_correct`
  (`formal/lean_sig_asm/NativeRustcX64/Xmss.lean:136-177`) and `verify_confined` (`:221ff`).
  `retAddr` occurs only in `hRetAddr` and in the conclusion `finalState.pc = retAddr`. `StackOk`
  (`Elf/X64/Basic.lean:73`) only bounds rsp by `2^64`. `grep -i canonical` over
  `formal/lean_sig_asm` and `formal/elf` finds nothing. So nothing forces `retAddr`, rsp, the
  stack span or any buffer address to be canonical. The witnesses `elf_witness.py` emits happen
  to be canonical. The I-1a part is a false hardware claim for a non-canonical `retAddr`. A
  related point outside I-1 proper: Kraken accepts a memory access to a non-canonical address in
  `dmem`, which hardware faults (#GP/#SS). Our R excludes it (MemAgree: `dmem` canonical).
  leanVM's statements do not.
- *Assessment.* Harmless for every real run (Linux maps nothing non-canonical, and the entering
  `call` already succeeded). Even so, Kraken is not a sound abstraction of x86 for non-canonical
  branch targets, and leanVM's statement asserts something false about hardware on part of its
  domain.
- *Resolution:* decision D-A. The report to Kraken (fork and upstream) should ask for a check on
  branch targets (`ret`, `jmp r/m`, `call r/m`) only, not on RSP updates. Reporting is the user's
  call.

**I-2. leanVM ELF witness: instruction sizes shift after a zero-byte `.p2align`. CONFIRMED
(one sub-step inferred).** (Round 1 listed the LLVM run as not done; superseded.) Source:
`doc/evidence/ISSUES.md`; `kraken-refinement/issues/2-elf-witness-align-drift/`.
- *Confirmed by execution.* LLVM 23.1.1 (leanVM's rustc 1.99.1 pin, via rustc `global_asm!` as
  a stand-in for `clang -c`; `rust-lld`; `llvm-objdump`) and GNU 2.42 both emit **0 bytes** for
  the in-body `.p2align 4` at line 2482 (`xmss_verify`) and line 4328 (`wots_leaf`).
  `elf_witness.py`, run unmodified, prints `OK … 8 functions byte-identical` on both ELFs and
  writes a Host witness with 213 sizes for `xmss_verify`'s 214 `.instr` directives and 569 for
  `wots_leaf`'s 570 (counts from leanVM's own ingest under v4.36, `ingest/Count.lean`).
- *First divergence:* `xmss_verify` `.LBB4_2` at witness `0x204b48` vs real `0x204b40`; 166 of 219
  directives misplaced; byteLen 912 vs 911. `wots_leaf`: 140 of 588 misplaced. The other 6
  functions match exactly (control).
- *Inferred, not executed:* that `flatSecsOk` still passes on the generated witness (recomputed
  from the definitions; the witness was not elaborated, which needs leanVM's full build); and that
  return addresses pushed by `call`s in the shifted regions differ from hardware's. Label-relative
  data addresses do not depend on pc, so the functional result is unaffected.
- *Second fragility found on the way:* the script's NOP merge recognises only `nop…`/`data16 nop…`
  spellings; GNU objdump's `cs nopw`/`xchg %ax,%ax` produce a further spurious drift unless
  renamed. Worth reporting to leanVM with I-2.
- *Consequence for this project:* `Encodable` is unsatisfiable at the true layout for these two
  functions under `instrSize_pos`, and the witness layout fails the byte check from `0x204b40`.
  Decision D-B.
- *Since stage ELF (2026-12-08):* I-2 does not arise at the PR's head 3a2085219b on the ELF
  leanVM's own recipe links: no `.align` is empty at its ELF address (`headline_990_layout`, and
  `scripts/check-layout.py` against leanVM's `elf_witness.py` layout: 0 of 6 functions drift), and
  xmss_verify (wots_leaf inlined) is `Encodable` in `verifyHost`. leanVM's witness script at that
  head has a count check that catches the I-2 pattern; a draft per-directive check is in
  `issues/2-elf-witness-align-drift/drafts/` (`doc/evidence/claimE.md` §2). D-B stays open for
  ae850bda and for any future empty align.

**I-3. Reproducibility.** The translator and generated Sail are not under version control (§4.4).
*Closed by round 4 stage U1:* `vendor/translator/` pins the translator and its patch, and
`scripts/regen-model.sh` reproduces `vendor/x86isa` byte-for-byte from a clean copy (§4.4;
doc/design/EXTEND-4.md, "Stage U1 as landed").

**I-4. Kraken: `.align a, p` with a non-NOP fill byte is a no-op in Kraken, code on x86.
CONFIRMED (Lean proof on the Kraken side, `R` proved, model executed, native hardware).**
Upstream report: AeneasVerif/kraken#303. Source: `issues/3-nopalign-fill/` (README, Lean files,
`repro.sh`/`repro.out`, `gas-padding.sh`/`.out`, `hw/`).
- *What.* `Operation.nopalign (alignment : Nat) (pad : Option Nat)` prints as `.align a, p`;
  `pad` is the fill byte (this document called it a max-skip bound until this revision; §3.8 and
  §4.3 are corrected). Kraken's semantics is `next s` whatever `pad` is (fork
  `Semantics.lean:944`). GNU `as` 2.42 pads with NOPs only when `pad` is absent or its low byte is
  0x90, and otherwise repeats the byte (1222 measured cases: 1200, plus 22 for pads 0x190 and 0x100).
- *Exhibit.* `.align 16, 0` at 0x40100E becomes `00 00` = `add %al,(%rax)`.
  `AlignIssue.lean` proves: Kraken's only successor is the same data at pc 0x401010
  (`kraken_step`, `kraken_successor_unique`); `R` holds between Kraken's start state and the model
  state `σ0 a` for every rax `a` (`R_holds`, under the encoder `alignEnc` that follows
  `alignPad`, `encodable`); zero model steps do not relate (`not_R_zero_steps`); any related model
  state has rip 0x401010 and the data byte 0 (`R_successor_needs`). `not_stepSim_of_run` derives
  `¬ StepSimFor alignEnc S` for every `S` containing the form from two facts about the model run
  (step 1 writes 0x10 to the data byte; step 2 fails). Those two facts are evaluated by `#eval`,
  so the compiled evaluator of the vendored model is trusted for them; a kernel proof of a
  concrete model step does not finish (§6.3). The native run (AMD EPYC 9254) changes the byte
  from 0x00 to al.
- *Assessment.* A soundness bug: Kraken proves a postcondition the machine can falsify (memory
  changed, or a fault when rax is unmapped). leanVM is not affected: its ingest accepts only the
  one-argument `.p2align k` in code.
- *Resolution.* No user decision needed: such forms are to be excluded from every proved set
  (`NopAlignFill`, §4.3; not yet referenced by a statement, so until `SupportedTarget` exists a
  chosen `S` must be disjoint from it), and the encoder follows `alignPad`.

**I-5. Kraken: the Intel printer prints a symbolic shift count without `OFFSET`. CONFIRMED (fork
and upstream `120924f9`).** `ToString ShiftCountExpr` in `PrintIntel.lean` prints `.imm8 v` with
plain `toString`, so `shl rbx, L` reads `L` as memory in Intel syntax. GNU as 2.42 rejects it;
LLVM MC 23.1.1 silently assembles a different instruction (APX `shl rbx, QWORD PTR [L], 1`).
Kraken's own `att2intel` produces it from valid AT&T `shlq $L, %rbx`. Small impact (the count is
8 bits); not in leanXMSS. Found by gate G-enc (`doc/evidence/genc.md`, F5). Draft issue (to be
posted by a human): `issues/4-intel-shift-count-offset/drafts/kraken-issue.md`; fix, one line,
checked to type-check on upstream.

---


**I-6 (F1). x86isa model as translated to Lean: 8- and 16-bit rotates by a count above the width shift instead of rotating. CONFIRMED (Lean, both ends of the step).** `rotate_left_bits`/`rotate_right_bits` (`vendor/x86isa/Out/Prelude.lean:370-388`) use the unreduced count, so `x >>> (8 - 9)` is a shift by a negative amount. `rol al, 9` (`C0 C0 09`) on `al = 0x80`: Kraken gives `0x01`, CF = 1, as the Intel SDM specifies and as an AMD EPYC 9254 does (`doc/evidence/hw-model.md`, `issues/6-model-narrow-rotate/`: all 436 MODEL WRONG vectors of that run are 8/16-bit `rol`/`ror` with masked count above the width; the run's one other model-vs-CPU difference is a page-granularity artefact); the model gives `0x00`, CF = 0 (`test/c2-aluImm/RolI8Finding.lean`). Attribution to the Sail translation rather than ACL2 x86isa is by inspection. No form of `S_xmss` uses an 8- or 16-bit rotate, so the headline is unaffected; `rol r8, imm8` is left out of `S_aluImm` (`doc/evidence/c2-aluImm.md`). It is a defect in the reference model that the refinement found because Kraken disagreed. *Extension (stage E7):* `rcl`/`rcr` at 8 and 16 bits have the same defect (masked count above 9 or 17), on hardware too (`test/hw/rot816/`: 247 MODEL WRONG vectors, all at excluded counts, Kraken equal to the CPU in each). `S_rot816` admits the four rotates at 8 and 16 bits only with a literal count whose masked value is at most the rotation width, and no `%cl` form (decision D-L (i)); `KR/Sim/Forms/Rot816/Excluded.lean` proves that bound exact for the model's rotation primitive. `issues/6-model-narrow-rotate/`.

**I-7. x86isa model as translated to Lean: the VEX.256 store `vmovups`/`vmovdqu [m256], ymm` writes the low 128 bits and 16 zero bytes. FOUND BY READING (EXTEND-ABC §3.5); CONFIRMED ON HARDWARE at stage E15.** `x86_operand_to_zmm_mem` stores through `wme_size … (bits_of_int operand 128)`, so the upper half of the ymm register never reaches memory, while Kraken's `storeAvx` stores all 32 bytes. For a state with ymm[255:128] ≠ 0 the successor memories differ, so (by reading; the Lean below proves the store step and Kraken's bytes, not the negation of `InstrSimFor`) `InstrSimFor` is false for these two forms. Decision D-Q (i): static exclusion, no C predicate admits a ymm store. `S_C` admits VEX register moves, `vzeroupper`, `vpaddd`, `mulx`, and `vmovups`/`vmovdqu` loads at xmm and ymm and stores at xmm only (`S_vexMem`, stage E15); `not_extX_ymm_store` (`KR/Ext/VexI7.lean`) checks the exclusion against `S_extX`. `KR/Model/Forms/Vex/StoreI7.lean` proves the cause (`store_ignores_upper`: the store step on a 256-bit value equals the step on its low 128 bits) and its instance for the ymm values 2^200 + 5 and 5 (`i7_store_step`), and that Kraken's bytes differ for them (`i7_kraken_bytes`). Hardware cell of EXTEND-ABC §6, run at stage E15: all 108 ymm-store vectors of `test/hw/vex/mem/` (`run_vexmem.out`; AMD EPYC 9254; CPU, Kraken and the model executed, the model under the trivial choice source) show CPU = Kraken = the 32-byte store and the model writing the low 16 bytes and then 16 zero bytes. `issues/7-model-vex256-store/`.

**I-8. x86isa model as translated to Lean: `bts` (and, by the same code, `btr`/`btc`) with a register base writes a wrong value. CONFIRMED (native hardware; cause by reading).** `x86_bts_0f_ab` (`vendor/x86isa/Out/Bit.lean:117-199`) and `x86_bt_bts_btr_btc_0f_ba` compute the new base as `changeSlice_int (toNatInt bitbase) bitoffset 1 1` (`Out/Prelude.lean:408-409`). That is `set_slice_int 1 x low …`, and under lean-sail v6 (`c816ea7a`, `Sail/Common.lean:255-256`) `set_slice_int len n lo x` took `len` as the width of the whole result. The value was therefore cut to one bit before the update, and the result was 0 or −1 instead of `x` with bit `low` set. Under the v6 pin, on this machine's CPU, `bts %rcx, %rax`, `bts $63, %r8` and `bts %ecx, %eax` were MODEL WRONG, while Kraken and the CPU agreed (`test/hw/extmisc/run.out`, cases `bts64_reg`, `bts64_imm` and `bts32_reg`). Attribution to the Sail translation rather than ACL2 x86isa is by inspection. `bts` was excluded from the proved set until round 2 stage S3 (it was in no batch predicate; EXTEND-ABC "Stage E4 as landed"); `bt`, which writes no register, agrees on all 5 vectors and is proved as `S_bt` (stage E11, 19 more vectors in `test/hw/bt/`). `btr` is not a Kraken operation; `btc` is an upstream Kraken operation. **Fixed upstream and consumed (round 2, stage S3):** rems-project/lean-sail `aa16711` makes `set_slice_int` replace only `len` bits at `lo` (now `vendor/lean-sail/Sail/Common.lean:246-248`); the vendored lean-sail moved to `main` `e4745c82` (the only local change is the toolchain), after which the three vectors agree (`test/hw/s3/rerun-extmisc.out`) and `bts` and `btc` with a 64-, 32- or 16-bit register base are proved as `S_bts` and `S_bts16` (58 more vectors in `test/hw/s3/`, all agree; `doc/design/EXTEND-2.md`, "Stage S3 as landed"). The other users of `changeSlice_int` (`div`/`idiv`, paging, far `jmp`/`call`, segmentation) change meaning with it; none is in a proved set. `issues/8-model-bts/`.

**I-9. x86isa model as translated to Lean: a misaligned `movaps`/`movdqa` with a memory operand completes instead of raising #GP. CONFIRMED (native hardware, Kraken and the model executed; cause by reading).** The handlers (`vendor/x86isa/Out/MoveSse.lean`) pass `inst_ac? := true` to `x86_operand_from_modr_m_and_sib_bytes`/`x86_operand_to_xmm_mem`, which check alignment only when `inst_ac? && alignment_checking_enabled_p ()` (the #AC check, `Out/DecodingAndSpecUtils.lean:548`, `:592`); under `UserMode64` that is false, and no 16-byte check remains. The plan had already read this behaviour (EXTEND-ABC §1.3 row A-14). In `test/hw/sse/mem/run_mem.out`, all 128 misaligned `movaps`/`movdqa` loads and stores raise SIGSEGV (si_code 128, a #GP) on the CPU, Kraken's step is `gp_unaligned`, and the model completes the access. No exclusion: Kraken's step is `False` there, so `InstrSimFor` asks nothing, and the aligned forms are proved (EXTEND-ABC "Stage E13b as landed"). The same holds for `paddd` and `pshufd` with a memory source (stage E14: 96 misaligned vectors in `test/hw/sse/arith/run_arith_mem.out`, the same three-way result). Whether ACL2 x86isa or the translation drops the check is not established. Round 3 stage T2 found the same behaviour in a second handler family, the VEX aligned moves `vmovaps`/`vmovdqa` (`x86_vmovaps_vmovapd_vmovdqa_vex_a`/`_b`, `Out/MoveVex.lean`, `inst_ac? := true`): 84 misaligned vectors in `test/hw/t2/vec/run.out` and 90 (with the legacy forms) at address size 32 in `test/hw/t2/a32/run.out`, the same three-way result; no exclusion (`doc/design/EXTEND-3.md`, "Stage T2 as landed"). `issues/9-model-sse-align/`.

**I-110. x86isa model as translated to Lean: `btc [m], r` accesses one byte where the CPU accesses the operand-size word (round 3, stage T4). CONFIRMED (native hardware; cause by reading).** `x86_btc_0f_bb` (`vendor/x86isa/Out/Bit.lean:285`, read at line 336, write at line 367) computes the byte that holds the bit and loads and stores that byte; the CPU and Kraken (`.btc` with a memory destination and a register offset) load and store the operand-size word that holds it. The bit and CF agree; the bytes accessed differ, so a word straddling into an unmapped page faults on the CPU and in Kraken and completes in the model (6 probes in `test/hw/t4/run.out`, evaluated in Lean in `test/hw/t4/issues/i110.out`). Kraken fails there, so no refinement is contradicted, but `btc [m], r` is not proved (it needs a lemma relating the two stores) and stays out of every set. Whether ACL2 or the translation holds the defect is not settled. `issues/110-model-btc-bitstring-width/`.

**I-111. x86isa model as translated to Lean: `btc [m], r` at address size 32 does not wrap the bit address (round 3, stage T4). CONFIRMED (native hardware; cause by reading).** At address size 32 `x86_btc_0f_bb` (`Out/Bit.lean:332`) adds the bit offset's byte part to the address as an unbounded integer and does not reduce it modulo 2^32; the CPU and Kraken do. In 3 probes the model faults and the CPU and Kraken complete (`test/hw/t4/run.out`, `test/hw/t4/issues/i111.out`), so the simulation of this form is false; it is excluded (`not_extX_upstream_ops`). `issues/111-model-btc-addr32-wrap/`.

**I-130. Kraken vs this AMD CPU: `sha256rnds2`/`sha256msg1`/`sha256msg2` with a misaligned memory source (round 3, stage U2). CONFIRMED (native hardware).** Kraken raises #GP (`checkAlign`, as the SDM's Type 4 class says); the Zen 4 CPU completes (21 of 154 alignment cases). Kraken is the stricter side, so no proved property is contradicted; memory forms are outside stage U2. `issues/130-kraken-sha-align-amd/`.

**I-131. Hand-written semantics (`KrakenRefinement/Manual/`, round 3, stage U2): the VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state was not modelled. FOUND BY REVIEW; CLOSED (round 4 stage S, user decision 2026-12-10).** Round 3 pinned CR4.OSXSAVE = 0 and XCR0 = 0, so the 20 VEX/EVEX cells of `S_D` were proved in states where the SDM, and a CPU, raise #UD (`osxsave_gap`, removed). Stage S models the check in `faultM` and pins CR4.OSXSAVE = 1, XCR0 = 0x2E7 (§3.3); `pinned_xsave_enabled` replaces `osxsave_gap`. `issues/131-manual-osxsave-xcr0/`.

**I-160. x86isa model (ACL2 x86isa 7b6e9d0703 and its translation): no VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 lacking the state (round 4, stage S). CONFIRMED (Lean, model execution); not observable on hardware.** `chk_exc_fn` reads neither, and the VEX/EVEX dispatchers call it with the context `":LEGACY"`; Lean: the model's exception check of these forms passes with OSXSAVE = 0 and XCR0 = 0 (`Model.XsavePin.chk_exc_legacy_run_r3`, a fact about `chk_exc_fn`, not a whole step); execution: the model completes the step of `vmovdqu xmm0, xmm1` and 7 other VEX vector forms with OSXSAVE = 0 and XCR0 = 0 (`test/hw/r4-S/`: 8 VEX vector forms, the same state under four CR4/XCR0 values; the 5 VEX GPR forms of the same run, BMI1/BMI2 of exception Type 13, have no such #UD in the SDM, so the model is right there). Harmless for the statements: the pin satisfies the SDM's condition. `issues/160-model-no-osxsave-ud/`.

## 8. Decisions (one table; replaces round 0's Q1–Q4)

| ID | Question | Options (cost) | Recommendation | Default if no answer |
|---|---|---|---|---|
| **D-A** | Canonical-successor gap (I-1) — **DECISION NEEDED (user)** | (a) `step1C` side condition: leanVM proves `Eventually step1C`. Cost (§2.5): Not measured; G4a (M3) measures it. Lower bound, if G4a succeeds through `eventually_step1C_of_inv_until`: leanVM keeps its ~300 `Eventually (step1 …)` lemmas and proves one inductive canonicity invariant per function, re-established at every program point (which return-address slots hold canonical values, the frame offset at each pc, that no store overwrites them), plus canonical-stack, canonical-`retAddr` and canonical-code hypotheses on the top theorems. Upper bound, if it does not: about 300 statements and the fork's step tactics change. **Update (stage LIFT):** the generic lift `eventually_step1C_of_step1` (`doc/evidence/lift.md`) removes the per-function invariant. leanVM's `step1` lemmas stay as they are; what is left is the hypotheses of `headline_step1`: `ProgIn` and `Encodable` as before, a kernel-decided `stackCheck` per program, a start state with `rsp` within 4 KiB of mapped memory (`StackNear`) and an address-space margin (`DomMargin`), and a postcondition with a canonical pc and rsp (a canonical return address). Not yet measured on a leanVM proof. **Update (stage COMPOSE, 2026-12-08):** measured on leanVM's proofs at 3a2085219b (`doc/evidence/compose.md`): no line of leanVM's proofs changed; `stackCheck` passes in the kernel on the six programs and on `verifyHost`; a mapped rsp follows from leanVM's `StackOk`; `DomMargin` and a canonical return address are not implied by leanVM's preconditions and stay hypotheses of the composed theorems, shown satisfiable on synthetic start states. (b) Weaker disjunctive conclusion (no leanVM cost; weak result). (c) Fix Kraken and target the fixed fork: a Kraken PR plus the same canonicity facts in leanVM; equal to (a)'s cost if the old `step1` is kept alongside the fixed one (the lifting lemma applies), otherwise inside leanVM's proofs (*inferred*). | (a) as the provisional default (sound on either cost); report I-1a (branch targets only) to Kraken so that (c) can follow. (c) removes only the pc half: the rsp half is an x86isa artefact (§2.5). The choice between (a) and (c) rests on timing and ownership of the fix, not on cost. | (a) |
| **D-B** | Zero-byte alignment vs `instrSize_pos` (I-2) — **DECISION NEEDED (user)** | (i) leanVM re-ingests without empty aligns, plus a count check in the witness (leanVM tooling change; proofs re-run, generated). (ii) The fork allows size-0 `.nopalign`, or makes alignment a directive (Kraken change; leanVM rebuild; `inert_of_size_zero`-style lemmas need revisiting). (iii) Erase empty aligns in our theorem plus a transfer lemma: **not feasible as a pure transfer**, because erasing a size-1 directive shifts every later label address and every pushed return address, so `Eventually` at leanVM's (wrong) layout implies nothing at the ELF layout. (ISSUES.md's option 3, "erase empty aligns plus a `nopalign = next s` lemma", is the same idea; it would work only if leanVM's proofs were redone at the erased program's layout, which is option (i).) (iv) **New in round 2:** build with `-C llvm-args=-align-loops=1`, which removed all in-body aligns in a one-function rustc 1.99.1 test (ISSUES.md; not tried on the corpus). Cost: the pinned assembly changes, so leanVM re-pins and re-checks its proofs; codegen may slow slightly. | (i), plus the count check now (it turns silent drift into an error); (iv) as an alternative if leanVM prefers changing flags to changing ingest. Report I-2 to leanVM. | (i) |
| **D-C** | Load bias — **DECISION NEEDED (user)** | (a) ∀ b via `encode_shift` + `PositionIndependent` (one lemma + one check). (b) ET_EXEC / one bias only (no cost; weaker Claim E). | (b) first, then (a) | (b) |
| **D-D** | Freeze timing and the parametric statement — **DECISION NEEDED (user)** | (1) Freeze at M0 with `Supported` = the full target (no program result before M6; a dropped form breaks the frozen file). (2) `StepSimFor S`/`RefinementFor S` parametric; draft at M0, **freeze after M3 + the M5 pilot**; program results allowed for any proved `S`. | (2) | (2) |
| D-E | Adopt `Frame` (former Q1) | Adopt (catches missing writes; needed for confinement) / drop | Adopt | Adopt |
| D-F | Exact literal `userInit` with CPL 3 (former Q4, revised) | Literal pin (§3.3) / per-bit pins | Literal pin | Literal pin |
| **D-G** | Pilot go/no-go thresholds (§6.3) — **DECISION NEEDED (user)** | as proposed (≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines per form, marginal) / user's numbers | as proposed | as proposed |
| **D-H** | Narrow settled decision 5 to address size W64 — **DECISION NEEDED (user)** (reviews E-4, F-5, G-4, H-9) | Narrow (the corpus uses no addr32) / keep addr32 (cost: an encoder 0x67 path under G-enc, and a decision on repString's W32 count-0 `undefined` case) | Narrow, in `S` only (`formOf`/`targetForms`); compiled `ProgIn` unchanged | Narrow in `S` only |
| **D-I** | Confirm fork `6930e39c` on v4.36.0 as the target (CONTEXT settled item 10 left it open; former Q3) — **confirm only** | Confirm / move to upstream (cost: port the statements, since `step1`, `Labels` and `Layout` change shape; R and the model side carry over) | Confirm (leanVM depends on the fork; §6.2) | Confirm |
| D-J | Signals and the red zone (Kraken #92; §3.9) | (1) Keep `RefinementFor` only (no signals; the §4.2 idealisation). (2) Add `RefinementSigFor W` as an additional, stronger-hypothesis variant with `W` a parameter, clobbers at Kraken step boundaries, in the data-memory domain only (done; proved from `StepSimFor`). (3) Model signal delivery inside x86isa (not possible: the model has no signals). | (2), with `W` chosen per deployment (Linux x86-64 frames with AVX-512 XSAVE state are a few KB); the main theorem is unchanged | (2) as an option; leanVM may keep proving `Eventually step1C` |
| D-K | R's CR4 pin for VEX (EXTEND-ABC §4.3) | (a) keep and document; (b) a parametric pin in a separate statement stage; (c) pin OSXSAVE = 1 | (a) | **Adopted (a)** (2026-12-08): the model's VEX path reads neither CR4.OSXSAVE nor XCR0; the gap is documented. Round 3 stage U2 extended the same gap to the hand-written VEX/EVEX handlers. **Superseded by (c) (2026-12-10, user decision; round 4 stage S):** the pin has OSXSAVE = 1 and XCR0 = 0x2E7 (§3.3), `Manual/` models the #UD (I-131 closed); the model's own omission is I-160 |
| D-L | I-6 policy | (i) static exclusion; (ii) a guarded `RefinementForG`; (iii) a postprocess patch | (i) | **Adopted (i)**: `S_rot816` (E7) |
| D-H (re-opened) | Address size 32 (EXTEND-ABC §3.4) | include (B-3); keep narrowed | include | **Adopted: include**: `S_addr32` (E5), `S_string` at address size 32 (E6) |
| D-M | Tier-2 widths (A-12/A-13) | yes, as E8; defer | yes | **Adopted: yes**: `S_narrow` (E8), `S_narrowRI` (E11) |
| D-N | How SSE/VEX enter the encoder | (a) separate `Enc.encX` plus transfer lemmas; (b) edit `Enc.encodeAt` in place | (a) | **Adopted (a)**: `instrSim_transfer` proved in E9; `KR/Encoder/Core.lean` unchanged |
| D-O | Literal-only counts for narrow rotates | literal only; also kernel-decided label values | literal only | **Adopted: literal only** |
| D-P | The §1.7 residue of EXTEND-ABC (269 cells, 94 addressing-mode variants) | leave out and record; add stages | leave out, record | **Adopted: leave out, record** (EXTEND-ABC §5.1 "Final coverage") |
| D-Q | I-7 policy (model's ymm store) | (i) static exclusion; (ii) a guarded statement; (iii) a postprocess patch | (i) | **Adopted (i)**: `not_extX_ymm_store` |
| D-R | The step1 route for the forms `rspKind` calls `other` | (a) parallel `rspKindX`/`StackDisciplineX`; (b) in-place edit of `KR/Lift/Kinds.lean`; (c) leave out | (a) | **Adopted (a)**: stage EL |

**Dropped:**
- *Q2 (`univChoice`)* is moot: T2 already makes the model generic over `SailChoice`, and the
  theorem is `∀ [SailChoice]`.
- *Q3 (fork vs upstream)* is now row D-I (confirm only).

### Risks, re-ranked (each with trigger → milestone → mitigation)

1. **Proof cost through the generated decoder.** Trigger: pilot over threshold → M5 → §6.3 layers;
   narrower S.
2. **Model/toolchain churn invalidating proofs.** Trigger: regeneration or a Lean bump → any →
   two-layer bridge; generated dispatch modules.
3. **D-A unresolved; the per-function canonicity invariant is unmeasured** (cost range in §2.5) →
   M3 → G4a, via `eventually_step1C_of_inv_until`. (Since stages LIFT and COMPOSE: no per-function
   invariant is needed, and the cost on leanVM 3a2085219b is two kept hypotheses, §2.5. D-A
   itself is still unresolved.)
4. **I-2 / D-B blocks G1/G2b on XMSS** (confirmed) → M2 → G1 starts on SPHINCS, G2a uses a
   synthetic Host; D-B option (i) or (iv) is external. (Since stage ELF: not at 3a2085219b, where
   I-2 does not arise; still at ae850bda.)
5. **Slice too small for the corpus.** CORPUS shows the signatures fully covered at mnemonic
   level, the verifier at 99.9%. The check is mnemonic-level only, so form gaps may remain →
   M2 → form-level `targetForms`. The verifier needs Kraken additions.
5a. **Lockstep evidence is concrete and limited** (§5.6 limits: lower half, DF = 0, few SSE/string
   forms, GNU bytes, callees but not the top functions) → M3 → coverage counts per form, top
   functions, hardware/SDE.
5b. **Model stronger than hardware on feature-gated and alignment behaviour** (TZCNT vs BSF; no
   #GP for unaligned `movaps` at AC = 0) → M3/M6 → §3.8 exclusions, GT-hw with unaligned operands;
   for the round-2 forms of `S_ext`/`S_extX`, a stated CPU-feature and `bsr` zero-source
   assumption instead of an exclusion (§3.8, §4.4; open coordinator decision).
6. **Kernel cost of per-binary checks** → M2 → Bool checkers, prefix sums (§5.2).
7. **Encoder must reproduce LLVM MC's choices** → M2 → hints, G-enc.
8. **Lockstep false alarms** → M3 → the search walker (§5.3).
9. **`ExtDHashMap` dependent `get?` reasoning, `assert`/`Unreachable` residues** → M5 →
   `@[x86_simp]` lemmas.
10. **`Frame` proof cost for `rep` and store footprints** → M5/M6.
11. **Shared bugs, hand-written layer** → M3/M6 → GT-acl2, GT-hw, re-check entry condition.
12. **Fork drift** (personal repository, leanVM bumps) → any → pin, re-check on bump.
13. **Reproducibility (I-3)** → before freeze → §4.4.
14. **Decoder look-ahead** → M3 → lockstep σ loads only R's bytes.
15. **No effort estimate yet** → after M5.

---

## 9. Glossary

- **app-view**: x86isa without paging; key = low 48 bits of the linear address.
- **Canonical**: bits 63..47 equal.
- **CanonSucc / step1C**: the provisional canonical-successor condition (D-A).
- **Claim G / Claim E**: the general theorem / the per-binary end-to-end claim (§4).
- **dmem**: Kraken's data memory.
- **Encodable / encode / Hint / G-enc**: §3.1, §4.3.
- **Eventually**: Kraken's inductive "reaches post".
- **FA / FN / US**: false assurance / false negative / unsound (§4).
- **Frame / SameDom**: what the x86 step leaves alone / dmem domain unchanged (§3.1).
- **Host**: the fork's program-plus-layout class (`Kraken/X64/WP/Host.lean`). **Placed** is
  leanVM's placement predicate (`Elf/X64/Basic.lean:94`).
- **R**: the relation (§3). **ProgIn S / SupportedTarget**: the instruction-set hypothesis (§3.8).
- **SailChoice**: the class over which the post-processed model is generic (T2).
- **T1–T4**: the post-processing steps of the vendored model (§4.1).
- **GT-acl2 / GT-hw**: model vs ACL2 / model vs hardware differential test gates (§4.4; round 1 named them T1/T2).
- **UserMode64 / userInit**: the pinned user-mode configuration (§3.3).
