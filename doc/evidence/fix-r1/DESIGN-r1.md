# Kraken ↔ x86isa refinement: design

Status: **round 1** (revised after four adversarial reviews, A–D). Nothing here is compiled.
Every Lean block is a **sketch, not compiled**. "Verified" means I read the cited line or ran
the cited command. "Inferred" means I reasoned about it but did not check it in code or by
running it. All evidence agents (CORPUS, TOOLCHAIN, SATISFIABILITY) have reported, and their results are integrated (§5.4, §5.5, §6.2). No PENDING markers remain.
Items the user must decide are marked **DECISION NEEDED (user)**. The rest of the design
assumes my recommended option, labelled *provisional*. The round-0 text is at
`<run>/fix-r1/DESIGN-r0.md`, and every change is listed in `<run>/DEFENCE.md`, section
"Amendments, round 1".

Pinned inputs (as of 2026-12-07):

| Artifact | Revision | Path / evidence |
|---|---|---|
| Kraken (target: leanVM's fork) | `kevaundray/kraken@6930e39c`, Lean `v4.36.0` | `kraken-refinement/lakefile.toml` requires it; copies in `<run>/fork/` |
| Kraken (upstream, reference only) | `566929d1`, `nightly-2026-09-21` | `/home/devops/riscv-fuzz/kraken` |
| leanVM | PR #992 on #990 on #989, head `554e31c203` | `/home/devops/leanEthereum/leanVM` |
| x86isa model | ACL2 `78cd95e` → translator (**uncommitted**, §4.4) → Sail 0.20.3 → lean-sail v6 `c816ea7a` (+ `vendor/lean-sail-v4.36.patch`) → post-processing T1–T4 (`scripts/postprocess_model.py`) | `kraken-refinement/vendor/x86isa`, committed in `kraken-refinement` `fc9cfe4`; `PROVENANCE` records the input sha256 `68e4d98b…` |
| Corpus | leanVM recipe reproduced byte-identically (sha256 `4cd020e3…` = leanVM's pin) | `kraken-refinement/corpus/`, commit `6fcce96`; `<run>/CORPUS.md` |

`<run>` = `/tmp/claude-1001/-home-devops-riscv-fuzz/98e4862d-e7ce-41fb-865c-27d91dea821d/scratchpad/lifecycle-design`.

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

**First result, before any proof.** This review already found a disagreement. Kraken lets
`ret`, `call`, `jmp` and the stack instructions move to *non-canonical* addresses (the top
16 bits not a sign extension of bit 47). Real x86 and x86isa fault there instead. As a
consequence, leanVM's XMSS theorem "proves" a return to any 64-bit address `retAddr`, even
though hardware faults for non-canonical ones. The fix is a user decision (§8, D-A). Until
then the theorem carries an explicit "successor addresses are canonical" condition (§2.2).

**Evidence so far (tests, not proofs).** R is satisfiable for real code. 22 programs ran in both
models in lockstep, including leanVM's `keccak_f` (6,004 steps), with R holding at every step
and no mismatch (§5.5). Every instruction in the leanXMSS, leanSPHINCS and DA verifiers is in
the shared slice at mnemonic level (§5.4). These runs did not try a non-canonical return, so
they neither confirm nor contradict the canonicity disagreement.

**What it does not cover.**
- **Bugs that Kraken and x86isa share.** Only hardware testing can catch these.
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

Line numbers below are for upstream `566929d1` unless they cite a `<run>/fork/` file. The two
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

**Fork differences** (`<run>/fork/`, fetched with `gh api … ?ref=6930e39c`):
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
- `readByte` on a missing key, with `OutOfMemoryRange` (`ConcurrencyInterfaceV1.lean:218-222`);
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
  go through it.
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

### 2.1 Vocabulary (sketch, not compiled)

```lean
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

variable [SailChoice]          -- ∀ choice sources: every resolution of every undefined value

abbrev XState := SequentialState RegisterType SailChoice.src

/-- One successful x86isa step. It calls `x86_fetch_decode_execute` directly, never
`x86_run_halt`, because only the latter catches exceptions (`Out/Main.lean:106`). -/
def xstep (σ : XState) : Option XState :=
  match (x86_fetch_decode_execute ()).run σ with
  | .ok () σ' => some σ'
  | .error _ _ => none

def runN : Nat → XState → Option XState
  | 0,     σ => some σ
  | n + 1, σ => (xstep σ).bind (runN n)

def memKey (a : BitVec 64) : Nat := a.toNat % 2 ^ 48
def Canonical (a : BitVec 64) : Prop := (a.setWidth 48).signExtend 64 = a
def rspOf (d : MachineData) : BitVec 64 := d.regs.get64 .rsp

/-- Provisional (DECISION D-A): the Kraken successor must have a canonical pc and rsp. -/
def CanonSucc (s' : MachineState) : Prop :=
  Canonical s'.pc.toBitVec ∧ Canonical (rspOf s'.data)

variable [Host]

/-- Kraken's step under `Host`, strengthened by `CanonSucc` (provisional, D-A). -/
def step1C (s : MachineState) (Q : MachineState → Prop) : Prop :=
  step1 Host.exe s (fun s' => Q s' ∧ CanonSucc s')

def SameDom (s s' : MachineState) : Prop := ∀ a, a ∈ s'.data.dmem ↔ a ∈ s.data.dmem

/-- Every instruction of the program is in the instruction set `S`. -/
def ProgIn (S : Instr → Prop) (p : Program) : Prop :=
  ∀ k i, p[k]? = some (.instr i) → S i
```

### 2.2 Main statements, parametric in the instruction set (sketch, not compiled)

```lean
/-- Frozen after the pilot (D-D). -/
def StepSimFor (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → Hint) (s : MachineState) (σ : XState)
    (Q : MachineState → Prop),
    ProgIn S Host.prog → Encodable hints → R hints s σ → step1C s Q →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

def RefinementFor (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable hints → R hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem refinement_of_stepSim (S) : StepSimFor S → RefinementFor S   -- M4, generic

/-- R pins the Kraken state, given the data-memory domain. -/
theorem R_determines (h₁ : R hints s₁ σ) (h₂ : R hints s₂ σ) (hd : SameDom s₁ s₂) : s₁ = s₂

/-- Non-vacuity of R: every reasonable Kraken state has an x86isa partner. -/
theorem R_total (he : Encodable hints) (s : MachineState)
    (hcan : ∀ a ∈ s.data.dmem, Canonical a) (hpc : Canonical s.pc.toBitVec)
    (hdisj : CodeDisjoint hints s.data.dmem) : ∃ σ, R hints s σ
```

The final target is `StepSimFor SupportedTarget`. `SupportedTarget` is a decidable
enumeration of encoding forms in a reviewed file (§3.8), and it is frozen with the statement.
Program-level results can use any `S` already proved (D-D).

**Why `SameDom` is in the conclusion** (fixes review A-2). Without it, `refinement` does not
follow from `step_sim`: composing `Frame` across two steps needs `dom s₁ = dom s`. It also
makes the uniqueness of `s'` a corollary of `R_determines` rather than prose. It is cheap,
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
| `ProgIn S Host.prog` | Restricts to the instructions proved. Exclusions are hypotheses, never `sorry`. | PSHUFB: Kraken defines it, and x86isa model-errors (REGEN item 18). |
| `Encodable hints` | Every instruction encodes to exactly `instrSize k` bytes at its address, and every address from the first byte to one past the last is canonical (`CodeFits`, §3.4). | R's code clause would have no bytes to name. Code ending at `0x7FFF_FFFF_FFFF` fails in `add_to_iptr`. |
| `R hints s σ` | The relation (§3). | — |
| `step1C s Q`, `Eventually step1C post s` | What Kraken proved, plus `CanonSucc` (provisional D-A). | Without `CanonSucc` the statement is **false**: see §2.5. |

### 2.4 Why `∃ n`; why refinement and not bisimulation

There are three cases for `n`:
- `n = 0` for Kraken no-op steps.
- `n = c + 1` for `rep` with count `c` (§1.2).
- `n = number of NOP instructions` for `.nopalign` padding.

`R_determines` together with `SameDom` makes `s'` unique, so the existential cannot pick a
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
| (a) Side condition `CanonSucc` | Theorem over `step1C` (§2.1). | leanVM must prove `Eventually step1C …`: a canonical stack region, a canonical `retAddr`, and code in canonical space. That means re-running its proofs with the extra conjunct, which its symbolic executor discharges from hypotheses. | Sound and honest. The obligation is visible. It does not fix Kraken. |
| (b) Weaker conclusion | Disjunction: "R-related good state, or x86isa raised a canonicity fault at a transfer or stack update". | None for leanVM. | Weak. It lets every leanVM result say "or it faulted". **Not recommended.** |
| (c) Fix Kraken | Report to Kraken (fork and upstream): non-canonical targets and rsp go to `False`/`unimplemented`. State the theorem against the fixed revision with plain `step1`. | Kraken PR, a fork bump, and leanVM proof updates (same discharge as (a)). | The principled fix. Kraken becomes sound here. Timing depends on others. |

**Recommendation:** (c) as the end state, with (a) as the interim statement, which the rest of
this document assumes. A simpler `CanonSucc` (canonical pc and rsp in *every* successor) is
stronger than strictly needed: `mov rsp, X` with a non-canonical X does not fault on x86. It
costs nothing for real programs, though, and it is easy to discharge. The precise variant
(rsp only after push, pop, call and ret) is the alternative if leanVM objects.

### 2.6 What it catches and misses

| Kraken defect | Example | Caught? |
|---|---|---|
| Wrong result value | `shr` CF from the wrong bit | **Yes** (R fails) |
| Kraken succeeds where x86isa faults | `div` by zero returns a value | **Yes** (`runN = none`), except canonicity, which D-A turns into a hypothesis plus issue I-1 |
| Kraken fixes a value x86isa leaves undefined | AF after `and` | **Yes** (`∀ [SailChoice]`) |
| Missing side-effect write | x86 writes 8 bytes, Kraken writes 4 | **Yes**, through `Frame` |
| Kraken too cautious | `unimplemented` on a legal case | No (progress/precision) |
| Shared bug with x86isa or the translator | both misread the SDM | No (hardware testing, T2) |
| Kraken parser/printer maps text to the wrong AST | AT&T operand order in `sub`/`cmp`/`shld`; `imul` destination | **Never by step_sim**: the AST semantics and the encoder agree. Caught only by the per-binary byte check (Claim E) and the encoder differential test (§4.3, gate G-enc) |
| Out-of-slice instruction | PSHUFB | No (excluded by `ProgIn S`) |
| Errors in R, `UserMode64`, the loader model | — | No (TCB, §4) |

### 2.7 Future work: progress and precision

Sketches only:
- **Progress:** `R s σ → xstep σ = some σ' → ¬ step1 Host.exe s (fun _ => False)`.
- **Precision:** for each Kraken `undefined`, x86isa also consults the choice source.

Not attempted before `refinement` exists.

---

## 3. The relation R, clause by clause

### 3.1 Definitions (sketch, not compiled)

```lean
def gpr : Reg64 → Register            -- .rax ↦ .rax, …, .r15 ↦ .r15
def zmmVec (z : RegZmms) : Vector (BitVec 512) 32 := Vector.ofFn fun i => z.get512 (RegMm.ofFin i)

def FlagsAgree (d : MachineData) (σ : XState) : Prop :=
  ∃ f, σ.regs.get? .rflags = some f ∧
    f[0] = d.status.cf ∧ f[2] = d.status.pf ∧ f[4] = d.status.af ∧
    f[6] = d.status.zf ∧ f[7] = d.status.sf ∧ f[11] = d.status.of ∧ f[10] = d.df

structure EncCtx where
  addr : Int64      -- Host.addrOf k
  size : Nat        -- Host.layout.instrSize k; checked, never used to choose a form
  hint : Hint
-- labels and GOT slots come from the instance `[Labels]` that `Host` fixes

def ctxAt (hints : Nat → Hint) (k : Nat) : EncCtx :=
  ⟨Host.addrOf k, Host.layout.instrSize k, hints k⟩

def codeBytes (hints) (k : Nat) : List UInt8 :=
  match Host.prog[k]? with
  | some (.instr i) => (encode (ctxAt hints k) i).getD []
  | _ => []

def byteAddr (k j : Nat) : BitVec 64 := (Host.addrOf k + .ofNat j).toBitVec

/-- Every address from the first byte to one past the last byte is canonical. -/
def CodeFits : Prop :=
  ∀ k i, Host.prog[k]? = some (.instr i) → ∀ j ≤ Host.layout.instrSize k, Canonical (byteAddr k j)

def Encodable (hints) : Prop :=
  (∀ k i, Host.prog[k]? = some (.instr i) → (encode (ctxAt hints k) i).isSome) ∧ CodeFits

def CodeAt (hints) (σ : XState) : Prop :=
  ∀ k, ∀ j (h : j < (codeBytes hints k).length),
    σ.mem[memKey (byteAddr k j)]? = some (codeBytes hints k)[j]

def CodeDisjoint (hints) (m : DataMem) : Prop :=
  ∀ k j, j < (codeBytes hints k).length → byteAddr k j ∉ m

structure R (hints : Nat → Hint) (s : MachineState) (σ : XState) : Prop where
  regs  : ∀ r : Reg64, σ.regs.get? (gpr r) = some (s.data.regs.get64 r)
  zmms  : σ.regs.get? .zmms = some (zmmVec s.data.zmms)
  flags : FlagsAgree s.data σ
  pc    : σ.regs.get? .rip = some s.pc.toBitVec ∧ Canonical s.pc.toBitVec
  dmem  : ∀ a v, s.data.dmem[a]? = some v → Canonical a ∧ σ.mem[memKey a]? = some v.toBitVec
  code  : CodeAt hints σ
  disj  : CodeDisjoint hints s.data.dmem
  mode  : UserMode64 σ

/-- Registers R tracks. Everything else is pinned by `UserMode64` or kept by `Frame`. -/
def Tracked : Register → Prop
  | .rax | .rbx | .rcx | .rdx | .rsi | .rdi | .rsp | .rbp | .r8 | .r9 | .r10 | .r11
  | .r12 | .r13 | .r14 | .r15 | .rip | .rflags | .zmms => True
  | _ => False

def flagMask : BitVec 32 := 0x0000_0CD5   -- bits 0,2,4,6,7,10,11 (the bits R tracks)

def Frame (s : MachineState) (σ σ' : XState) : Prop :=
  (∀ k, (∀ a ∈ s.data.dmem, k ≠ memKey a) → σ'.mem[k]? = σ.mem[k]?) ∧   -- incl. absence
  (∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) ∧
  (∃ f f', σ.regs.get? .rflags = some f ∧ σ'.regs.get? .rflags = some f' ∧
     f &&& ~~~flagMask = f' &&& ~~~flagMask)
```

`Frame` leaves `choiceState`, `cycleCount` and `sailOutput` free. It also leaves out msrs
other than EFER (`msrs` is one register, so it is kept whole; if an instruction ever writes
an MSR, `Frame` fails, which is intended). Round 0 described `Frame` two different ways; this
single definition replaces both (A-5).

### 3.2 Clauses: justification, and what fails if a clause is dropped

- **regs, zmms.** Kraken observes these. If the clause is dropped, a wrong `add` result goes
  unnoticed and `R_determines` fails. `get? = some` also asserts that the register is present.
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
- **Alignment.** Kraken's `checkAlign` raises `gp_unaligned`. I *infer*, without having checked
  each instruction, that the model's alignment checks (`check_alignment?` callers,
  `TopLevelMemory.lean:278`) fire at the same legacy SSE sites. The lockstep tests (§5) check
  this per family. AC is pinned to 0, so #AC never fires: it needs AM, AC and CPL 3
  (`DecodingAndSpecUtils.lean:512-517`).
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
and that every form in `S` runs:

| Register | Value | Reason |
|---|---|---|
| `app_view` | `true` | app-view, no paging |
| `ms_reg`, `fault_reg`, `handle_exceptions`, `enable_peripherals`, `inhibit_interrupts_one_instruction`, `implicit_supervisor_access`, `marking_view`, `log_register_writes` | `false` | all Booleans pinned |
| `ctrs[0]` (CR0) | `0x8005_0033` (PE MP ET NE WP AM PG) | what a Linux process runs under |
| `ctrs[4]` (CR4) | `0x0000_0620` (PAE, OSFXSR, OSXMMEXCPT) | SSE enabled; no OSXSAVE, because the corpus has no AVX |
| other `ctrs` | `0` | |
| `msrs[0]` (EFER) | `0xD01` (SCE, LME, LMA, NXE) | 64-bit mode |
| `seg_visibles` (ES CS SS DS FS GS) | `0, 0x33, 0x2B, 0, 0, 0` | CS RPL = 3, so **CPL 3** |
| `seg_hidden_attrs[1]` (CS) | `L=1, D=0, P=1, DPL=3, code/read` (built with the generated `_update_code_segment_descriptor_attributesbits_*`) | 64-bit code segment |
| other segment vectors, `strs`, `ssr_*` | `0` (FS/GS bases free, see below) | ignored in 64-bit mode (inferred) |
| `rflags` | `0x202` | bit 1, IF |

```lean
def Pinned : Register → Prop := fun r => ¬ Tracked r ∧ r ≠ .msrs ∧ r ≠ .seg_hidden_bases
def UserMode64 (σ : XState) : Prop :=
  (∀ r, r ∈ σ.regs) ∧
  (∀ r, Pinned r → σ.regs.get? r = userInit.regs.get? r) ∧
  (∃ m, σ.regs.get? .msrs = some m ∧ m[0] = 0xD01) ∧
  (∃ b, σ.regs.get? .seg_hidden_bases = some b ∧ ∀ i < 4, b[i]! = 0) ∧
  (∃ f, σ.regs.get? .rflags = some f ∧ f[1] = true ∧ f[8] = false ∧ f[18] = false)
```

- **Why pin control state exactly.** Pinning bit by bit risks missing a dependency (CR0.EM,
  CR0.TS, CR4.OSXSAVE, CS.D/L). An exact pin is one constant, and it is satisfiable by
  construction. Round 0 said "built as in `Smoke.lean`". That was ill-defined under a generic
  choice source, because `sail_model_init` draws from it, and it ran at CPL 0. Both problems
  are fixed here.
- **Risk.** CPL 3 might enable checks that CPL 0 skipped. The lockstep test covers this.
  `UserMode64` is still not the state of a real Linux process, whose CR4 has more bits; see
  Claim E's TCB (§4.2).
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

  Guard G2 (§5) gives each of these a witness on the KAT state.

### 3.7 `R_total` and the projection lemma

- `R_total` builds σ from `userInit` plus the R-named values.
- For Claim E the direction is reversed: from a loaded image σ₀ and leanVM's precondition
  domain, project to `s`. This is lemma `R_of_project` (guard G3, §5).

### 3.8 `SupportedTarget`

```lean
/-- One constructor per (operation, operand shape, width) encoding form. Decidable. -/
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
| ACL2 x86isa `78cd95e` | It is the reference | FA if Kraken shares the mistake | T2 hardware/SDE tests (§4.4) |
| Translator (Python, ≈10k lines) **including what it sends to ACL2** for macro expansion | Mistranslation | FA if it coincides with a Kraken bug, else FN. In 2026 a lexer bug silently dropped code before ACL2 saw it (REGEN "Mechanical ports", Lexer row), so this row is translator risk, not ACL2 risk. | T1 (§4.4) |
| x86isa guards at `78cd95e` | The translation relies on "unreachable under the guard" (REGEN items 14, 16, memory primitives) and on `mbt p := true` | FA if a guard is not actually established | T1 |
| Hand-written Sail layer (§4.3 inventory) | Hand code | FA | Inventory table; re-check entry condition per family |
| Sail 0.20.3 type-check and Lean backend | Code generation | FA in principle | T1 |
| lean-sail v6 `c816ea7a` + `vendor/lean-sail-v4.36.patch` | Library semantics: `readBytes` order, `IntRange` bounds, `choose` | FA | Read (§1.2), pinned |
| Post-processing T1–T4 (`scripts/postprocess_model.py`; diff `<run>/model-postprocess.diff`) | Model edits. **T1** wraps 50 `assert` do-elements in parentheses (a v4.36 parse change). **T2** makes the model generic over `SailChoice` (`@[nospecialize]`, codegen only). **T3** retypes the unused `unwrapValue`. **T4** applies `backward.do.legacy` to `Out.Logging` only (print helpers; its terms come from the legacy elaborator). | FA if an edit changes meaning. The script asserts how many times each edit fires. `test/ModelSmoke.lean` reproduces the v4.29 outputs verbatim at `⟨trivialChoiceSource⟩`, and that instance recovers the original `SailM` by `rfl`. | Logged, idempotent, counted, regression-tested |
| lean-sail v4.36 patch | One explicit `Nat.decLt` instance in `ArchSemSequential.interpretSailEffects`, an interpreter the model does not use (TOOLCHAIN.md §2) | none expected | patch file |
| Statement definitions: `xstep`, `runN`, `memKey`, `Canonical`, `CanonSucc`/`step1C`, `SameDom`, `ProgIn`, `R` and its parts, `Frame`, `UserMode64`, `userInit`, `SupportedTarget` | They define what is claimed | A too-weak R gives a weak theorem | Review, frozen, guard theorems |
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
| Process-environment idealisation | The real process is treated as an app-view x86isa run: no interrupts or signals between instructions, no page faults, W^X/RELRO keeping text, rodata and GOT constant (the model cannot express permissions), and control state = `userInit`, which differs from Linux's real CR4. |
| Data check definitions | ELF rodata and GOT contents equal the bytes leanVM's precondition puts in `dmem`. Trap directives excluded. |
| Composition glue | The same `Host` instance (prog, layout, gotSlot) as leanVM's `verify_correct` instance. |
| leanVM's statement | `verify_correct`'s own specification definitions. |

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
text Kraken's printer emits, and LLVM MC's bytes when clang is available (it is not
installed here). The round trip `parse (print i) = i` must also hold. Coverage is recorded
next to each family theorem. Any encoder change after a family's proof has started is logged
together with the assembler evidence. This closes the incentive problem: "fix the encoder to
make the proof go through" now needs the assembler to agree.

**Options compared.** Round 0 analysed these; reviewers A and B upheld the analysis:
- (A) encoder plus byte equality: **chosen**, with hints;
- (B) a decoder relation: every admitted byte pattern must be proved;
- (C) trust the assembler: no general theorem.

**Interface.**

```lean
structure Hint where form : Nat          -- 0 = LLVM MC's choice (checked by G-enc, not assumed)
def encode (ctx : EncCtx) (i : Instr) : Option (List UInt8)   -- under [Labels]
theorem encode_length : encode ctx i = some bs → bs.length = ctx.size
```

- `ctx.size` is *checked*, never used to choose a form, so layout cannot select an encoding
  (review B-7).
- A hint selects among equivalent forms: `01 /r` vs `03 /r`, imm8 vs imm32, rel8 vs rel32, and
  NOP patterns. The theorem holds for all hints.
- The layout is a given (`Host`). Branch relaxation is not solved inside the theorem.
- `.nopalign a` occupies `(-addr) mod a` bytes. When that is 0, `Encodable` fails: see D-B.

### 4.4 The hand-written Sail layer, versioning, and the model test gates

**Inventory** (from `grep -oE '^(function|val) +\w+' translator/handwrittenSupport/*.sail`).
"Re-checked" means re-checked against ACL2 in 2026, per the REGEN notes.

| File | Hand-written functions | Re-checked |
|---|---|---|
| `prelude.sail` (759 lines) | loghead/logtail/logbitp/logbit (int and bits), logapp, binary_logapp, logcons, lognot_int, logand_int, logior_int, logxor, logcount, binary_logext, ash_int, ash_left_int, abs, floor2, mod, trunc, trunc_signed, bitslice, signed_bitslice, bits_of_int, check_range, nat_of_int, nfix, pos_fix, pow2, changeSlice_int/bits (= part-install), genericBitstructAccessor/Updater (every bitfield: rflags, prefixes, modr/m, sib), rotate_*, merge_*, fits_in_*, signed/unsigned_byte_p, canonical_address_p, sail_mask_signed, eq_bits_nat, memi, bang_memi, rb, wb, x86_read_ram/x86_write_ram, ia32e_la_to_pa, ms, fault, x86_model_error, x86_fault, undef_read_logic, n64_bit_modep, **feature_flag_fn = 1** | rb, wb, memi (vs `rb-1`/`wb-1`); logcount and logand (200k random values vs Python). **All others: no.** |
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

**Entry condition for every family (M5/M6):** each hand-written piece under the family is either
re-checked against ACL2 or covered by T1 for that family's instructions.

**Where the model is stronger than hardware.** These are FA sources for an arbitrary `p`:
- the feature flags (no #UD for a missing feature; harmless for `-C target-cpu=x86-64`);
- app-view (no page faults);
- no interrupts;
- the always-miss TLB (allowed by the ISA).

**Where it is weaker:** REGEN items 3–5 and 18–19, and recursion fuel 1024. These cause FN only.

**Versioning (review B-3; settled decision 9 is not met yet):**
- **Done** (TOOLCHAIN agent, verified):
  - `vendor/x86isa/PROVENANCE` records the sha256 of the generated Lean input, the
    post-processing steps, and the import time.
  - The vendored, post-processed model is **committed** (`git ls-files vendor/x86isa` lists
    `Out/*.lean`; commit `fc9cfe4`).
  - A fresh import, post-processed, is byte-identical to the vendored copy (TOOLCHAIN.md §2).
  - The diffs are in `<run>/model-postprocess.diff` (189 lines) and `<run>/lean-sail-v4.36.diff`.
- **Missing, and required before the freeze:**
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

**Test gates for the model chain:**
- **T1 (M3):** a differential test of the Lean model against ACL2 x86isa execution, on random
  instruction streams covering every form in `S` × operand classes. Pass criterion: no mismatch
  in registers, flags, memory or fault kind over ≥ 10,000 cases per form.
- **T2 (M6):** the Lean model against hardware (native execution) on the same forms. Pass
  criterion: no mismatch except values that x86isa leaves undefined.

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
| G1 | `ProgIn S Host.prog ∧ Encodable hints` for each corpus program, at the **real ELF layout** | M2 |
| G2 | `∃ s σ, XmssPre s ∧ R hints s σ ∧ extra hypotheses of §3.6`, using leanVM's own precondition, `Host` instance and KAT state | M2/M3 |
| G3 | `R hints (project σ₀) σ₀` for the loaded ELF image σ₀ | M7; prototyped on a Kraken example in M2 |
| G4 | `Eventually step1C post s` for the leanVM entry (the D-A obligation), or its replacement under D-A option (c) | M7 |

`R_total` is the general lemma. Checking R at the single point `toX s` would only repeat it at
one point, so it is not a vacuity check on its own (review D-7). **§5 is the gate for freezing
the statements.**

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
- Timing budget: the guard modules for the XMSS program are measured in M2, not M7.

### 5.3 Lockstep testing of `step_sim` (review D-5)

- **Compiled**: `#eval` or an executable, never the kernel.
- **Undefined values are resolved by search.** A walker over Kraken's `Effects` tree resolves
  `undefined k` as follows: Bool by enumeration; a word by the value the model produced at the
  corresponding location. If no value works, that is reported as a soundness bug. Comparing
  with Kraken's hash-chosen values would raise false alarms.
- **Several choice sources**: trivial, all-ones, and random oracles.
- **Coverage**: for each (form × operand size × flag-relevant input class), a minimum count.
  Plus the full XMSS KAT run, or a bounded prefix of stated length.
- **Mutation self-test**: flip one Kraken flag rule in a copy, and check that lockstep catches it.
- **σ loads only the bytes R names**, so decoder look-ahead shows up.

### 5.4 Programs

Source: `<run>/CORPUS.md`, `corpus/analysis/results/SUMMARY.md`. "Supported" there means the fork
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
| Kraken asm tests (67 files) | 1081/1167 (92.6%) | — | misses are exactly the out-of-slice features (PSHUFB, PALIGNR, PBLENDW, SHA, AVX-512, SSE FP, VEX movd/q, ADCX/ADOX via the 0F 38 stub) |
| Prover | — | — | excluded |

No program needs FS/GS, syscalls, external calls, SSE, or self-modifying code (CORPUS §3.4).
**The flags are load-bearing.** With SSE on, Supported drops to 85.0%; with `x86-64-v3`, 75.7%;
with `v4`, 57.9%.

**What the witnesses (G2/G3) must put into `dmem`** (CORPUS §3.4, §4):
- rodata (as well as keeping its directives);
- GOT slots holding the callee addresses;
- `.bss` (the verifier's 64 MiB arena);
- jump-table and vtable words, whose values depend on the layout;
- the whole stack, **including the red zone**: `keccak_f` writes 115 times below rsp, and
  SPHINCS needs a 21,632 B frame.

All of these are conditions on the initial state, not impossibilities. The 64 MiB `.bss` means
the verifier's G2 needs a region-based `dmem` representation in the kernel (§5.2). Its concrete
`ExtHashMap` would be too large.

**`.nopalign` counts:** 32 in the signatures, about 1,058 in the verifier. This is relevant to
I-2/D-B: every empty one blocks `Encodable`.

### 5.5 SATISFIABILITY results (concrete lockstep runs)

Source: `<run>/SATISFIABILITY.md`; `kraken-refinement/satisfiability/` (commit `e231762`),
`results/summary.json`, `results/postcheck.json`.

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
- 6,473 Kraken steps against 6,478 x86isa steps, with 0 mismatches, 0 x86isa errors, and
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
6. **No non-canonical return target was exercised**, so the runs say nothing against I-1
   (A-1/C-1).
7. Neither shared Kraken/x86isa bugs nor the larger leanVM functions (`xmss_verify`,
   `sphincs_verify`) were covered.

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

**Next steps (recommended; M3):**
1. Port the harness to the fork and the v4.36 package (the `Labels`, `Host` and `step1` shapes).
2. Add randomized start states under the §5.3 rules (searched `undefined`, several choice
   sources, coverage counts, mutation self-test). That would have caught the `xor`→`add` patch.
3. Add a non-canonical-return test: a `ret` to `0x0000_8000_0000_0000`. This should show I-1
   concretely: Kraken steps, and x86isa throws #GP.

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
    Statement/           draft Prop definitions; frozen after the pilot (D-D)
    Model.lean           XState, xstep, runN, memKey, Canonical, userInit, UserMode64
    Encode/              Hint, EncCtx, encode per form, encode_length, Bool checkers
    Relation.lean        R, FlagsAgree, CodeAt, CodeFits, CodeDisjoint, Frame, SameDom
    Supported.lean       Form, formOf, targetForms
    Bridge/Model/        layer (a): model step = clean function, per form (generated dispatch modules)
    Bridge/Kraken/       layer (b): Kraken step = clean function through R (BitVec)
    BitVecLib/           parity8, AF, OF add/sub, LE bytes-to-word (generic in width)
    Proof/               refinement_of_stepSim, per-family step_sim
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
  **2.40 GB** peak RSS. The model accounts for 141 s of that. Warm, after editing a leaf, the
  rebuild takes 0.95 s. Biggest modules: `Out.EvexOpcodesDispatch` 19–72 s (load-dependent),
  Vex 12 s, Step 9 s.
- Kraken has no Mathlib dependency.
- Residual risk: fork drift (personal repository, leanVM may bump it).

### 6.3 Proof strategy and cost model (reviews D-1, D-2, D-3, D-12)

**Measured so far** (reviewer D, v4.29 model, `<run>/probe-D/`):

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
   (`<run>/fix-r1/bv2.lean`). A goal closed by preprocessing alone added no axiom
   (`bv.lean`), but that cannot be relied on. `decide` over 256 cases (BitVec 8) is allowed;
   its kernel cost is measured in M5.
7. **Imports.** Family modules import only their model module plus `Prelude` where possible. The
   model's cold build is cheap (§6.2: 190 CPU-s, 2.4 GB), so model churn costs proof
   re-checking, not build time. Add a CI cache keyed on `PROVENANCE` and the patch hash.

**Pilot and go/no-go (M5): DECISION NEEDED (user), D-G.**
- Forms: `add r64,r64`, `mov r64,[base+disp]`, `mov [base+disp],r64`, `jcc rel32`, `call rel32`
  and `ret`.
- Record per lemma layer: CPU-s, peak RSS, and hand-written lines.
- Proposed thresholds: ≤ 2 CPU-min and ≤ 8 GB per form, and ≤ 300 hand-written lines per new
  form after the pilot.
- If the thresholds are missed, stop and re-plan (cheaper dispatch, a narrower `S`) before M6.

### 6.4 Milestones

| | Milestone | Exit criterion |
|---|---|---|
| M0 | This design; `Statement/` as **draft** | review clean |
| M1 | Toolchain port (**done**, `fc9cfe4`), remaining model versioning (§4.4) | build green (done); translator committed |
| M2 | R, `userInit`, `Frame`, encoder for the corpus forms, Bool checkers, gate G-enc, guards G1/G2, `R_total`, `R_determines` | G1/G2 build within budget |
| M3 | Lockstep (§5.3) and T1 | pass criteria of §4.4 / §5.3 |
| M4 | `refinement_of_stepSim` | proved |
| M5 | Pilot (§6.3) | go/no-go decision |
| — | **Freeze** `Statement/` and `SupportedTarget` (D-D) | user sign-off |
| M6 | Families covering leanXMSS; T2 | `StepSimFor S` with S ⊇ XMSS forms |
| M7 | Image loader and checks (G3), D-A obligation (G4), composition with `verify_correct` | end-to-end Claim E theorem |

### 6.5 Review discipline

- Once frozen, `Statement/` and `Supported.lean` changes fail CI without a recorded review.
- `#print axioms` gives the standard three only. Lexical ban on `sorry`, `admit`, `axiom`,
  `native_decide`, `bv_decide`, `implemented_by` and `extern`.
- A build check that no module in the cone of `x86_fetch_decode_execute` mentions `sailTryCatch`.
- Every hypothesis has a guard (§5.1). Model edits only through `postprocess_model.py`.

---

## 7. Issues found so far

**I-1. Kraken: control transfers and stack updates are not checked for canonicity.**
**Candidate Kraken soundness issue.**
- *Status:* found by reading code. It has not been exhibited by execution. SATISFIABILITY
  exercised no non-canonical target (§5.5). The proposed test, a `ret` to
  `0x0000_8000_0000_0000` in the ported harness, should show it concretely.
- *Kraken side, confirmed by reading (both revisions):*
  - `ret` loads `ra` and does `jmp (.ofBitVec ra)`; `call`/`jmp` jump to any value. Upstream
    `Kraken/X64/Semantics.lean:934-944`, fork `Semantics-fork.lean:931-941`.
  - `push`/`pop` move rsp without a check: fork `:636-644`.
- *x86isa side, confirmed by reading:*
  - RET #GP `:BAD-RETURN-ADDRESS` (`Out/Subroutine.lean:196-206`); indirect CALL (`:113-123`);
    jump targets (`Out/JumpAndLoop.lean:102, 231, 374`);
  - `add_to_sptr` raises `:NON-CANONICAL-STACK-ADDRESS` (`Out/DecodingAndSpecUtils.lean:149-157`).
  - The SDM agrees: a non-canonical RIP or stack reference raises #GP/#SS. This is my
    knowledge, not checked in this session.
- *leanVM theorem touched:* `NativeRustcX64.XmssVerifier.verify_correct`
  (`formal/lean_sig_asm/NativeRustcX64/Xmss.lean:136-177`).
  - It takes `retAddr : Int64` with no canonicity hypothesis and proves `finalState.pc = retAddr`.
  - `StackOk` (`Elf/X64/Basic.lean:73-75`) allows rsp up to `2^64 − 8`, which includes
    non-canonical stacks.
  - For a non-canonical `retAddr` or stack, the theorem asserts behaviour that hardware does not
    have. Real callers always use canonical values, so the practical impact is nil, but the
    statement is formally about a machine that does not exist.
  - The sibling theorems (`verify_confined`, SPHINCS) are inferred to be affected in the same
    way; not checked.
- *Not done:* no execution on hardware or on the model; this is code reading only.
- *Resolution:* decision D-A.

**I-2. leanVM ELF witness: instruction sizes shift after a zero-byte `.p2align`.**
**Candidate leanVM tooling issue** (found by reviewer B, re-checked by me).
- *Confirmed:*
  - The GNU `as` listing of the committed `rustc/asm/signatures-x86_64.s`
    (`<run>/revB-work/x.lst`) shows **no bytes** for the in-body `.p2align 4` at line 2482
    (`xmss_verify`, before `.LBB4_2`) and line 4328 (`wots_leaf`, before `.LBB13_21`). I re-ran
    `sed -n '/^ *2482 /p;/^ *4328 /p'` on the listing.
  - Ingest keeps every in-body `.p2align` as a `.nopalign` instruction (`RustcIngest/X64.lean:28-29`),
    and the fork forces `instrSize ≥ 1`.
  - `elf_witness.py` takes sizes only from disassembly lines (`:42-70`), so a zero-byte align has
    no entry. They are zipped by position with the `.instr` directives, without a count check, and
    `max 1` is used as the fallback (`ElfWitness.lean` `instrSizeList`; `elf_witness.py:1089-1095`).
    `byteLen` comes from the same list, so `flatSecsOk` compares the layout with itself.
  - PR #992's body names these two functions.
- *Consequence, inferred from the code and not executed:* after each empty align, every
  instruction in the function takes its successor's size, the last one gets 1, and the function
  is one byte longer than in the ELF. So the `Host` that instantiates `verify_correct` "on the
  real linked ELF" does not have the ELF's addresses after those points.
- *Not confirmed:*
  - whether LLVM MC (which leanVM links with) pads the same aligns with zero bytes: clang and
    llvm-objdump are not installed here;
  - an actual run of `elf_witness.py`.
- *Consequence for this project:* `Encodable` is unsatisfiable at the true layout for these
  functions under `instrSize_pos`. Decision D-B.

**I-3. Reproducibility.** The translator and generated Sail are not under version control (§4.4).

---

## 8. Decisions (one table; replaces round 0's Q1–Q4)

| ID | Question | Options (cost) | Recommendation | Default if no answer |
|---|---|---|---|---|
| **D-A** | Canonical-successor gap (I-1) — **DECISION NEEDED (user)** | (a) `step1C` side condition: leanVM proves `Eventually step1C` (re-run proofs with an extra conjunct). (b) Weaker disjunctive conclusion (no leanVM cost; weak result). (c) Fix Kraken and target the fixed fork (Kraken PR plus leanVM updates). | (c) as the end state; (a) as the interim statement | (a) |
| **D-B** | Zero-byte alignment vs `instrSize_pos` (I-2) — **DECISION NEEDED (user)** | (i) leanVM re-ingests without empty aligns, plus a count check in the witness (leanVM tooling change; proofs re-run, generated). (ii) The fork allows size-0 `.nopalign`, or makes alignment a directive (Kraken change; leanVM rebuild; `inert_of_size_zero`-style lemmas need revisiting). (iii) Erase empty aligns in our theorem plus a transfer lemma: **not feasible as a pure transfer**, because erasing a size-1 directive shifts every later label address and every pushed return address, so `Eventually` at leanVM's (wrong) layout implies nothing at the ELF layout. | (i), and report I-2 to leanVM | (i) |
| **D-C** | Load bias — **DECISION NEEDED (user)** | (a) ∀ b via `encode_shift` + `PositionIndependent` (one lemma + one check). (b) ET_EXEC / one bias only (no cost; weaker Claim E). | (b) first, then (a) | (b) |
| **D-D** | Freeze timing and the parametric statement — **DECISION NEEDED (user)** | (1) Freeze at M0 with `Supported` = the full target (no program result before M6; a dropped form breaks the frozen file). (2) `StepSimFor S`/`RefinementFor S` parametric; draft at M0, **freeze after M3 + the M5 pilot**; program results allowed for any proved `S`. | (2) | (2) |
| D-E | Adopt `Frame` (former Q1) | Adopt (catches missing writes; needed for confinement) / drop | Adopt | Adopt |
| D-F | Exact literal `userInit` with CPL 3 (former Q4, revised) | Literal pin (§3.3) / per-bit pins | Literal pin | Literal pin |
| D-G | Pilot go/no-go thresholds (§6.3) | as proposed / user's numbers | as proposed | as proposed |

**Dropped:**
- *Q2 (`univChoice`)* is moot: T2 already makes the model generic over `SailChoice`, and the
  theorem is `∀ [SailChoice]`.
- *Q3 (fork vs upstream)* is decided in the repository (the lakefile pins fork `6930e39c` on
  v4.36.0). TOOLCHAIN.md §1 confirms it with evidence (§6.2). It remains subject to the user's
confirmation.

### Risks, re-ranked (each with trigger → milestone → mitigation)

1. **Proof cost through the generated decoder.** Trigger: pilot over threshold → M5 → §6.3 layers;
   narrower S.
2. **Model/toolchain churn invalidating proofs.** Trigger: regeneration or a Lean bump → any →
   two-layer bridge; generated dispatch modules.
3. **D-A unresolved** (the statement needs `step1C`) → before freeze → decision table.
4. **I-2 / D-B blocks G1 on XMSS** → M2 → D-B option (i).
5. **Slice too small for the corpus.** CORPUS shows the signatures fully covered at mnemonic
   level, the verifier at 99.9%. The check is mnemonic-level only, so form gaps may remain →
   M2 → form-level `targetForms`. The verifier needs Kraken additions.
5a. **Lockstep evidence is narrow.** SATISFIABILITY ran upstream Kraken, one start state, the
   trivial source, and lower-half addresses → M3 → port to the fork, randomized states,
   non-canonical-return test (§5.5).
6. **Kernel cost of per-binary checks** → M2 → Bool checkers, prefix sums (§5.2).
7. **Encoder must reproduce LLVM MC's choices** → M2 → hints, G-enc.
8. **Lockstep false alarms** → M3 → the search walker (§5.3).
9. **`ExtDHashMap` dependent `get?` reasoning, `assert`/`Unreachable` residues** → M5 →
   `@[x86_simp]` lemmas.
10. **`Frame` proof cost for `rep` and store footprints** → M5/M6.
11. **Shared bugs, hand-written layer** → M3/M6 → T1, T2, re-check entry condition.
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
- **T1 / T2**: model vs ACL2 / model vs hardware differential tests.
- **UserMode64 / userInit**: the pinned user-mode configuration (§3.3).
