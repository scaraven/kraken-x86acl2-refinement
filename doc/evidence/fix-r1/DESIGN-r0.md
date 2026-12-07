# Kraken ↔ x86isa refinement: design

Status: round 0 draft, for adversarial review. Nothing here is compiled yet. Every Lean
snippet is a **sketch, not compiled**, unless it says otherwise. "Verified" means I read the
cited line. "Inferred" means I reasoned about it but did not check it in code or by running it.
Results that other agents are still producing are marked **PENDING: <agent>**.

Pinned inputs (as of 2026-12-07):

| Artifact | Revision | Path |
|---|---|---|
| Kraken (upstream) | `566929d1`, `leanprover/lean4:nightly-2026-09-21` | `/home/devops/riscv-fuzz/kraken` |
| Kraken (leanVM's fork) | `kevaundray/kraken@6930e39c`, Lean `v4.36.0` | copies in `<run>/fork/*-fork.lean` (fetched with `gh api`) |
| leanVM | branch `feat/xmss-asm-host-migration` = PR #992 on #990 on #989, head `554e31c203` | `/home/devops/leanEthereum/leanVM` |
| x86isa model | ACL2 `78cd95e` → translator (uncommitted working tree, see §4.1) → Sail 0.20.3 → lean-sail v6 (`c816ea7a`) → Lean `v4.29.0` | `/home/devops/riscv-fuzz/sail-x86-from-acl2/lean` |

`<run>` = `/tmp/claude-1001/-home-devops-riscv-fuzz/98e4862d-e7ce-41fb-865c-27d91dea821d/scratchpad/lifecycle-design`.

---

## 0. Overview for human reviewers (no Lean needed)

**What Kraken is.** Kraken is a Lean description of what x86-64 instructions do. leanVM uses it
to prove that the machine code rustc produces for its signature verifiers (XMSS, SPHINCS+) is
correct: "starting from any state that meets the precondition, the code eventually reaches a
state that meets the postcondition". Those proofs are only as good as Kraken's description of
x86. If Kraken says `shr` sets the carry flag one way and the real processor does it the other
way, a leanVM proof may be about a machine that does not exist.

**What we prove.** We prove that Kraken's description is *sound* against a second, independent
description of x86: the x86isa model from ACL2, machine-translated into Lean. In words:

> If Kraken proves that a program reaches a good state, then the x86isa model, running the
> machine code of that program from a matching state, also reaches a matching good state, in
> a finite number of steps and without faulting.

"Matching" is a precisely defined relation **R** between a Kraken state and an x86isa state:
same registers, same flags, same instruction pointer, same bytes in the memory Kraken knows
about, the program's machine code in memory, and the processor in 64-bit user mode.

**Why it matters.** It moves trust from "Kraken's authors read the Intel manual correctly" to
"two independent readings of the manual agree, and a machine checked that they do, instruction
by instruction". Each instruction family we prove is one where a Kraken mistake that would make
a leanVM proof wrong has been ruled out (up to the model's own fidelity).

**What it does not cover.**
- *Bugs shared by Kraken and x86isa.* If both misread the manual the same way, we see agreement.
  Only testing against real hardware catches those.
- *Places where Kraken is too cautious.* If Kraken says "this fails" or "this value is unknown"
  where x86 actually defines it, our theorem has nothing to say. That direction (progress and
  precision) is planned as separate theorems later.
- *Instructions outside the shared slice.* x86isa has no PSHUFB, SHA, AVX-512, and its SSE
  floating point is not translated. Those instructions are excluded by an explicit hypothesis,
  never silently.
- *The setup we must trust.* The definition of R, the definition of "64-bit user mode", the
  ELF loader model, the generated model and the tools that produced it. §4 lists every one.

**The chain of trust in one picture.**

```
            Rust source (signatures.rs, crates/)
                 │ rustc 1.99.1, fixed flags (build.sh)            ── not trusted (*)
                 ▼
            assembly text  (signatures-x86_64.s, SHA256-pinned)
         ┌───────┴────────────────────────────┐
         │ Kraken parser (RustcIngest)        │ clang -c / GNU as + linker   ── not trusted (*)
         ▼                                    ▼
   Kraken Program p ── leanVM proof ──►  linked ELF: bytes B at addresses A
   (+ layout from ELF)   Eventually ...           │
         │                                        │  ELF image loader (Lean)  ── TRUSTED, small
         │ encode p (Lean, ours)                  ▼
         ▼                                    image(A) = B
   bytes encode(p) at layout addresses ══ per-binary check (Lean `decide`) ══╝
         │                                                     (*) because of this check
         │ step_sim / refinement (Lean proof, this project)
         ▼
   x86isa model in Lean (generated) ── TRUSTED: ACL2 x86isa → translator → Sail → Lean
         │
         ▼
   Lean kernel ── TRUSTED
```

The double line is the key design decision (§4.3): the theorem speaks about the bytes
`encode(p)`, and a per-binary check compares them with the bytes in the ELF. Because the
theorem itself checks that x86isa running `encode(p)` behaves like Kraken running `p`, the
encoder cannot make the theorem false. Because the per-binary check compares bytes, neither
rustc, the assembler, the Kraken parser, nor leanVM's Python comparison scripts need to be
trusted for the end-to-end claim about the shipped binary.

---

## 1. The two semantics as they really are

### 1.1 Kraken (upstream `566929d1`)

**State.** `MachineState = {data : MachineData, pc : Int64}` (`Kraken/X64/Semantics.lean:372-374`).
`MachineData` (`:345-351`) has `regs : Reg64s` (16 GPRs as `UInt64`), `zmms : RegZmms`
(32 × 512 bits), `status : StatusFlags` (`cf pf af zf sf of`, `:334-341`), `df : Bool` and
`dmem : DataMem = ExtHashMap (BitVec 64) UInt8` (`:343`, `Kraken/Mem.lean:21`). There is no
rflags word, no segment state, no control registers. **Code is not in memory.**

**Programs and layout.** A `Program` is `List Directive` (`Kraken/X64/Syntax.lean:296-298`);
a directive is `instr`, `label`, `byteArray`, or `word bytes e` (`Kraken/Layout.lean:19-29`).
`class Layout (p : Program)` (`Kraken/Layout.lean:47-50`) supplies `start : Int64` and an
arbitrary `instrSize : Nat → Nat` with `instrSize_pos : ∀ i, 0 < instrSize i`. `Layout.size`
(`:52-58`) gives labels size 0, data their byte length. `WellFormedLayout` (`:67-69`) adds
`no_overflow : p.size < 2^64` and unique labels. `Executable.addrOf n` (`:173-174`) is
`start + Σ sizes before n` in `Int64` (wrapping).

**Fetch.** `Executable.directivesAtAddress a` (`Kraken/Layout.lean:153-155`) returns the first
maximal run of directives whose address equals `a`. `Executable.step` (`Semantics.lean:1096-1097`)
interprets that run with `Directives.interp` (`:1065-1071`), which threads `next` through the
run. Consequences, all verified in code:
- A `pc` that is no directive's address yields `[]`, so `step` returns `done ⟨s, pc⟩`: a
  **no-op step** that succeeds with the state unchanged.
- Labels, empty `byteArray`, and `word 0` are inert (`Directive.interp`, `:1053-1063`).
- Executing a non-empty `byteArray` or a non-zero `word` is `.unimplemented`, hence `False`.
- `instrSize_pos` makes every instruction occupy at least one byte. In particular
  `.nopalign` (alignment padding, `Syntax.lean:246`, semantics `next s` at `Semantics.lean:947`)
  can never have size 0. This matters for real layouts (§4.4, risk R5).

**Effects.** `Effects` (`Semantics.lean:378-391`) is a continuation tree. `Effects.All post`
(`Kraken/X64/OmniSemantics.lean:80-93`) reads it demonically:
`done → post`; `unimplemented`, `gp_unaligned`, `nonmem_load`, `nonmem_store` → `False`;
`resolve_label` → `False` if the label does not resolve; `undefined k → ∀ v, (k v).All post`;
`require_*_access k → (k ()).All post`. `step1 e s post := (e.step s .done).All post`
(`OmniSemantics.lean:139-141`).

**Memory.** `MachineData.load` (`Semantics.lean:423-430`) calls `Mem.loadInt` and falls back to
`nonmem_load` (→ `False`) if any byte is missing. `MachineData.store` (`:451-456`) stores
**only** if `loadInt` at the same address and width succeeds, otherwise `nonmem_store` (→ `False`).
`Mem.loadBytes` (`Mem.lean:23-24`) reads `a + i` in `BitVec 64`, i.e. wraps at `2^64`.
Hence (inferred from these lines, not yet a Lean lemma): **`dom dmem` is invariant** along any
successful Kraken step, and a successful step touches only `dom dmem`.

**Alignment.** `loadAvx`/`storeAvx` with `checkAlign` raise `gp_unaligned` (`:440-466`); plain
loads/stores never check alignment.

**rep.** `repeatString` (`:629-635`) runs all `count` iterations inside **one** `step1`.

**Eventually.** `Eventually trans post` (`Kraken/OmniSemantics.lean:13-21`) is an *inductive*
predicate, so a proof of it is a finite tree: total correctness.

**Not the semantics.** `Executable.eval` (`Semantics.lean:1101-1118`) is a `partial def`
interpreter that resolves `undefined` from a hash of the registers. It is useful for testing only.

**The fork used by leanVM differs** (verified in `<run>/fork/Semantics-fork.lean`,
`Layout-fork.lean`, and the fork's `Kraken/X64/OmniSemantics.lean`):
- `class Layout (Instr Const)` is **not indexed by the program** (`Layout-fork.lean:40-43`), and
  `Layout.apply` takes the program as an argument.
- `class Labels` has total `label : Label → Int64` and `gotSlot : Label → Int64`
  (`Semantics-fork.lean:467-470`); an unresolved label is `-1` (`:1078-1081`). There is no
  `resolve_label` effect, so `Effects.All` has no label case.
- `step1 [Layout] [labels : Labels] e s post` takes the `Labels` instance as a free argument.
- leanVM's `Host` (fork `Kraken/X64/WP/Host.lean`) bundles program, layout, `gotSlot`, and
  `addr_determines_offset`.

leanVM's proofs are stated against the fork. A theorem against upstream does **not** compose
with them. See §6.2 and risk R1.

### 1.2 The generated x86isa model

**Monad and state.** `abbrev SailM := PreSailM RegisterType trivialChoiceSource exception`
(`lean/Out/Defs.lean:351`). `PreSailM … := EStateM (Sail.Error ue) (SequentialState RegisterType c)`
(lean-sail `Sail/ConcurrencyInterfaceV1.lean:109-110`). `SequentialState` (`:101-107`) is
`{regs : ExtDHashMap Register RegisterType, choiceState : c.α, mem : ExtHashMap Nat (BitVec 8),
tags, cycleCount, sailOutput}`.

**Registers.** `inductive Register` (`Defs.lean:262-302`) and `RegisterType` (`:304-345`):
GPRs `rax … r15 : BitVec 64`, `rip : BitVec 64`, `rflags : BitVec 32`,
`zmms : Vector (BitVec 512) 32`, `ctrs : Vector (BitVec 64) 17`, `msrs : Vector (BitVec 64) 7`
(EFER is `msrs[0]`, `Out/Main.lean:41-45`), segment vectors, and the Booleans `fault_reg`,
`ms_reg`, `app_view`, `handle_exceptions`, `enable_peripherals`,
`inhibit_interrupts_one_instruction`, `implicit_supervisor_access`, `marking_view`,
`log_register_writes`. `readReg` throws `Unreachable` if a register is absent from the map
(`ConcurrencyInterfaceV1.lean:173-176`), so a usable state must contain **every** register.

**Errors.** Errors are exceptions, not flags. `x86_model_error` and `x86_fault` both
`sailThrow (Emsg …)` (`Out/Prelude.lean:48-56`). `ms_reg` and `fault_reg` are **never written**
by generated code: `grep -rn "ms_reg\|fault_reg" lean/Out/*.lean | grep -v readReg` lists only
their declarations in `Defs.lean:294-295,338-339`. Missing memory throws
`OutOfMemoryRange` (`readByte`, `ConcurrencyInterfaceV1.lean:218-222`), and SYSCALL throws
`Syscall` (`Out/OpcodeExt.lean:208`). So **"the step returned `.ok`"** already implies:
no fault, no model error, no out-of-slice stub, and every byte read was loaded.

**The step.** `x86_fetch_decode_execute` (`Out/Step.lean:12551-12657`) returns `pure ()`
without doing anything if `ms` or `fault` is set (`:12552-12553`). Otherwise it reads the
operation mode, fetches prefixes, VEX/EVEX, opcode, ModRM and SIB byte by byte through
`rme08` at `signExtend temp_rip 64`, and dispatches. In app-view it skips peripherals and
fault handling (`:12644-12645`).

**Instruction pointer.** `read_rip` truncates `rip` to 48 bits (`Prelude.lean:428-429`);
`write_rip` stores `signExtend 48→64` (`Out/RegisterAccessors.lean:43-44`); `add_to_iptr`
model-errors on a non-canonical result (`Out/DecodingAndSpecUtils.lean:63-70`). So the
address **one past** the last instruction byte must be canonical.

**Memory keying.** `rb`/`wb` (`Prelude.lean:1057-1106`) loop over each byte offset (the range
`[0:n-1]i` is inclusive, `IntRange.lean:1`, `:11`), check `canonical_address_p (toInt addr + offset)`
(= `signed_byte_p 48`, `:469-470`), compute `lin_addr : BitVec 48 := mask_signed 48 addr + offset`,
and in app-view use key `zeroExtend lin_addr 52`, i.e. the `Nat` value `(addr + offset) mod 2^48`.
`memi` reads through `read_ram … (sail_mask 64 addr)` (`:442-446`), which reads `mem` at
`addr.toNat` (`ConcurrencyInterfaceV1.lean:280-282`).

**Undefined values.** `undef_flg` → `undef_read` → `undefined_nat` → `choose .nat`
(`Out/RegisterReadersAndWriters.lean:352-360`); `write_user_rflags` writes `undef_flg` into
every flag in the undefined mask (`:362-…`). `choose` draws from `c.choose` and advances
`choiceState` (`ConcurrencyInterfaceV1.lean:132-135`). With `trivialChoiceSource`
(`:14-24`) every undefined value is `0`/`false`.

**rep.** One iteration per `x86_fetch_decode_execute`, with RIP held until the count reaches 0
(from CONTEXT.md; I did not re-read the string code).

**Required harness state.** `lean/Smoke.lean:8-28` shows the user-mode setup:
`sail_model_init`, `app_view := true`, the five Booleans false, `rflags := 0x2`,
`initialise_64_bit_mode` (EFER.LMA, CS.L), `ctrs[4] |= 0x600`.

---

## 2. The theorem

### 2.1 Vocabulary (sketch, not compiled)

```lean
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

/-- The model's state, under the universal choice source (§4.1, edit E1). -/
abbrev XState := SequentialState RegisterType univChoice

/-- One successful x86isa step. Any error is `none`. -/
def xstep (σ : XState) : Option XState :=
  match (x86_fetch_decode_execute ()).run σ with
  | .ok () σ' => some σ'
  | .error _ _ => none

def runN : Nat → XState → Option XState
  | 0,     σ => some σ
  | n + 1, σ => (xstep σ).bind (runN n)

/-- App-view memory key: the low 48 bits (verified in `rb`/`wb`, §1.2). -/
def memKey (a : BitVec 64) : Nat := a.toNat % 2 ^ 48

def Canonical (a : BitVec 64) : Prop := (a.setWidth 48).signExtend 64 = a
```

### 2.2 Main statements (sketch, not compiled; upstream Kraken names)

```lean
variable {p : Program} [WellFormedLayout p] (hints : Nat → Hint)

theorem step_sim (hp : Supported p) (he : Encodable p hints)
    {s : MachineState} {σ : XState} {Q : MachineState → Prop}
    (h : R p hints s σ) (hk : step1 p.toExecutable s Q) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R p hints s' σ' ∧ Frame s σ σ'

theorem refinement (hp : Supported p) (he : Encodable p hints)
    {s : MachineState} {σ : XState} {post : MachineState → Prop}
    (h : R p hints s σ) (hk : Eventually (step1 p.toExecutable) post s) :
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R p hints s' σ' ∧ Frame s σ σ'

/-- R pins the Kraken state, given the data-memory domain. -/
theorem R_determines {s₁ s₂ : MachineState} {σ : XState}
    (h₁ : R p hints s₁ σ) (h₂ : R p hints s₂ σ)
    (hdom : ∀ a, a ∈ s₁.data.dmem ↔ a ∈ s₂.data.dmem) : s₁ = s₂

/-- Non-vacuity of R: every reasonable Kraken state has an x86isa partner. -/
theorem R_total (he : Encodable p hints) (s : MachineState)
    (hcan : ∀ a ∈ s.data.dmem, Canonical a) (hpc : Canonical s.pc.toBitVec)
    (hcode : CodeFits p hints) (hdisj : CodeDisjoint p hints s.data.dmem) :
    ∃ σ, R p hints s σ
```

`R` is §3. `Supported`, `Encodable`, `Hint`, `CodeFits` and `CodeDisjoint` are §3.4 and §4.3.
`Frame s σ σ'` says the x86isa step changed no memory outside `memKey '' dom s.data.dmem` and
no register that R does not track, except `rip` and the choice/cycle/output fields (§3.6).

**Freezing.** Each statement is first landed as a `Prop`-valued definition in
`KrakenRefinement/Statement/` (e.g. `def StepSimStatement : Prop := ∀ …`), before any proof
exists. The theorem is later `theorem step_sim : StepSimStatement`. This lands the statement
without `sorry` and makes any later edit a visible diff to a frozen file (§6.5).

### 2.3 Hypotheses, one by one

| Hypothesis | Why it is needed | What breaks without it |
|---|---|---|
| `[WellFormedLayout p]` | `no_overflow` makes directive addresses distinct, so `directivesAtAddress` returns one instruction (`Program.directivesAtAddress_addrOf`, `Layout.lean:295`). | With only `Layout`, an instruction of size `2^64` would place the next directive at the same address, and Kraken would run two instructions in one step. |
| `Supported p` | Restricts to instructions in Kraken ∩ translated x86isa ∩ the families we prove. An exclusion is a hypothesis, never a `sorry`. | PSHUFB: Kraken defines it, and x86isa model-errors (REGEN item 18), so `step_sim` is false. |
| `Encodable p hints` | The encoder can produce bytes for every instruction at its layout address, with exactly `instrSize k` bytes. | Without it, R's code clause has no bytes to refer to. |
| `R p hints s σ` | The simulation relation. | — |
| `step1 … s Q` / `Eventually … post s` | What Kraken proved. Taken as-is, never copied (settled decision 7). | — |

`Supported` is defined **once, as the target intersection**, and frozen. Partial progress is
`theorem step_sim_family (F) : …` for each family `F`, assembled at the end. This avoids the
trap of a `Supported` that grows as proofs land, which would make "the frozen statement" a
moving target.

`hints` is universally quantified: the theorem holds for every encoding choice the encoder
accepts (§4.3).

### 2.4 Why `∃ n` and not one step

`n = 0`: Kraken no-op steps (`pc` not a directive start, zero-size directives) leave the state
unchanged; the x86isa machine does nothing. `n > 1`: `rep movs`/`rep stos` (Kraken one step,
x86isa `max 1 count` steps); `.nopalign` padding that the assembler fills with several NOP
instructions. There is deliberately no special "n = 0 only if …" rule. Instead `R_determines`
shows that `s'` in the conclusion is not a free choice: it is the unique Kraken state matching
`σ'` (dom dmem is invariant). Without this lemma a reviewer could worry that `∃ s', Q s' ∧ R s' σ'`
lets the proof pick a convenient `s'`.

Because `Eventually` is inductive, `refinement` gives a finite `n`: the x86isa run terminates
in a good state. Because `xstep` is deterministic, "∃ n" means "the unique run passes through
`σ'` at step `n`".

### 2.5 Why refinement and not bisimulation

Kraken is *partial* (`False` on unimplemented paths), *demonic* (`undefined` is `∀ v`), and
has *no code in memory*. x86isa is total on its slice and deterministic given the choice state.
A bisimulation would need every x86isa behaviour to be a Kraken behaviour, i.e. Kraken
complete. That is the separate progress/precision work (§2.7). Refinement is exactly what is
needed to transfer a Kraken proof (`Eventually`) to x86isa.

### 2.6 What it catches and misses

| Kraken defect | Example | Caught? |
|---|---|---|
| Wrong result value | `shr` CF from the wrong bit | **Yes**: `R` fails on the flag. |
| Kraken succeeds where x86isa faults | `movaps` unaligned without `checkAlign`; `div` by zero returning a value | **Yes**: `runN` is `none`. |
| Kraken fixes a value x86isa leaves undefined | `AF` after `and` defined as `false` | **Yes**, because the theorem holds for every choice stream (E1). With `trivialChoiceSource` only, it would be missed whenever Kraken's value is 0. |
| Missing side-effect write outside dmem | x86 writes 8 bytes, Kraken models 4, the extra 4 outside dmem | **Yes**, only because of `Frame`. Without `Frame` it is invisible: R is pointwise. |
| Kraken too cautious (`False`, or `undefined` where x86 defines it) | `unimplemented` for a legal case | **No**: needs progress/precision. |
| Bug shared by Kraken and x86isa/translator | both misread the SDM | **No**: only hardware testing. |
| Out-of-slice instruction | PSHUFB, SSE FP, SHA | **No**: excluded by `Supported`. |
| Errors in R, `UserMode64`, the image loader | R too weak | **No**: these are TCB (§4). |

### 2.7 Future work: progress and precision (not in scope)

Sketches only: *progress*: `R s σ → xstep σ = some σ' → Supported → ¬ step1 s (fun _ => False)`
(Kraken does not reject what x86 runs). *Precision*: for each `undefined` in Kraken, x86isa also
consults the choice source at that point. Neither is attempted before `refinement` is done.

---

## 3. The relation R, clause by clause

```lean
structure R (p : Program) [WellFormedLayout p] (hints : Nat → Hint)
    (s : MachineState) (σ : XState) : Prop where
  regs  : ∀ r : Reg64, σ.regs.get? (gpr r) = some (s.data.regs.get64 r)
  zmms  : σ.regs.get? .zmms = some (Vector.ofFn fun i => s.data.zmms.get512 (RegMm.ofFin i))
  flags : FlagsAgree s.data σ
  pc    : σ.regs.get? .rip = some s.pc.toBitVec ∧ Canonical s.pc.toBitVec
  dmem  : ∀ a v, s.data.dmem[a]? = some v → Canonical a ∧ σ.mem[memKey a]? = some v.toBitVec
  code  : CodeAt p hints σ
  disj  : CodeDisjoint p hints s.data.dmem
  mode  : UserMode64 σ
```
(sketch, not compiled; `gpr : Reg64 → Register` and `RegMm.ofFin` are ours.)

### 3.1 Registers (`regs`, `zmms`)

- **Why**: Kraken observes all 16 GPRs and 32 ZMMs; anything Kraken can read must agree.
- **If dropped**: `R_determines` fails, and `Q s'` could be evaluated at a state whose registers
  differ from the machine's, e.g. a wrong `add` result would go unnoticed.
- **Satisfiable**: `R_total` writes each value.
- **Note**: stating `get? = some v` also asserts the register is present (§1.2, `readReg`).

### 3.2 Flags (`flags`)

`FlagsAgree`: `rflags` bits 0, 2, 4, 6, 7, 11 = `cf pf af zf sf of`; bit 10 = `df`.
- **Why**: these are exactly Kraken's `StatusFlags` plus `df` (`Semantics.lean:334-350`).
- **If weakened** (say, AF omitted): a wrong AF in Kraken would be missed, and a leanVM proof
  that branches on AF (unlikely, but legal) could be about a machine that does not exist.
- The other rflags bits are pinned by `UserMode64` (bit 1, TF, AC) or covered by `Frame`.

### 3.3 Program counter (`pc`)

`rip = pc.toBitVec` and `pc` canonical.
- **Why canonical**: `write_rip` stores `signExtend 48→64`, and `read_rip` truncates (§1.2). A
  non-canonical `pc` can never equal a model `rip` after a write, and the model cannot fetch
  there.
- **pc outside code**: Kraken takes a no-op step (§1.1); `step_sim` uses `n = 0`. No progress
  can be derived from no-op steps, because `Eventually` is inductive. So this case is harmless,
  and R needs no "pc in code" clause. (A clause like that would be *false* after `ret` to the
  caller, which is exactly the postcondition leanVM proves.)
- **pc in the middle of an instruction**: also a Kraken no-op; same treatment.

### 3.4 Memory (`dmem`, `code`, `disj`)

**Data.** Every `(a, v)` in `dmem` is at `memKey a` in `σ.mem`, and `a` is canonical.
- **Why canonical**: `memKey` is injective on canonical addresses (sign extension of bit 47
  determines the top 16 bits), so distinct Kraken bytes never collide in the model. Without it,
  `0x0000_1000` and `0xFFFF_0000_0000_1000` would share a key, and a Kraken store to one would be
  a model store to both.
- **Wrap-around at 2^64**: Kraken wraps (`Mem.lean:24`). The model checks each byte's
  *integer* address `toInt addr + offset` for canonicity and computes the key mod `2^48`
  (`Prelude.lean:1065-1068`). For an access at `0xFFFF_FFFF_FFFF_FFFE` of width 4, both sides see
  keys `…FFFE, …FFFF, 0, 1` (inferred from the code, to be pinned as a lemma). An access that
  crosses `0x0000_7FFF_FFFF_FFFF → 0x0000_8000_0000_0000` is a model error, but the second byte
  is non-canonical, so not in `dmem`, so Kraken is `False` too.
- **Alignment**: Kraken raises `gp_unaligned` only for `checkAlign` AVX/SSE; the model checks
  alignment for the same legacy SSE forms. `UserMode64` pins `AC = 0`, so no `#AC` fault on
  ordinary unaligned accesses.

**Code.** `CodeAt p hints σ`: for every `k` with `p[k]? = some (.instr i)`, with
`bs := codeBytes p hints k` and `a := p.toExecutable.addrOf k`:
`∀ j < bs.length, Canonical (a + j) ∧ σ.mem[memKey (a + j)]? = some bs[j]`,
and `Canonical (addrOf (k+1))` (the address after the instruction, because of `add_to_iptr`).
`CodeDisjoint`: no such `a + j` is in `dom dmem`.
- **Why**: the model fetches code from memory; Kraken does not. Without `code`, the model would
  execute whatever is there.
- **Why disjoint** (accepted choice 2): Kraken stores only into `dom dmem`, so disjointness
  makes code immutable on both sides. Without it, a Kraken store could overwrite instruction
  bytes in the model and the next fetch would run different code from what Kraken assumes.
- **Why "one past the end" canonical**: code ending at `0x7FFF_FFFF_FFFF` would be a model
  error on the next-RIP computation, while Kraken succeeds.

**Other memory** is unconstrained (accepted choice 1, pointwise): the process may map more.

**Data directives** (`byteArray`, `word`) are unconstrained by R (accepted choice 3). Kraken
never reads them as code; a Kraken program that reads rodata does so through `dmem`, so the
precondition must place those bytes in `dmem`, and then the `dmem` clause pins them in `σ`.
leanVM does exactly this: `rodata` is part of `code` (`RustcIngest/Core.lean:31-36`) and
placed in memory by its preconditions (`NativeRustcX64/Rodata.lean`: `Xmss.rc_data`, and GOT contents through `GotAt`, `Elf/X64/Got.lean:19`). For the end-to-end claim the
loader must put the ELF's rodata bytes there; that is a per-binary data check (§4.4).

**Zero-size directives**: inert in Kraken; occupy no bytes; nothing to relate.

### 3.5 `UserMode64 σ`

- all registers present in `σ.regs`;
- `app_view = true`; `ms_reg = fault_reg = handle_exceptions = enable_peripherals =
  inhibit_interrupts_one_instruction = false`;
- `ctrs`, EFER (`msrs[0]`), segment attributes and visible selectors **equal those of a fixed
  harness state `userInit`** built as in `Smoke.lean:8-28`;
- `rflags` bit 1 = 1, TF (bit 8) = 0, AC (bit 18) = 0.

**Why pin control state to exact values** (my proposal, refining "64-bit mode; CR4 0x600"):
listing individual bits invites a missed dependency (CR0.EM, CR0.TS, CR4.OSXSAVE/XCR0 for VEX,
CS.D/L). An exact pin is one constant, obviously satisfiable, and describes the configuration a
Linux process runs in. The cost is generality nobody needs. **Risk**: `userInit` must be a
configuration in which every supported instruction runs; testing (§5) checks it.

**Preservation.** A general lemma "every `.ok` step preserves `UserMode64`" is **false**:
POPF sets TF and AC (`x86_popf`, `Out/PushAndPop.lean:285`). Preservation is therefore proved
inside `step_sim`, for supported instructions only. Kraken has no `popf`
(`Syntax.lean:189-246` operation list), so `Supported` excludes it. `ms_reg`/`fault_reg` are
preserved by every step because nothing writes them (§1.2).

### 3.6 Free state and `Frame`

Free (unconstrained) in R: `choiceState`, FS/GS bases, MSRs other than EFER, `cycleCount`,
`sailOutput`, `log_register_writes`, `haltAddrReg`, rflags bits not named above.
- **FS/GS free**: Kraken's `AddrExpr` has no segment field (`Syntax.lean:134-138`), so the
  encoder never emits FS/GS overrides, and in 64-bit mode the other segment bases are ignored.
- **`Frame s σ σ'`** (my addition to the sketch): the step changes no memory key outside
  `memKey '' dom s.dmem`, and no register outside `{GPRs, zmms, rip, rflags tracked bits}`.
  Without it, a Kraken bug that drops part of a store's footprint, or forgets that an
  instruction writes an extra register, is invisible (table in §2.6). It is also what makes
  leanVM's *confinement* theorems (`verify_confined`) meaningful on x86isa: Kraken proves
  writes stay in its regions, and `Frame` transfers that to the model. **This is a change to
  the accepted sketch and needs the user's agreement.**

### 3.7 The five accepted choices and their risks

| Choice | Risk | Mitigation |
|---|---|---|
| 1. Pointwise memory | None for soundness; x86 may read extra bytes (decoder look-ahead) that must be loaded. | Testing; `R_total` loads only what R names, so a look-ahead shows up as `OutOfMemoryRange` in tests. |
| 2. Code/data disjoint | Excludes self-modifying code and reading `.text` as data (constant pools, jump tables in `.text`). | rustc puts tables in `.rodata`; **PENDING: CORPUS** confirms for the leanVM corpus. |
| 3. Data directives unconstrained | The end-to-end claim needs ELF rodata = Kraken precondition bytes, checked separately. | §4.4 data check. |
| 4. FS/GS and MSRs free (except EFER) | An instruction that reads MSRs (RDMSR) or FS/GS. | Not encodable/supported. `Frame` shows they are not written. |
| 5. Only bit 1, TF, AC pinned in rflags | IOPL/IF dependent instructions (CLI/STI/IN/OUT). | Not in Kraken. |

### 3.8 External calls, stack, initial state

- **External calls** (`memcpy`, `memset`): leanVM's entry crate defines both (`rustc/mem.rs`;
  `build.sh` header) and `check-linked-elf.py` requires them `STB_LOCAL`. They are part of the
  program and proved like any other code. A call to a label outside `p` is `False` in upstream
  Kraken (`resolve_label`), and a jump to `-1` in the fork (consistent on both sides, since the
  encoder uses the same `Labels`).
- **Stack**: just `dmem`. leanVM preconditions place the stack region in `dmem`.
- **Initial state**: for proofs, `R_total` constructs `σ` from `s`. For the end-to-end claim
  the direction is reversed: from a loaded process image `σ` and leanVM's precondition domain,
  project to `s`. A lemma `R_of_project` does this (sketch only, M7).

---

## 4. The translation and trust chain

Effect of a bug, in three kinds:
- **FA (false assurance)**: we conclude "Kraken agrees with x86" for a behaviour where real
  hardware disagrees. The worst kind.
- **FN (false negative)**: a true statement cannot be proved or checked; costs time, finds
  nothing wrong with Kraken.
- **US (unsound theorem)**: a Lean-level falsehood is accepted.

### 4.1 x86isa → Lean model

| Step | What / who | How it is checked | Effect of a bug | Reduce trust |
|---|---|---|---|---|
| ACL2 x86isa `78cd95e` | The spec. Shilpi Goel et al. | Decades of use; co-simulation vs. hardware upstream; ACL2 proofs of internal lemmas only. | FA if Kraken shares the mistake. | Hardware/SDE differential testing of the Lean model on corpus instructions (T2 below). |
| ACL2 server macro expansion (`translator/callACL2.py`) | Expands macros (e.g. `def-inst`, `pshuf-gen`) in a live ACL2 with x86isa loaded. | ACL2 itself. | Same as a translator bug. | Low risk: ACL2 does the expansion. |
| Python translator (≈10k lines, `translator/*.py`) | 2023 Cambridge code, ported in 2026; every change logged in `translator/REGEN-2026-NOTES.md`. | Sail type-check; `Smoke.lean`; no systematic differential test yet. **The working tree is uncommitted** (`git status` shows modified `SailASTelems.py`, `SailTypes.py`, …). | FA if a mistranslation coincides with a Kraken bug, otherwise FN. Mistranslations that *weaken* the model (extra errors) only cause FN. | **T1: differential test of the Lean model against ACL2 x86isa execution** on random instruction streams covering the corpus instruction forms. This checks translator + Sail + Lean backend at once. Commit and tag the translator before M1. |
| Hand-written Sail support (`handwrittenSupport/*.sail`, 1369 lines) | `rb`, `wb`, `memi`, `select_segment_register`, `logext`, `floor`, `mod`, rotates, merges. | Partly re-checked against ACL2 in 2026 (REGEN notes "Hand-written memory primitives"). **Not re-checked**: `logext`, `floor`, `mod`, `fast-rotate-*`, `merge-*`. | FA possible: these sit under shifts, rotates, division, sign extension. | Re-check the five against ACL2 before proving any family that uses them; T1 covers them dynamically. |
| Sail 0.20.3 type-check | Rejects ill-typed output. | `tc-exit=0` in `scripts-2026/full.sh`. | Only catches type errors. | — |
| Sail Lean backend (`sail --lean`) | Rems project. Pretty-prints Sail to Lean. | Lean elaboration of 112,217 lines; `Smoke.lean`. | FA possible in principle (e.g. wrong operator precedence). | T1. |
| lean-sail v6 library | `EStateM`, `readByte`, `choose`, `IntRange`. | Read by me for the pieces cited in §1.2. | FA if `readBytes` byte order or `IntRange` bounds were wrong. | Already read; small; pin by revision `c816ea7a`. |
| **Edit E1: universal choice source** | Ours. One line in `Out/Defs.lean:351`/`352` plus a new definition. | Diff is one line; logged. | US if the edit changed anything else. | Apply as a checked patch; CI diffs regenerated output + patch against the vendored copy. |
| Toolchain port edits (v4.29 → target, **PENDING: TOOLCHAIN**) | Ours. | Build; `Smoke.lean` re-run. | FN mostly; FA only if an edit changes meaning. | Every edit logged, each one a mechanical rename or tactic fix, never a definition body change. |
| Lean kernel | Trusted. | — | US. | `#print axioms` = `[propext, Classical.choice, Quot.sound]`. |

**E1 in detail.** Settled decision 3 says "generic over `ChoiceSource`". I propose a
narrower edit with the same strength:

```lean
/-- Every choice stream: the state is a step counter and an arbitrary oracle. -/
def univChoice : ChoiceSource where
  α := Nat × (Nat → (p : Sail.Primitive) → p.reflect)
  nextState _ st := (st.1 + 1, st.2)
  choose p st := st.2 st.1 p

abbrev SailM := PreSailM RegisterType univChoice exception
```
(sketch, not compiled.) R leaves `choiceState` free, so `step_sim` holds for **every oracle**,
i.e. every way of resolving every undefined value along the run. That is what "∀ choice source"
was meant to buy. Making `SailM` take a `ChoiceSource` parameter instead would change the
signature of every generated definition (112k lines): a large, error-prone edit, and slower
elaboration. **Rejected**. **Risk**: if a reviewer wants literally `∀ c : ChoiceSource`, a transfer
lemma (any `c`-run is a `univChoice`-run with the oracle that replays `c`'s choices) is
straightforward but unproved here.

**Where the model is weaker than hardware.** Each such place is a model error, so it can
cause FN but never FA: non-canonical addresses, MMX/x87, CRC32, segment loads, three-byte
opcodes, SSE FP (REGEN items 3-5, 18-19), and recursion fuel (`RECURSION_FUEL = 1024`).

### 4.2 Rust → assembly → Kraken program

| Step | What / who | How it is checked (today, in leanVM) | Effect of a bug | With our per-binary check |
|---|---|---|---|---|
| rustc 1.99.1 (`rustc/rust-toolchain.toml`), flags in `rustc/build.sh` | `-C opt-level=3 -C codegen-units=1 -C lto=fat -C panic=abort -C target-cpu=x86-64 -C target-feature=-sse,-sse2 -C llvm-args=-align-all-functions=4`, musl. | Reproducible: `build.sh --check` rebuilds in two trees, compares with `SHA256SUMS`. | The `.s` may not be what the Rust means: irrelevant to soundness of the proofs, which are about the `.s`. | Not trusted. |
| Assembly text `signatures-x86_64.s` (4718 lines) | rustc's output, committed and pinned. | SHA-256. | — | Not trusted. |
| Kraken parser (`Kraken.X64.Parser.parse`, used by `RustcIngest/X64.lean`) | Kraken + leanVM ingestion (`RustcIngest/Core.lean`, 860 lines). | `faithful.sh`: print the program back with Kraken's printer, assemble with clang, compare objects with `compare.py`. Trusts printer, clang and `compare.py` (`faithful.sh` header). | A misparse makes leanVM's proof about a different program. | Not trusted: the byte check compares `encode(p)` with the ELF directly. |
| Assembler + linker (clang `-c`, then a link) | LLVM MC. | `check-linked-elf.py` compares the linked ELF with a reference `.o`, byte by byte except relocations, and checks relocation targets. | The ELF may not be the `.s`. | Not trusted. |
| Layout = ELF addresses (`run/elf_witness.py`) | Python + `objdump`, emits a Lean `Host` with per-instruction sizes. | `flatSecsOk` in Lean checks sizes sum to section lengths. | The layout may not match the ELF (see R5). | Not trusted: `Encodable` at that layout + byte equality checks it. |

### 4.3 The encoder

**Question: is the encoder in the TCB?** Verified reasoning, not a slogan:

1. `R` names the bytes `encode(p)`. `step_sim` is a theorem about *those* bytes: "x86isa
   running `encode(p)` from an R-related state behaves as Kraken says `p` behaves".
2. If `encode` emits wrong bytes for an instruction `i` (say `sub` for `add`), then `step_sim`
   for `i` is false and cannot be proved. So a wrong encoder **cannot make the theorem unsound**.
3. But step 2 has an exception: if Kraken's semantics of `add` is *also* subtraction, the wrong
   encoder and the wrong Kraken agree, and the theorem holds. The theorem then says nothing
   about what the *text* `add` means. So the encoder **is** in the TCB for the claim "Kraken's
   semantics of the assembly syntax is right".
4. leanVM does not need that claim. It needs "the shipped binary does what the Kraken proof
   says". Add a per-binary check `ELF bytes at the ELF addresses = encode(p)` at the ELF's
   layout. Then the theorem applies to the shipped bytes, whatever `encode` does. A shared
   encoder/Kraken bug (step 3) shows up as a byte mismatch, unless the assembler made the same
   choice, in which case the shipped bytes really do what Kraken says.
5. So, with the per-binary check, the encoder, the parser, rustc, the assembler, the linker,
   `compare.py` and `elf_witness.py` all leave the TCB of the end-to-end claim. What remains:
   the model chain (§4.1), R and `UserMode64`, the ELF image loader, and the Lean kernel.

The observation in the brief is therefore **confirmed with one refinement**: the encoder is
out of the TCB of `step_sim` and of the end-to-end claim, but in the TCB of any claim about the
meaning of assembly *text*. That claim is not one we need.

**Options compared.**

| | (A) Encoder + per-binary byte equality | (B) R over ELF bytes + decoder hypothesis | (C) Trust GNU as / LLVM MC |
|---|---|---|---|
| Statement | `R` uses `encode p hints`; general over all `p`. | `R` takes `code : Int64 → Option UInt8` and assumes `Decodes code addr i`. | `R` takes bytes "from the assembler"; no general theorem possible (an assembler is not a Lean function). |
| In TCB | Image loader. | Image loader. The decoder relation is out of the TCB by the same argument as (A). | Assembler, printer, `compare.py`. |
| Proof cost | Per family: the encoder's forms only. | Per family: **every** byte pattern the decoder accepts (redundant prefixes, both ModRM directions, …), unless the decoder is restrictive, in which case it is an encoder in disguise. | Per binary, concrete; or none. |
| Real binaries | Must match the assembler's choices exactly. | Accepts any valid encoding. | Trivially. |
| Kernel cost of the check | Byte equality, cheap. | Decoding, more expensive. | — |

**Recommendation: (A) with encoding hints**, which is (A) made tolerant of the assembler's
choices:

```lean
/-- A per-instruction choice among equivalent encodings. 0 is LLVM MC's default. -/
structure Hint where form : Nat

structure EncCtx where
  addr  : Int64                 -- address of the first byte: p.toExecutable.addrOf k
  size  : Nat                   -- the layout's instrSize k
  label? : Label → Option Int64 -- upstream; the fork passes `Labels` (label, gotSlot)
  hint  : Hint

/-- `some bs` means: `bs` encodes `i` at `ctx.addr`, and `bs.length = ctx.size`. -/
def encode (ctx : EncCtx) (i : Instr) : Option (List UInt8)

def Encodable (p : Program) [Layout p] (hints : Nat → Hint) : Prop :=
  ∀ k i, p[k]? = some (.instr i) → (encode (ctxAt p hints k) i).isSome
```
(sketch, not compiled.) A hint selects among forms such as `01 /r` vs `03 /r`, imm8 vs imm32,
rel8 vs rel32, and NOP padding patterns. The theorem is `∀ hints`, so the hints for a binary
can come from an untrusted tool (disassembly), and the check still compares bytes.

**Correctness obligation of the encoder.** None, separately. Its correctness *is* `step_sim`.
Two cheap properties are proved for robustness: `encode_length` (`some bs → bs.length = ctx.size`)
and determinism (it is a function).

**Layout coupling.** Displacements depend on label addresses, which depend on sizes, which
depend on displacements (branch relaxation). We do not solve this fixpoint in the theorem. The
layout is a given (`[WellFormedLayout p]`, as in Kraken), and `encode` *checks* consistency
through `ctx.size`. An untrusted tool (the ELF, or a relaxation pass) supplies the layout.
`.nopalign a`: the padding is `(-addr) mod a` bytes; if that is 0, no `instrSize ≥ 1` can
match, so `Encodable` fails. This is a real issue (R5).

**Why not (B)**: the decoder relation must be proved for all byte patterns it admits, and a
restrictive decoder is an encoder. **Why not (C)**: no general theorem; trusts three tools.
(C) remains the *testing* source of bytes (settled decision 2) behind the same
"bytes + size per instruction" interface.

### 4.4 Layout ↔ ELF addresses, labels, relocations

- **Layout**: `start` and `instrSize` must be the ELF's. leanVM builds them from `objdump`
  (`run/elf_witness.py:42-70`) and flattens sections with gap `word` fillers
  (`Elf/ElfWitness.lean`, `flattenProg`). Under (A) these sizes are checked, not trusted.
- **R5 (observed, unverified)**: `elf_witness.py` merges runs of NOPs into one size per
  `.p2align` (`:62-68`), and Kraken gives each instruction at least one byte. PR #992 says it uses
  `instrByteLen` "so zero-byte `.align 16` directives in `xmss_verify` and `wots_leaf` satisfy
  `flatSecsOk`". `instrByteLen`/`instrSizeList` use `max 1 s` (`elf_witness.py:1089-1095`,
  `ElfWitness.lean` `instrSizeList`). A zero-byte align that `objdump` does not list would take
  the *next* instruction's size, or a phantom 1. If so, the Kraken layout differs from the ELF
  after that point, and `flatSecsOk` cannot notice because it compares the layout with itself.
  I have **not** confirmed this; it needs a run on the actual ELF. Under (A), `Encodable` would
  reject such a layout. A fix on the Kraken side needs zero-size alignment directives, which
  upstream Kraken does not allow (`instrSize_pos`).
- **Labels**: the encoder takes the same `Labels`/`label?` as `step1`, so a label at a wrong
  address affects both sides identically: the theorem stays true, and the byte check catches
  the mismatch with the ELF.
- **Relocations**: the byte check compares *final, linked* bytes, so relocations are resolved
  by construction: the encoder computes `rel32 = target − (addr + size)` from the layout.
  GOT slots (fork `ConstExpr.gotSlot`, `Labels.gotSlot`) are addresses; the slot *contents* are
  data in `dmem` (leanVM's `GotAt`). For PIE, slot contents are written by the dynamic loader
  (`R_X86_64_RELATIVE`), so the image loader must model that relocation: in the TCB.
- **Data check**: rodata and GOT contents in the loaded image must equal the bytes leanVM's
  precondition puts in `dmem`. This is a second `decide`-able check over the image.

---

## 5. Satisfiability and non-vacuity

### 5.1 What is checked

For each program:
1. **Parse**: `p` as leanVM elaborates it (fork) or as upstream parses it.
2. **Supported**: compute the instruction forms of `p`; intersect with Kraken ∩ translated
   x86isa. Report every form outside.
3. **Encodable at the real layout**: `Encodable p hints` at the ELF layout with hints from
   disassembly.
4. **Byte check**: ELF image bytes = `encode(p)`.
5. **R satisfiable**: build `s` from leanVM's witness (`elf_witness.py --kat-yaml`, KAT inputs),
   `σ := toX s`, check `R` by `decide`.
6. **Lockstep test of `step_sim`**: run Kraken step by step (concrete `undefined` choices) and
   `runN` on the model; check `R` and `Frame` after each Kraken step, with several oracles
   for `univChoice`.
7. **Proof**: `R_total` (general), then a guard theorem per corpus program instantiating
   `refinement`'s hypotheses.

### 5.2 Programs

| Program | Source | Status |
|---|---|---|
| Kraken examples (`Kraken/X64/Examples/{Memcpy,CallConv,…}.lean`) | upstream | **PENDING: CORPUS** (MMIO examples use `nonmem_*`, so Kraken is `False` there; excluded) |
| leanXMSS verifier (`xmss_verify` + callees) | leanVM #990/#992 | **PENDING: CORPUS**, **PENDING: SATISFIABILITY** |
| leanSPHINCS verifier | leanVM #946 stack | **PENDING: CORPUS** |
| DA | leanVM `formal/lean_da` | **PENDING: CORPUS** |
| leanVM verifier (no_std) | leanVM `rustc/vm` (absent on this branch: `ls formal/lean_sig_asm/rustc/vm` fails) | **PENDING: CORPUS** |
| Prover | — | Excluded (user decision) |

Results per program (instruction forms outside the slice, encodability, R witness, lockstep
outcome): **PENDING: CORPUS, SATISFIABILITY**.

---

## 6. Engineering plan

### 6.1 Package layout (git, `kraken-refinement`)

```
kraken-refinement/
  lakefile.toml             requires Kraken (pinned rev), x86isa-model (pinned)
  KrakenRefinement/
    Statement/              frozen Prop definitions; imports only Kraken + Model + Defs
    Model.lean              XState, xstep, runN, memKey, Canonical, UserMode64, userInit
    Encode/                 Hint, EncCtx, encode (per family), Encodable, encode_length
    Relation.lean           R, FlagsAgree, CodeAt, CodeDisjoint, Frame
    Supported.lean          the frozen target intersection
    Proof/                  Decode lemmas, per-family step lemmas, refinement_of_step_sim
    Binary/                 ELF image loader, byte check, data check
    Test/                   guard theorems, lockstep harness
  model/                    vendored generated Lean + E1 patch + toolchain patch + checksums
  corpus/                   program inputs (CORPUS agent)
  doc/DESIGN.md
```

### 6.2 Toolchain

**PENDING: TOOLCHAIN.** My analysis, for the agent to confirm or refute: the theorem must be
stated against the Kraken revision whose `step1` leanVM's theorems use, or it does not compose
(§1.1). That is the fork `6930e39c` on Lean `v4.36.0`. Upstream `566929d1` on
`nightly-2026-09-21` differs in `Layout`, `Labels` and `Effects.All`. So I lean towards
**fork + v4.36.0**, moving the model from v4.29.0 to v4.36.0 (a smaller jump than to the
nightly, inferred). An upstream variant of the statement can follow if upstream merges the
fork's changes.

### 6.3 Build speed for a 112k-line generated model

- **Never unfold `x86_fetch_decode_execute` wholesale.** `Out/Step.lean` is 12,657 lines with
  very deep nesting (line 4569 is indented by hundreds of columns). Instead, prove
  **decode lemmas** per opcode family: given concrete prefix/opcode bytes at `memKey rip`,
  `x86_fetch_decode_execute` equals the call of that family's semantic function. The bytes are
  concrete up to register fields; case-split on the 16 registers.
- **Memory simp set**: `readByte`/`writeByte` on `ExtHashMap.insert`/`get?`, `memKey` arithmetic.
- **Per-instruction lemmas** on the semantic functions (e.g. `gpr_add_spec_8`) in BitVec form,
  proved once, reused by every encoding form.
- **No `bv_decide`, no `native_decide`**: both rely on `Lean.ofReduceBool`, an extra axiom that
  breaks the "standard three axioms" rule (leanVM's `escape-scan.py` also blocks `bv_decide`).
  Use `bv_omega`, `simp` with BitVec lemmas, and `decide` on small finite cases.
- Profile the first family before scaling (lean4-build-speed playbook); keep each family in its
  own module so edits rebuild small cones.

### 6.4 Milestones (each a PR-sized commit)

1. **M0** This design; frozen `Statement/` (Prop definitions) after review.
2. **M1** Toolchain port (**PENDING: TOOLCHAIN**), E1, `Smoke.lean` green; translator committed.
3. **M2** `R`, `UserMode64`, `Frame`, encoder for the corpus forms; `R_total`, `R_determines`.
4. **M3** Lockstep testing of `step_sim` on the corpus (§5.1 step 6); T1 differential testing.
5. **M4** `refinement` from `step_sim` (generic induction on `Eventually`; cheap).
6. **M5** `step_sim` for one family end to end (`mov r64, r64`, then `add r/m64, r64`).
7. **M6** Families covering the leanXMSS corpus.
8. **M7** Image loader + byte/data checks on the leanXMSS ELF; compose with
   `XmssVerifier.verify_correct` into an end-to-end theorem on x86isa.

### 6.5 Review discipline

- Statements frozen in `Statement/`; a script fails CI if those files change without a recorded
  review.
- `#print axioms` on every public theorem: `[propext, Classical.choice, Quot.sound]` only.
- Lexical ban: `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`,
  `extern` in first-party code.
- Every hypothesis has a guard theorem instantiating it on a corpus program (§5).
- Model edits (E1, port) only as checked patches with a log.

---

## 7. Risks and open questions, ranked

1. **R1: Kraken revision mismatch.** A theorem against upstream does not compose with leanVM's
   fork-based proofs. **PENDING: TOOLCHAIN.**
2. **R2: Proof cost through the generated decoder.** Possibly the dominant cost. Mitigation §6.3.
   Measure on M5 before committing to M6.
3. **R3: The slice may be too small for the corpus.** **PENDING: CORPUS.** leanVM disables SSE,
   which helps.
4. **R4: Encoder must reproduce LLVM MC's choices** for the byte check. Hints reduce this to
   choosing among forms; NOP padding patterns are the fiddliest.
5. **R5: Zero-byte `.align` vs `instrSize_pos`**, and a possible layout drift in leanVM's
   witness (§4.4). Unverified; needs one run on the ELF.
6. **R6: Shared bugs** with x86isa or the translator. Only T1/T2 testing reduces this.
7. **R7: Hand-written support layer** parts not re-checked (§4.1).
8. **R8: Decoder look-ahead** reading bytes past the instruction end, unloaded in `R_total`'s σ.
9. **R9: `Frame` and exact control-state pinning** are changes to the accepted sketch; need
   user agreement.
10. **R10: Uncommitted translator.** The model cannot be reproduced from a pinned revision today.

Open questions for the user: Q1 adopt `Frame`? Q2 accept `univChoice` instead of a generic
`SailM`? Q3 fork or upstream as the statement's target? Q4 pin control state exactly?

---

## 8. Glossary

- **app-view**: x86isa mode without paging; linear address = physical key (low 48 bits).
- **Canonical address**: bits 63..47 all equal.
- **dmem**: Kraken's data memory, a partial map from 64-bit addresses to bytes.
- **Encodable / encode / Hint**: §4.3.
- **Eventually**: Kraken's inductive "reaches post in finitely many steps".
- **FA / FN / US**: false assurance / false negative / unsound theorem (§4).
- **Frame**: x86 step changes nothing outside what R tracks (§3.6).
- **Host / Placed**: leanVM fork's program-with-layout class and placement facts.
- **Layout**: Kraken's placement of a program (`start`, `instrSize`).
- **ms / fault**: x86isa's model-state-error and fault flags; never written in this translation.
- **R**: the simulation relation (§3).
- **Refinement**: Kraken behaviours are realised by x86isa (one direction).
- **SailM / EStateM**: the model's state-and-exception monad.
- **step1**: Kraken's one-step demonic predicate transformer.
- **Supported**: the frozen instruction intersection.
- **univChoice**: the choice source whose state is an arbitrary oracle (E1).
- **UserMode64**: the pinned 64-bit user-mode configuration (§3.5).
- **T1 / T2**: differential testing of the Lean model against ACL2 x86isa / hardware.
