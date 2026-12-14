# Kraken ↔ x86isa refinement: reference tables

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../README.md).

The lookup material of the design: the verbatim Lean of the statements, tables, measurement
records and the full issue write-ups, which only some readers need. The decisions, their reasons,
the caveats and the trusted base are in [DESIGN.md](DESIGN.md). Each section here carries the
number of the DESIGN section it belongs to, so a citation "DESIGN §3.1" leads to DESIGN §3.1 (the
summary and the decisions) and from there to §3.1 here (the definitions). The text was moved here
unchanged; a section number without a document name in this file refers to DESIGN, and "this
document" in the moved text means the design.

---

## §1.1 (reference part) Kraken: the fork (target) and upstream (reference)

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

**rep.** `repeatString` (`Semantics.lean:629-635`) runs all `count` iterations in **one** step. With
address size 32 and count 0, the write-back of rcx and the pointers is `undefined` (`:636-645`).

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

---

## §1.2 (reference part) The generated x86isa model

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

`sailThrow` appears on 11 lines of `vendor/x86isa/Out/*.lean`: 10 call sites plus its definition.
The only catch is `sailTryCatchE` in the hand-written `x86_run_halt` (`Out/Main.lean:106`), and the
step does not reach it. Nothing reachable from `x86_fetch_decode_execute` writes `ms_reg` or
`fault_reg`. Only `initialize_registers` in the root `Out.lean:45-46` writes them. So **`.ok` means
success**: no fault, no model error, no stub, and every byte read was loaded.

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

**Module count.** 77 modules in `Out/` plus the root `Out.lean` (`ls vendor/x86isa/Out | wc -l`); 76
until round 4 stage U1 added `vendor/x86isa/Out/ThreeByteOpcodesDispatch.lean`. Round 0 wrongly
said 83.

---

## §2.1 (reference part) Vocabulary: `Statement/Defs.lean`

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

---

## §2.2 (reference part) The other statements, and what is proved about them

```lean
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

---

## §2.5 (reference part) How the cost of D-A was resolved, step by step

**How the cost was resolved** (reviews E-2, G-1, H-3, H-11). `step1C` is a different transition
relation from Kraken's `step1`: leanVM has about 300 `Eventually (step1 …)` statements (304 by
reviewer E's grep over leanVM `formal`), the fork's step tactics are keyed on `step1`, and nothing
in `Xmss.lean:154-169` implies canonicity. Before stage LIFT the route was a lifting lemma with a
per-function invariant, and the cost was estimated, not measured:
- `eventually_step1C_of_inv` (proved, `Main.lean`) asks an invariant `Inv` to be re-established
  by *every* step, forever. Review G-1 showed that this is unusable where it matters: after
  `post` (e.g. `pc = retAddr` in the caller) the run continues in code the lemma knows nothing
  about, and `verify_correct`'s `retAddr` is unconstrained. It is kept, but is not the route.
- `eventually_step1C_of_inv_until` (round 3, from reviewer G's compiled proof) only asks
  `Inv s → ¬ post s → step1 Host.exe s Q → step1 Host.exe s (Inv ∧ CanonSucc)`. It turns
  leanVM's existing `Eventually (step1 Host.exe) post s` plus `Inv s` into
  `Eventually step1C post s`, with the standard three axioms only
  (`doc/evidence/stmt-work/axioms-all.out`).
- Reviewer E: to give `CanonSucc` after `ret`, after `jmp`/`call` through a register or GOT slot,
  and after arithmetic on rsp, `Inv` must say which stack slots hold canonical return addresses,
  the frame offset at each pc, and that no store overwrites a return-address slot: a second
  proof about each function. The estimate ranged from one such invariant per function (lower
  bound) to changing about 300 statements and the step tactics (upper bound).

Stage LIFT came in below the lower bound: `eventually_step1C_of_step1` builds the invariant once,
generically, for every program that passes `stackCheck`, so leanVM owes only the hypotheses of
`headline_step1` listed in option (a). The evidence, in order: `leaf_eventually_step1C`
(`Witness.lean:173`) proved `Eventually step1C` for `push %rbx; pop %rbx; ret` under a hand-made
`Host`, by three direct steps; guard G4a asked for the same through a lifting lemma, which stage
LIFT did generically (`leaf_eventually_step1C_generic`, `doc/evidence/lift.md`); stage COMPOSE then
composed leanVM's own proofs at 3a2085219b with `headline_990_ret` (`verify_refines`,
`<f>_refines`, `doc/evidence/compose.md`). Nothing is composed for ae850bda.

---

## §3.1 (reference part) Definitions: `Statement/Defs.lean`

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

---

## §3.3 (reference part) The pinned registers and the compiled pin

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

---

## §3.3 (reference part) Who reads the control bits

- **The control bits Linux sets, and who reads them (round 4 stage S).** Every read of `ctrs` in the
  vendored model is listed by `test/hw/r4-S/ctrs_census.out`. On the paths of the proved forms the
  model reads CR0.TS, CR0.EM, CR4.OSFXSR (`chk_exc_fn`) and CR0.AM (`alignment_checking_enabled_p`),
  and no other `ctrs` reader; this rests on the census (a regex scan) and on execution
  (`test/hw/r4-S/PinCheck.lean`), not on a theorem. The other readers of these bits are off the
  proved paths: the x87 escapes of `one_byte_opcode_execute` (CR0.TS/EM, under `":FPU"` feature
  tests) and the inline checks of `two_byte_opcode_execute` for EMMS, FXSAVE/FXRSTOR,
  MOVQ2DQ/MOVDQ2Q (F3/F2 0F D6), a 0F 01 /3 register cell (rm = 111) and the XSAVE-family cells; the
  hand-written semantics (`Manual/Exec.lean` `faultM`) reads CR0.TS, CR0.EM, CR4.OSFXSR, CR4.OSXSAVE
  and XCR0. The pin has the Linux values of all of them: TS = EM = 0 (eager FPU), AM = 1, OSFXSR =
  1, OSXSAVE = 1 (CPUID.1:ECX.OSXSAVE[27] = 1 on the host), XCR0 = `0x2E7` (measured). CR0.MP/NE and
  CR4.OSXMMEXCPT are set and read by nobody. Bits the model reads only off the proved paths are left
  0, although Linux sets them on this host (CPUID.7 and `/proc/cpuinfo` show UMIP, FSGSBASE, SMEP,
  SMAP, OSPKE): CR4.UMIP (`two_byte_opcode_execute`, SGDT/SIDT/SLDT/STR/SMSW), CR4.FSGSBASE
  (RD/WRFSBASE), CR4.DE (MOV DR), CR4.PCE (RDPMC), CR4.OSXSAVE in the XSAVE-family opcodes, CR0.PE,
  and CR0.WP/CR4.SMEP/SMAP/CR3 (`ia32e_la_to_pa_without_tlb`, paging, unused in the app view). A
  user process cannot read CR4, so these values would be inferred, not measured; none of them
  changes a step of a proved form. One consequence: the pin has XCR0.PKRU = 1 (bit 9, measured) with
  CR4.PKE = 0, a combination Linux never runs with; nothing on a proved path reads either bit. The
  model never reads XCR0 at a literal index and never checks CR4.OSXSAVE/XCR0 for VEX/EVEX (I-160).
  `Model.XsavePin.chk_exc_fn_pin_agree` and `alignment_checking_enabled_p_pin_agree` prove that
  these two `ctrs`-reading functions have the same outcome under the round-3 pin (`ctrsR3`) and this
  one, and `ctrs_pin_diff` states the exact change.

---

## §3.8 (reference part) The round-0 `SupportedTarget` sketch

```lean
/-- One constructor per (operation, operand shape, width) encoding form. Decidable.
    Every form has address size W64: `formOf` returns `none` for `address_size ≠ .W64`. -/
inductive Form | addRR (w : Width) | addRM (w : Width) | movRM (w : Width) | jcc | callRel | ret | …
def formOf : Instr → Option Form
def SupportedTarget (i : Instr) : Prop := ∃ f ∈ targetForms, formOf i = some f
```

`targetForms` is the corpus forms, intersected with Kraken and the translated x86isa slice. CORPUS
(§5.4) gives the mnemonic-level answer. Every leanXMSS, leanSPHINCS and DA instruction is in all
three. The current verifier also needs `bsr`, `div`, TZCNT (`rep bsf`), `ud2` and a `rep movsq`
syntax variant. All of these are in the x86isa slice, but not in the fork. So `targetForms` should
be fixed at form level from the signature corpus first. Extending it to the verifier needs Kraken
changes. CORPUS is mnemonic-level, so form-level membership is computed in M2. It was to live in
KrakenRefinement/Supported.lean (a file that was never created) and be frozen with the statement.
Proved subsets are `S := fun i => ∃ f ∈ provedForms, formOf i = some f`.

---

## §3.8 (reference part) The feature-bound theorems

**Proved feature bounds (round 4, stage F).** `featuresNeeded` (`KrakenRefinement/Features/`,
doc/design/EXTEND-4.md "Stage F as landed") lists the CPUID features an instruction needs beyond
baseline x86-64, and the following theorems say which features each proved set can use:
`features_xmss` and `features_xmss3a20` (`S_xmss`, `S_xmss3a20`: none), `features_ext` (`S_ext`: at
most BMI1, LZCNT, POPCNT and, since stage P5, ADX; the BMI2 forms are in `S_C`, so only in
`S_extX`), `features_extX_low` (`S_extX` with `usesHighVex i = false`: at most BMI1, LZCNT, POPCNT,
BMI2, AVX, AVX2 and ADX) and `features_extM` (all of `S_extM`, no hypothesis: at most those and
SSSE3, SSE4.1, SHA, AVX512F, AVX512VL, each needed even with `usesHighVex i = false`), with one
lemma per batch and every feature of each bound attained (`features_*_attained` for every feature
but ADX, `features_*_adx_attained` for all of them, ADX included). `usesHighVex i` says that a
VEX-form operation has a register among xmm/ymm16-31, which GNU as assembles as EVEX;
`usesHighVex_of_encodable` proves that every instruction of a program `Encodable` under `Enc.encX`
has `usesHighVex i = false`, so `features_extX_low` holds for every program the `headline_extX`
hypotheses admit (the EVEX-only operations of `S_D`, on any of the 32 registers, also have
`usesHighVex i = false`; they give the AVX512F and AVX512VL of `features_extM`). `features_extX`
(all of `S_extX`) adds AVX512F and AVX512VL for the VEX members on 16-31 that no headline covers.
SHA and legacy SSE operations on xmm16-31 have no encoding and keep the value of the operation (the
EVEX map-4 SHA form GNU as 2.42 emits was removed from the APX specification and from GNU as 2.43).
They are outside the headline statements: the CPU-feature assumptions above are unchanged; the
theorems make them checkable per batch. `test/hw/intel-probe/` is the probe for the `bsr r32`
idealisation (and I-130), with this host's output and the Intel run of 2026-12-11.

---

## §3.9 (reference part) What is proved, and the witnesses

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

---

## §4.3 (reference part) The padding convention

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
  rejects others). **In scope of the design:** `pad ∈ {none, some 0x90}` (NOPs, possibly one `jmp`);
  only `none` is in a proved set (`S_nopAlign`). **Out of scope:** every other `pad` (excluded;
  `NopAlignFill` names the forms, no statement uses it): the bytes are in general not NOPs, Kraken
  skips them and the CPU executes them, so `step_sim` fails (shown for `pad = 0`, I-4). `some 0x190`
  is excluded too, although GNU `as` truncates it to 0x90; nothing in the corpus needs it. The
  encoder uses the address, not `ctx.size` (which is only checked). After a data directive GNU `as`
  emits one `90` and then the NOP fill of the rest; that variant is left to the hints, and G-enc
  must cover it.

---

## §4.4 (reference part) The hand-written Sail layer: inventory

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

---

## §4.4 (reference part) Versioning, before and after round 4 stage U1

**Versioning (review B-3; settled decision 9): the four items this section listed as missing are
closed by round 4 stage U1 (below).**
- **Done** (TOOLCHAIN agent, verified):
  - `vendor/x86isa/PROVENANCE` records the sha256 of the generated Lean input, the
    post-processing steps, and the import time.
  - The vendored, post-processed model is **committed** (`git ls-files vendor/x86isa` lists
    `vendor/x86isa/Out/*.lean`; commit `fc9cfe4`).
  - A fresh import, post-processed, is byte-identical to the vendored copy (TOOLCHAIN.md §2).
  - The diffs are in `doc/evidence/model-postprocess.diff` (since round 4 stage U1 the generated
    input of the current model against `vendor/x86isa`: 1,328 lines, 192 of them `+`/`-` lines other
    than file headers; the round-3 file had 191 by that count, which TOOLCHAIN.md gives as 189; the
    new ones are one more `variable [SailChoice]` for the new module, and the `prelude.sail` line
    numbers in assert strings moved by `cpuid_flag_fn`) and `doc/evidence/lean-sail-v4.36.diff` (the
    patch of lean-sail v6; since round 2 stage S3 the vendored lean-sail is `main` `e4745c82` and
    its only local change, the toolchain line, is `vendor/lean-sail-v4.36.patch`).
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
- **How round 4 stage U1 closed them** (doc/design/EXTEND-4.md, "Stage U1 as landed"): items 1-3:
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
  Item 4: `doc/evidence/x86isa-input-sha256.txt` and
  `doc/evidence/x86isa-vendored-sha256.txt` list the sha256 of every generated and every vendored
  file (78 each). Each list is the `sha256sum` output that `scripts/import-model.sh` hashes, so
  `sha256sum` of the list file is the input or vendored sha256 in `vendor/x86isa/PROVENANCE`.

---

## §5.1 (reference part) Status of each hypothesis at the end of the design rounds

**Status of each hypothesis of `StepSimFor`/`RefinementFor` at the end of the design rounds**
(review G-3; as of `e3f4c08`, a snapshot: the guards were not tracked under these names
afterwards). At that point the hypotheses were witnessed one at a time, never together; G0 was to
close that.

| Hypothesis | Kernel-proved, for which instance | Tested (programs, stack) | Missing |
|---|---|---|---|
| `[Host]` | the leaf Host (`Witness.lean`, hand layout, `addr_determines_offset` proved) | 25 programs, layouts from GNU `as` (§5.6) | an ELF-derived Host (G2b, G3) |
| `ProgIn S` | — | — (no fixed S) | `targetForms` (M2), G0/G1 |
| `Encodable E hints` | — (no `Encoder` value exists) | `CodeFits` half only, 25 programs | the encoder (M2), G0/G1 |
| `R E hints s σ` | parts: `UserMode64 (userState c)` for every source; `MemAgree` for region-built memories | a hand transcription of R, 25 programs, 524 runs (§5.6) | any `∃ σ, R …` theorem (`RTotalStatement` proved: `rTotal`; sixHost start states: `Programs/Start.lean`), G0, G2a |
| `step1C s Q` / `Eventually step1C post s` | the 3-instruction leaf (`leaf_eventually_step1C`), direct proof | `CanonSucc` at every step of the 25 programs | through a lifting lemma (G4a), the leanVM entry (G4) |
| all jointly | — | the 25 programs (tested, transcription) | **G0** |

---

## §5.2 (reference part) Region-based memory specifications

**Region-based memory specifications** (review F-1). Round 1 claimed the 64 MiB `.bss` needs
"region-based `dmem`" without designing it. Every program needs it, not only the verifier, because
"no hashing in the kernel" rules out evaluating *any* `ExtHashMap` (XMSS's G2 `dmem` is already
about 10 KB: `xmssStackSize = 7392`, `Xmss.lean:98`, plus the return address, 192 B rodata, 2,468 B
inputs and 2 GOT slots). Compiled in `KrakenRefinement/Statement/MemSpec.lean` (STATEMENT-DRAFT):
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

---

## §5.4 (reference part) The programs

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

---

## §5.5 (reference part) SATISFIABILITY: what was run, and the results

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
  `results/summary.json` sums to 6,457/6,462, as SATISFIABILITY-2 noticed), with 0 mismatches, 0
  x86isa errors, and `ms`/`fault` clear after every step.
- The 5 extra x86isa steps are all in `flags_mix` (27 against 32). Its `rep movsb` with rcx = 5
  takes 6 x86isa steps, which agrees with the count+1 reading in §1.2 (review C-3).
- The final states meet postconditions computed independently in Python. For `keccak_f`
  (6,004 steps) the reference is a Python Keccak-f[1600].
- `checkR` is not vacuous: it reported each of 27 single-clause mutations, in every program.
- Fault injection: `swap` with its first `xor` patched to `sub` was caught at step 1. Patching
  `xor` to `add` was **not** caught, because the operands have no carries and the flags
  coincide. A single start state cannot tell similar instructions apart.

---

## §5.5 (reference part) What was hard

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

---

## §5.6 (reference part) SATISFIABILITY-2: setup and results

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

---

## §6.3 (reference part) Reviewer D's probes

**Measured so far** (reviewer D, v4.29 model, `doc/evidence/probe-D/`):

| Probe | Result |
|---|---|
| Term size of `one_byte_opcode_execute` | 381,796 nodes, depth 255 |
| Concrete step by `decide +kernel` | did not finish (> 145 s, 76 GB) |
| Same step by compiled `#eval` | 1.0 s |
| Dispatch lemma `one_byte_opcode_execute … 0x01 …` (symbolic modrm/sib/prefixes) by `simp` | 58.2 s, and needs a raised `maxRecDepth` |
| Same for `0x8B` | 54.7 s |
| `rgfi` from `regs.get?` | works, except for a residual `assert true` match (needs a lemma) |

---

## §6.4 (reference part) Milestones

The plan's milestones, with their state (§6.6 has the stage that did each).

| | Milestone | Exit criterion | State |
|---|---|---|---|
| M0 | This design; `Statement/` as draft | review clean, and the `Statement/` draft elaborates with every definition of §2.1–§3.3 present and no `sorry` in definitions; reviewers read the elaborated file (review E-6) | done (`e3f4c08`, review rounds 1–3) |
| M1 | Toolchain port, model versioning (§4.4) | build green; translator committed | done (`fc9cfe4`); the translator is pinned since round 4 stage U1 (I-3 closed) |
| M2 | `RTotalStatement`; encoder for the corpus forms; Bool checkers; lockstep checker on the compiled clauses (§5.3); gate G-enc; guards G0, G1, G2a; `n64_bit_modep` lemma (the definitions of R, `userInitVal`, `Frame`, `MemSpec` and `rDetermines` were done at M0) | G1 (non-XMSS programs) and G2a within the §5.2 budget; G1/G2b for XMSS gated on D-B | done for the leanXMSS programs: `rTotal` (D0), `Enc.enc` and G-enc (B1), checkers proved sound against `R` (lockstep); the guards were not tracked by name, and §5.1 (after the status table) lists what was proved for each hypothesis |
| M3 | Lockstep (§5.3), GT-acl2, guard G4a | GT-acl2 ≥ 10,000 cases per form; lockstep coverage minimum of §5.3 per form | lockstep run (335,127 Kraken steps, 0 failures); the §5.3 coverage minimum is met for 89 of 90 forms and 292 of 376 (form × flag class) cells, 28 reachable zero-count cells are not observed, and the KAT path is not run (`doc/evidence/lockstep3.md`, "Coverage against DESIGN §5.3"); G4a done generically (LIFT); GT-acl2 (model against ACL2 execution) has no run recorded in the repository |
| M4 | `refinement_of_stepSim` | proved against the frozen statement | proved early (`e3f4c08`), against the draft statement (no freeze happened) |
| M5 | Pilot (§6.3) | go/no-go decision | **GO** (stage M, model side; stage B2, `stepSim_pilot`) |
| — | Freeze `Statement/` (D-D) | user sign-off | not done: no freeze or sign-off is recorded in the repository. The headline statements keep their text, but `Statement/` changed for the port (`7fbd9f4`, `doc/PORT-KRAKEN-MAIN.md`) and for D-K (c) (`258d049`, `userInitVal`/`UserMode64`), and gained `RTotal.lean` (D0); §10.1 lists the kinds of change |
| M6 | Families covering leanXMSS; GT-hw | `StepSimFor S` with S ⊇ XMSS forms | done: `stepSim_xmss` (C3 + D); GT-hw run in stage HW (`doc/evidence/hw-model.md`) |
| M7 | Image loader and checks (G3), D-A obligation (G4), composition with `verify_correct` | end-to-end Claim E theorem | partly: Claim E's side conditions for `verifyHost` (ELF), the D-A obligation by the generic lift (LIFT), the composition (COMPOSE, parked); the image loader (G3) is not built |

---

## §6.6 (reference part) Execution record

| Stage | Result | Evidence |
|---|---|---|
| A | `.align` fill byte corrected (I-4); red-zone signal-clobber extension `RefinementSigFor` with `refinementSig_of_stepSim` and `refinement_of_refinementSig` proved (§3.9) | `Statement/RedZone.lean`, `Statement/Align.lean`, `issues/3-nopalign-fill/` |
| G | Program-level glue: `stepSim_of_instrSim : InstrSimFor E S → StepSimFor E S`, `instrSim_or`, the converse `stepSim_iff_instrSimProg` | `doc/evidence/glue.md` |
| B1 | Concrete encoder `Enc.enc` (`enc_length`, `enc_size_independent`); 1817 / 1819 leanXMSS instructions byte-equal to the LLVM and GNU ELFs (the 2 are I-2); gate G-enc flags #290, #291 in instructions and data words; new printer finding I-5 | `doc/evidence/encoder.md`, `doc/evidence/genc.md` |
| M (M5) | Model-side step lemmas for the pilot forms, semantic flags incl. PF, little-endian memory, `UserMode64` preservation; **GO**: worst values 1.99 CPU-s, 1.75 GB, 125 lines | `doc/evidence/pilot-model.md` |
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
| EXT-4 (2026-12-11) | Extension round 4, stages U1, F, S, P1, P2, P5, P4, P3 (integration branch `r4-int`): the model regenerated at ACL2 x86isa `7b6e9d0703` with the legacy three-byte maps, translator pinned in `vendor/translator/` (I-3 closed) and two translator bugs fixed (I-6, I-7; fixes I-200, I-201); the pinned state is Linux's CR4.OSXSAVE = 1, XCR0 = `0x2E7` (user decision; I-131 closed, new model issue I-160); 37 new cells under `RefinementFor` (P1 `push`/`pop` 6, P2 `btc [m], r` 3, P5 `adcx`/`adox` 8, P4 narrow rotates by `cl` and ymm stores 20) and 31 under `RefinementForM` (P3, memory forms of the hand-written instructions); 32 new (cell, mode) variants at address size 32 (P1 8, P4 24) and 16 cells extended to every count (P4); §1.7 residue 25 → 1 (`bswap r16`); proved CPU-feature bounds per batch and set (F); 48,679 new hardware vectors; the four headline statements byte-identical | `doc/design/EXTEND-4.md` ("Round 4 as integrated"), `test/hw/r4-*/`, `issues/140-…`, `issues/160-…`, `issues/200-…`, `issues/201-…` |

---

## §6.8 (reference part) At the end of round 1

**At the end of round 1 (2026-12-09, main `047a615`).** Stages E0-E15 and EL had landed. Proved,
with the axioms `propext`, `Classical.choice`, `Quot.sound` only (`test/headline/Axioms.lean`):
`headline_ext : RefinementFor Enc.enc S_ext`, `headline_extX : RefinementFor Enc.encX S_extX`, their
step1 forms `headline_ext_step1X : RefinementStep1XFor Enc.enc S_ext` and `headline_extX_step1X :
RefinementStep1XFor Enc.encX S_extX` (with `headline_ext_retX`), and the derivations of the original
headlines from them (`headline_of_ext`, `headline_990_of_ext`, `headline_sig_of_ext`,
`headline_step1_of_ext`, `headline_990_step1_of_ext`, `headline_ret_of_ext`,
`headline_990_ret_of_ext`, `headline_ext_of_extX`, `headline_990_of_extX`, `headline_of_extX`). Of
the 216 planned forms 208 are proved: A scalar 115 of 119, A-SSE 16 of 16, B 62 of 62, C 15 of 19.
Not proved in round 1: `bts` (4, I-8) and `vpaddd`/`mulx` with a memory source (4, budget); round 2
proved all 8 (stages S3, S5). The I-6 rotates and the I-7 ymm stores stay excluded, as planned (both
proved in round 4 stage P4 after the translator fixes, §7); I-9 needs no exclusion. The coverage
table, counted from the batch predicates, and every residue with its reason (address sizes 32 and
16, rip-relative and base-less operands, the D-P cells) are in EXTEND-ABC §5.1 ("Final coverage").
No `RefinementFor` hypothesis was added; the existing `.lean` files that changed are the root import
list, `test/headline/Axioms.lean`, `test/genc/Gen.lean` and `test/hw/RunCases.lean`.

---

## §6.8 (reference part) The round-1 plan

`doc/design/EXTEND-ABC.md` plans the extension of the proved instruction set beyond `S_xmss3a20`:
216 planned forms (A 135 including 16 legacy-SSE forms, B 62, C 19 VEX forms including `mulx`'s 4),
a chosen subset whose residue (269 further cells, mostly memory operands, plus 94 addressing-mode
variants of memory cells) is listed with reasons (its §1.7, open decision D-P). It finds that C
needs no change to `R` (the model's VEX path reads neither CR4.OSXSAVE nor XCR0; fidelity gap D-K),
and a new model defect I-7 (the model's VEX.256 store writes only 128 bits; the two ymm store forms
are excluded). It recommends excluding I-6 and I-7 statically inside `S` with no new hypothesis,
re-opening D-H for address size 32, and adding VEX through a separate encoder `Enc.encX` with two
transfer lemmas (one proved in a scratch file, one stated; D-N). `headline_ext` implies `headline`,
`headline_990` and `headline_sig` through `refinementFor_mono` and `refinementSigFor_mono`. For the
step1 form (`RefinementStep1For`, used by `headline_ret` and `compose/`), 85 of the 216 forms are
`other` under `rspKind`; a parallel classifier `rspKindX`/`StackDisciplineX` in new files (stage EL,
D-R) covers them, with `StackDiscipline p → StackDisciplineX p` proved in a scratch file so the old
step1 headlines stay derivable. Decisions D-K to D-R, as adopted, are in §8.

---

## §7 (reference part) Issues found: the full write-ups

**I-1. Kraken: control transfers are not checked for canonicity. CONFIRMED (Lean proof, model
execution, native hardware). Corrected in this revision: the RSP half is an x86isa artefact, not a
Kraken bug.** (Round 1 said "found by reading code, not exhibited"; that is superseded.) Source:
`doc/evidence/ISSUES.md`; `kraken-refinement/issues/1-noncanonical-control-transfer/` (commit
`29c11ba`), hardware probe in its `hw/` folder.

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
- *Resolution:* decision D-A. The report to Kraken asks for a check on branch targets (`ret`,
  `jmp r/m`, `call r/m`) only, not on RSP updates: I-1a is AeneasVerif/kraken#301 (a fix for
  indirect targets and `ret` is proposed in #313); I-1b is acl2/acl2#2123.

**I-2. leanVM ELF witness: instruction sizes shift after a zero-byte `.p2align`. CONFIRMED
(one sub-step inferred).** (Round 1 listed the LLVM run as not done; superseded.) Source:
`doc/evidence/ISSUES.md`; `kraken-refinement/issues/2-elf-witness-align-drift/`.
- *Confirmed by execution.* LLVM 23.1.1 (leanVM's rustc 1.99.1 pin, via rustc `global_asm!` as a
  stand-in for `clang -c`; `rust-lld`; `llvm-objdump`) and GNU 2.42 both emit **0 bytes** for the
  in-body `.p2align 4` at line 2482 (`xmss_verify`) and line 4328 (`wots_leaf`). `elf_witness.py`,
  run unmodified, prints `OK … 8 functions byte-identical` on both ELFs and writes a Host witness
  with 213 sizes for `xmss_verify`'s 214 `.instr` directives and 569 for `wots_leaf`'s 570 (counts
  from leanVM's own ingest under v4.36, `issues/2-elf-witness-align-drift/ingest/Count.lean`).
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
- *At 3a2085219b (stage ELF):* I-2 does not arise at the PR's head on the ELF
  leanVM's own recipe links: no `.align` is empty at its ELF address (`headline_990_layout`, and
  `scripts/check-layout.py` against leanVM's `elf_witness.py` layout: 0 of 6 functions drift), and
  xmss_verify (wots_leaf inlined) is `Encodable` in `verifyHost`. leanVM's witness script at that
  head has a count check that catches the I-2 pattern; a draft per-directive check is in
  `issues/2-elf-witness-align-drift/drafts/` (`doc/evidence/claimE.md` §2). D-B stays open for
  ae850bda and for any future empty align.
- *Upstream:* fixed in leanEthereum/leanVM#992 (`elf_witness.py` uses `instrByteLen`), merged into
  the branch of #990; it reaches leanVM's `main` when #990 merges.

**I-3. Reproducibility.** The translator and generated Sail are not under version control (§4.4).
*Closed by round 4 stage U1:* `vendor/translator/` pins the translator and its patch, and
`scripts/regen-model.sh` reproduces `vendor/x86isa` byte-for-byte from a clean copy (§4.4;
doc/design/EXTEND-4.md, "Stage U1 as landed").

**I-4. Kraken: `.align a, p` with a non-NOP fill byte is a no-op in Kraken, code on x86.
CONFIRMED (Lean proof on the Kraken side, `R` proved, model executed, native hardware).**
Upstream report: AeneasVerif/kraken#303. Source: `issues/3-nopalign-fill/` (README, Lean files,
`repro.sh`/`repro.out`, `gas-padding.sh`/`.out`, `hw/`).
- *What.* `Operation.nopalign (alignment : Nat) (pad : Option Nat)` prints as `.align a, p`; `pad`
  is the fill byte (this document called it a max-skip bound until this revision; §3.8 and §4.3 are
  corrected). Kraken's semantics is `next s` whatever `pad` is (fork `Semantics.lean:944`). GNU `as`
  2.42 pads with NOPs only when `pad` is absent or its low byte is 0x90, and otherwise repeats the
  byte (1222 measured cases: 1200, plus 22 for pads 0x190 and 0x100).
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
- *Resolution.* No user decision needed: such forms are excluded from every proved set, which
  admits `.nopalign` only without a fill byte (`S_nopAlign`, §3.8 "As built"; `NopAlignFill`,
  §4.3, names the excluded forms but no statement uses it), and the encoder follows `alignPad`.

**I-5. Kraken: the Intel printer prints a symbolic shift count without `OFFSET`. CONFIRMED (fork
and upstream `120924f9`).** `ToString ShiftCountExpr` in `PrintIntel.lean` prints `.imm8 v` with
plain `toString`, so `shl rbx, L` reads `L` as memory in Intel syntax. GNU as 2.42 rejects it;
LLVM MC 23.1.1 silently assembles a different instruction (APX `shl rbx, QWORD PTR [L], 1`).
Kraken's own `att2intel` produces it from valid AT&T `shlq $L, %rbx`. Small impact (the count is
8 bits); not in leanXMSS. Found by gate G-enc (`doc/evidence/genc.md`, F5). Reported as
AeneasVerif/kraken#310 (README, "Bugs found"), from the draft
`issues/4-intel-shift-count-offset/drafts/kraken-issue.md` (that folder's README still says "not
posted"); fix, one line, checked to type-check on upstream.

**I-6 (F1). x86isa model as translated to Lean: 8- and 16-bit rotates by a count above the width
shift instead of rotating. CONFIRMED (Lean, both ends of the step).**
`rotate_left_bits`/`rotate_right_bits` (`vendor/x86isa/Out/Prelude.lean:370-388`) use the unreduced
count, so `x >>> (8 - 9)` is a shift by a negative amount. `rol al, 9` (`C0 C0 09`) on `al = 0x80`:
Kraken gives `0x01`, CF = 1, as the Intel SDM specifies and as an AMD EPYC 9254 does
(`doc/evidence/hw-model.md`, `issues/6-model-narrow-rotate/`: all 436 MODEL WRONG vectors of that
run are 8/16-bit `rol`/`ror` with masked count above the width; the run's one other model-vs-CPU
difference is a page-granularity artefact); the model gives `0x00`, CF = 0
(`test/c2-aluImm/RolI8Finding.lean`). Attribution to the Sail translation rather than ACL2 x86isa is
by inspection. No form of `S_xmss` uses an 8- or 16-bit rotate, so the headline is unaffected; `rol
r8, imm8` is left out of `S_aluImm` (`doc/evidence/c2-aluImm.md`). It is a defect in the reference
model that the refinement found because Kraken disagreed. *Extension (stage E7):* `rcl`/`rcr` at 8
and 16 bits have the same defect (masked count above 9 or 17), on hardware too (`test/hw/rot816/`:
247 MODEL WRONG vectors, all at excluded counts, Kraken equal to the CPU in each). `S_rot816` admits
the four rotates at 8 and 16 bits only with a literal count whose masked value is at most the
rotation width, and no `%cl` form (decision D-L (i)); `KR/Sim/Forms/Rot816/Excluded.lean` proves
that bound exact for the model's rotation primitive. `issues/6-model-narrow-rotate/`. *Round 4
(stage P4): FIXED LOCALLY in the translator (I-200).* `rotate_left_bits`/`rotate_right_bits` now
rotate by `mod(places, width)` (TCB item P4-a, §4.4; `vendor/translator/local.patch`, reproduced by
`scripts/regen-model.sh`). The text above describes the model before the fix: the 16 exactness
lemmas of `Excluded.lean` and `model_rol8_9` were false for the fixed model and were removed;
`model_rol8_9_fixed` (`test/c2-aluImm/RolI8Finding.lean`) and the bound-free `*_all` lemmas
(`KR/Model/Forms/Rot816/SpecAll.lean`) state the fixed behaviour. The 8- and 16-bit rotates by every
`imm8` and by `%cl`, on registers and on memory, are proved (`S_rot816X` in `S_B`, `S_rmwShiftNAll`
in `S_A`); hardware: 2,624 + 2,640 vectors agree (`test/hw/r4-P4/rot/`, `rotmodes/`), and the
`rot816`, `s4` and `repro` suites now agree. The upstream issue rems-project/sail-x86-from-acl2#8
stays open; the fix text in `issues/200-translator-rotate-mod-width/` is not posted
(doc/design/EXTEND-4.md, "Stage P4 as landed").

**I-7. x86isa model as translated to Lean: the VEX.256 store `vmovups`/`vmovdqu [m256], ymm` writes
the low 128 bits and 16 zero bytes. FOUND BY READING (EXTEND-ABC §3.5); CONFIRMED ON HARDWARE at
stage E15.** `x86_operand_to_zmm_mem` stores through `wme_size … (bits_of_int operand 128)`, so the
upper half of the ymm register never reaches memory, while Kraken's `storeAvx` stores all 32 bytes.
For a state with ymm[255:128] ≠ 0 the successor memories differ, so (by reading; the Lean below
proves the store step and Kraken's bytes, not the negation of `InstrSimFor`) `InstrSimFor` is false
for these two forms. Decision D-Q (i): static exclusion, no C predicate admits a ymm store. `S_C`
admits VEX register moves, `vzeroupper`, `vpaddd`, `mulx`, and `vmovups`/`vmovdqu` loads at xmm and
ymm and stores at xmm only (`S_vexMem`, stage E15); `not_extX_ymm_store` (`KR/Ext/VexI7.lean`)
checks the exclusion against `S_extX`. `KR/Model/Forms/Vex/StoreI7.lean` proves the cause
(`store_ignores_upper`: the store step on a 256-bit value equals the step on its low 128 bits) and
its instance for the ymm values 2^200 + 5 and 5 (`i7_store_step`), and that Kraken's bytes differ
for them (`i7_kraken_bytes`). Hardware cell of EXTEND-ABC §6, run at stage E15: all 108 ymm-store
vectors of `test/hw/vex/mem/` (`run_vexmem.out`; AMD EPYC 9254; CPU, Kraken and the model executed,
the model under the trivial choice source) show CPU = Kraken = the 32-byte store and the model
writing the low 16 bytes and then 16 zero bytes. `issues/7-model-vex256-store/`. *Round 4 (stage
P4): FIXED LOCALLY in the translator (I-201).* `wme-size`'s value is forced to `bits(256)` (TCB item
P4-b, §4.4), so the VEX.256 store writes all 32 bytes (`vmov_b_mem_run_y`, `vmova_b_mem_run_y`,
`KR/Model/Forms/Vex/StoreY.lean`). `store_ignores_upper` and `i7_store_step` were false for the
fixed model and were removed (`i7_kraken_bytes` remains). The ymm stores
`vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m], ymm` are proved at address size 64 with any operand and
at 32 with a base register or none (`S_vexStoreY` in `S_C`); `not_extX_ymm_store` is narrowed to the
ymm stores still out (a memory source at every address size; a ymm source at address size 16 or 8,
or with a `rip` base at 32). Hardware: the 156 VEX.256 store vectors that complete on the CPU now
agree (`test/hw/r4-P4/ymm/`). Upstream rems-project/sail-x86-from-acl2#9 stays open; the fix text in
`issues/201-translator-wme-size-256/` is not posted.

**I-8. x86isa model as translated to Lean: `bts` (and, by the same code, `btr`/`btc`) with a
register base writes a wrong value. CONFIRMED (native hardware; cause by reading).** `x86_bts_0f_ab`
(`vendor/x86isa/Out/Bit.lean:117-199`) and `x86_bt_bts_btr_btc_0f_ba` compute the new base as
`changeSlice_int (toNatInt bitbase) bitoffset 1 1` (`Out/Prelude.lean:408-409`). That is
`set_slice_int 1 x low …`, and under lean-sail v6 (`c816ea7a`, `Sail/Common.lean:255-256`)
`set_slice_int len n lo x` took `len` as the width of the whole result. The value was therefore cut
to one bit before the update, and the result was 0 or −1 instead of `x` with bit `low` set. Under
the v6 pin, on this machine's CPU, `bts %rcx, %rax`, `bts $63, %r8` and `bts %ecx, %eax` were MODEL
WRONG, while Kraken and the CPU agreed (`test/hw/extmisc/run.out`, cases `bts64_reg`, `bts64_imm`
and `bts32_reg`). Attribution to the Sail translation rather than ACL2 x86isa is by inspection.
`bts` was excluded from the proved set until round 2 stage S3 (it was in no batch predicate;
EXTEND-ABC "Stage E4 as landed"); `bt`, which writes no register, agrees on all 5 vectors and is
proved as `S_bt` (stage E11, 19 more vectors in `test/hw/bt/`). `btr` is not a Kraken operation;
`btc` is an upstream Kraken operation. **Fixed upstream and consumed (round 2, stage S3):**
rems-project/lean-sail `aa16711` makes `set_slice_int` replace only `len` bits at `lo` (now
`vendor/lean-sail/Sail/Common.lean:246-248`); the vendored lean-sail moved to `main` `e4745c82` (the
only local change is the toolchain), after which the three vectors agree
(`test/hw/s3/rerun-extmisc.out`) and `bts` and `btc` with a 64-, 32- or 16-bit register base are
proved as `S_bts` and `S_bts16` (58 more vectors in `test/hw/s3/`, all agree;
`doc/design/EXTEND-2.md`, "Stage S3 as landed"). The other users of `changeSlice_int` (`div`/`idiv`,
paging, far `jmp`/`call`, segmentation) change meaning with it; none is in a proved set.
`issues/8-model-bts/`.

**I-9. x86isa model as translated to Lean: a misaligned `movaps`/`movdqa` with a memory operand
completes instead of raising #GP. CONFIRMED (native hardware, Kraken and the model executed; cause
by reading).** The handlers (`vendor/x86isa/Out/MoveSse.lean`) pass `inst_ac? := true` to
`x86_operand_from_modr_m_and_sib_bytes`/`x86_operand_to_xmm_mem`, which check alignment only when
`inst_ac? && alignment_checking_enabled_p ()` (the #AC check, `Out/DecodingAndSpecUtils.lean:548`,
`:592`); under `UserMode64` that is false, and no 16-byte check remains. The plan had already read
this behaviour (EXTEND-ABC §1.3 row A-14). In `test/hw/sse/mem/run_mem.out`, all 128 misaligned
`movaps`/`movdqa` loads and stores raise SIGSEGV (si_code 128, a #GP) on the CPU, Kraken's step is
`gp_unaligned`, and the model completes the access. No exclusion: Kraken's step is `False` there, so
`InstrSimFor` asks nothing, and the aligned forms are proved (EXTEND-ABC "Stage E13b as landed").
The same holds for `paddd` and `pshufd` with a memory source (stage E14: 96 misaligned vectors in
`test/hw/sse/arith/run_arith_mem.out`, the same three-way result). ACL2 x86isa itself checks
alignment only when #AC checking is enabled (ACL2 run `issues/acl2-runs/caseA.out`); filed as
acl2/acl2#2122. Round 3 stage T2 found the same behaviour in a second handler family, the VEX
aligned moves `vmovaps`/`vmovdqa` (`x86_vmovaps_vmovapd_vmovdqa_vex_a`/`_b`,
`vendor/x86isa/Out/MoveVex.lean`, `inst_ac? := true`): 84 misaligned vectors in
`test/hw/t2/vec/run.out` and 90 (with the legacy forms) at address size 32 in
`test/hw/t2/a32/run.out`, the same three-way result; no exclusion (`doc/design/EXTEND-3.md`, "Stage
T2 as landed"). `issues/9-model-sse-align/`.

**I-110. x86isa model as translated to Lean: `btc [m], r` accesses one byte where the CPU accesses
the operand-size word (round 3, stage T4). CONFIRMED (native hardware; cause by reading).**
`x86_btc_0f_bb` (`vendor/x86isa/Out/Bit.lean:285`, read at line 336, write at line 367) computes the
byte that holds the bit and loads and stores that byte; the CPU and Kraken (`.btc` with a memory
destination and a register offset) load and store the operand-size word that holds it. The bit and
CF agree; the bytes accessed differ, so a word straddling into an unmapped page faults on the CPU
and in Kraken and completes in the model (6 probes in `test/hw/t4/run.out`, evaluated in Lean in
`test/hw/t4/issues/i110.out`). Kraken fails there, so no refinement is contradicted. Round 3 left
`btc [m], r` out of every set, because a proof needs a lemma relating the two stores. Round 4 stage
P2 proved it at address size 64, widths 16, 32 and 64, with a register base (batch `S_p2BtcMR` in
`S_A`): wherever Kraken has a step every byte of its word is canonical and present, so the model
completes too, and `Model.P2.wrN_one_btc` proves the one-byte store gives the same memory as
Kraken's word store. The guard `btc_mem_reg_not_extX` (and its conjunct of `not_extX_upstream_ops`)
is narrowed to a memory offset. Still out: address size 32 (I-111), no or a `rip` base, 8 bits, a
memory offset (doc/design/EXTEND-4.md, "Stage P2 as landed"). The defect itself is unchanged, also
at ACL2 `7b6e9d0703`. ACL2 x86isa holds the one-byte access (`bit.lisp`, located on 2026-12-11; the
SDM permits it); filed as acl2/acl2#2126. `issues/110-model-btc-bitstring-width/`.

**I-111. x86isa model as translated to Lean: `btc [m], r` at address size 32 does not wrap the bit
address (round 3, stage T4). CONFIRMED (native hardware; cause by reading).** At address size 32
`x86_btc_0f_bb` (`Out/Bit.lean:332`) adds the bit offset's byte part to the address as an unbounded
integer and does not reduce it modulo 2^32; the CPU and Kraken do. In 3 probes the model faults and
the CPU and Kraken complete (`test/hw/t4/run.out`, `test/hw/t4/issues/i111.out`), so the simulation
of this form is false; it is excluded (`not_extX_upstream_ops`). ACL2 x86isa holds the defect
(`bit.lisp`, located on 2026-12-11, for all of `bt`/`bts`/`btr`/`btc`); filed as acl2/acl2#2125.
`issues/111-model-btc-addr32-wrap/`.

**I-130. Kraken vs this AMD CPU: `sha256rnds2`/`sha256msg1`/`sha256msg2` with a misaligned memory
source (round 3, stage U2). CONFIRMED (native hardware).** Kraken raises #GP (`checkAlign`, as the
SDM's Type 4 class says); the Zen 4 CPU completes (21 of 154 alignment cases). Kraken is the
stricter side, so no proved property is contradicted. The SHA memory forms are proved over `xstepM`
(round 4 stage P3) for the 16-byte-aligned operands Kraken admits (where Kraken faults its step is
`False`); the disagreement is unchanged (300 misaligned cases in `test/hw/r4-P3/run_p3.out`, CPU
completes, Kraken and the manual semantics fault). An Intel Core i7-12650H raises #GP, as Kraken
does (`test/hw/intel-probe/intel-i7-12650h.out`, 2026-12-11), so the difference is AMD-specific; not
filed. `issues/130-kraken-sha-align-amd/`.

**I-131. Hand-written semantics (`KrakenRefinement/Manual/`, round 3, stage U2): the VEX/EVEX #UD
for CR4.OSXSAVE = 0 or XCR0 not enabling the state was not modelled. FOUND BY REVIEW; CLOSED (round
4 stage S, user decision 2026-12-10).** Round 3 pinned CR4.OSXSAVE = 0 and XCR0 = 0, so the 20
VEX/EVEX cells of `S_D` were proved in states where the SDM, and a CPU, raise #UD (`osxsave_gap`,
removed). Stage S models the check in `faultM` and pins CR4.OSXSAVE = 1, XCR0 = 0x2E7 (§3.3);
`pinned_xsave_enabled` replaces `osxsave_gap`. `issues/131-manual-osxsave-xcr0/`.

**I-140. Two theorem statements of round 3 stage U2 became false when the model gained the legacy
three-byte maps (round 4, stage U1). RESOLVED IN THIS REPOSITORY.** Not a defect of the model,
Kraken or the hardware. `dispatch_three_byte_error` and `xstep_none_legacy` said that the escape
byte `0F 38`/`0F 3A` alone makes the model fail; with the three-byte dispatch translated, MOVBE (`48
0F 38 F0 03`), ADCX and ADOX execute. Both were removed and replaced by narrower true statements on
U2's six opcodes (`xstep_none_legacy3`, `three_byte_error`, `U2Op3`, `KR/Manual/Sim/Legacy.lean`,
`LegacyDispatch.lean`); `instrSimM_legacyRow` and `headline_extM` keep their statements.
ModelSmoke's `smoke3` block pins which failure each intercepted opcode reaches.
`issues/140-three-byte-maps-translated/`.

**I-160. x86isa model (ACL2 x86isa 7b6e9d0703 and its translation): no VEX/EVEX #UD for CR4.OSXSAVE
= 0 or XCR0 lacking the state (round 4, stage S). CONFIRMED (Lean, model execution); not observable
on hardware.** `chk_exc_fn` reads neither, and the VEX/EVEX dispatchers call it with the context
`":LEGACY"`; Lean: the model's exception check of these forms passes with OSXSAVE = 0 and XCR0 = 0
(`Model.XsavePin.chk_exc_legacy_run_r3`, a fact about `chk_exc_fn`, not a whole step); execution:
the model completes the step of `vmovdqu xmm0, xmm1` and 7 other VEX vector forms with OSXSAVE = 0
and XCR0 = 0 (`test/hw/r4-S/`: 8 VEX vector forms, the same state under four CR4/XCR0 values; the 5
VEX GPR forms of the same run, BMI1/BMI2 of exception Type 13, have no such #UD in the SDM, so the
model is right there). Harmless for the statements: the pin satisfies the SDM's condition. Filed as
acl2/acl2#2127 (2026-12-11). `issues/160-model-no-osxsave-ud/`.

**I-200. Translator fix for I-6 (round 4, stage P4). FIXED LOCALLY; upstream text ready, not
posted.** `translator/handwrittenSupport/prelude.sail`: `rotate_left_bits`/`rotate_right_bits`
reduce `places` modulo `width`, as ACL2's `rotate-left`/`rotate-right`
(`books/centaur/bitops/rotate.lisp`) and the SDM's `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE` do
(REGEN-2026-NOTES item 20; TCB item P4-a, §4.4). Translator commit `f174cbd` in
`vendor/translator/local.patch`. Worded as the fix for rems-project/sail-x86-from-acl2#8; not posted
(user decision: upstream reports wait). `issues/200-translator-rotate-mod-width/`.

**I-201. Translator fix for I-7 (round 4, stage P4). FIXED LOCALLY; upstream text ready, not
posted.** `translator/config_patterns.py`, `forced_argument_types`: `wme-size`'s value is
`bits(256)`, not `bits(128)`, matching x86isa's guard `(n256p val)` at `nbytes = 32`
(`machine/top-level-memory.lisp`); REGEN-2026-NOTES item 21, TCB item P4-b. Every other `wme_size`
caller writes at most 16 bytes and the same bytes as before; three pass bits above 128 that were
truncated before (MOVS, ENTER's nested-frame copy, PUSH Ev), each writing at most 8 bytes. Worded as
the fix for rems-project/sail-x86-from-acl2#9; not posted. `issues/201-translator-wme-size-256/`.

**I-300. Kraken vs this AMD CPU: a 512-bit EVEX store at address size 32 whose upper half crosses
2^32 (sweep K, 2026-12-11). CONFIRMED (native hardware, Kraken executed).** For `vmovdqu32`/`vmovups
zmm` stores with the `67` prefix and an effective address in `[2^32-32, 2^32)`, Kraken writes the 64
bytes `[EA, EA+64)` linearly and completes; Zen 4 computes the upper 32-byte half at `(EA + 32) mod
2^32` and faults in page 0 (23 vectors of `test/hw/sweep-k/`, reproducer `a32wrap.c`). No SDM text
known to us says what an access that runs past 2^32 under a 32-bit address size does; an Intel
AVX-512 CPU was not tried. No proved set contains these forms: the EVEX memory cells of `S_D` are at
address size 64. Not filed. `issues/300-kraken-a32-zmm-store-4g-wrap/`.

---

## §8 (reference part) Risks, as ranked in round 3, with their outcome

1. **Proof cost through the generated decoder.** Trigger: pilot over threshold → M5 → §6.3 layers;
   narrower S. *Outcome:* pilot GO (D-G).
2. **Model/toolchain churn invalidating proofs.** Trigger: regeneration or a Lean bump → any →
   two-layer bridge; generated dispatch modules. *Outcome:* two regenerations in round 4 (U1, P4)
   were ported with no headline statement change.
3. **D-A unresolved; the per-function canonicity invariant is unmeasured** (§2.5) → M3 → G4a.
   *Outcome:* no per-function invariant is needed, and the cost on leanVM 3a2085219b is two kept
   hypotheses (§2.5); D-A's (c) is still Kraken's.
4. **I-2 / D-B blocks G1/G2b on XMSS** (confirmed) → M2 → G1 starts on SPHINCS, G2a uses a
   synthetic Host. *Outcome:* not at 3a2085219b, where I-2 does not arise; still at ae850bda.
5. **Slice too small for the corpus.** CORPUS shows the signatures fully covered at mnemonic
   level, the verifier at 99.9%. The check is mnemonic-level only, so form gaps may remain →
   M2 → form-level census (stage C1). The verifier needs Kraken additions.
5a. **Lockstep evidence is concrete and limited** (§5.6 limits: lower half, DF = 0, few SSE/string
   forms, GNU bytes, callees but not the top functions) → M3 → coverage counts per form, top
   functions, hardware/SDE.
5b. **Model stronger than hardware on feature-gated and alignment behaviour** (TZCNT vs BSF; no
   #GP for unaligned `movaps` at AC = 0) → M3/M6 → §3.8 exclusions, GT-hw with unaligned operands;
   for the extension sets, a stated CPU-feature and `bsr` zero-source assumption instead of an
   exclusion (§3.8, §4.4, §10.3).
6. **Kernel cost of per-binary checks** → M2 → Bool checkers, prefix sums (§5.2).
7. **Encoder must reproduce LLVM MC's choices** → M2 → hints, G-enc.
8. **Lockstep false alarms** → M3 → the search walker (§5.3).
9. **`ExtDHashMap` dependent `get?` reasoning, `assert`/`Unreachable` residues** → M5 →
   `@[x86_simp]` lemmas.
10. **`Frame` proof cost for `rep` and store footprints** → M5/M6.
11. **Shared bugs, hand-written layer** → M3/M6 → GT-acl2, GT-hw, re-check entry condition.
12. **Pin drift** (a personal branch; leanVM bumps its fork) → any → pin, re-check on bump.
13. **Reproducibility (I-3)** → before freeze → §4.4. *Outcome:* closed in round 4 stage U1.
14. **Decoder look-ahead** → M3 → lockstep σ loads only R's bytes.
15. **No effort estimate yet** → after M5. *Outcome:* the pilot's per-form cost (§6.3, D-G).

---

## §8.1 (reference part) Decision log

| When | Change | Now in |
|---|---|---|
| rounds 1–3 of the design review | rows D-A to D-J posed and revised; D-A's recommendation moved from (c) to (a) and its cost argument withdrawn; D-H and D-I added | §2.5, this table, `doc/DEFENCE.md` |
| 2026-12-07 | pilot **GO** under D-G's thresholds; `step_sim` proved for `S_xmss` | §6.4, §6.6 |
| 2026-12-08 | stage LIFT: the generic lift replaces the per-function invariant of D-A's cost estimate; stage COMPOSE measures the cost on leanVM's proofs | §2.5, D-A |
| 2026-12-08 | extension brief: D-K to D-R posed and adopted, D-H re-opened and included | this table, §6.8, EXTEND-ABC §7 |
| 2026-12-09 | D-I reversed: target moved to upstream Kraken; `compose/` parked | §6.2, `doc/PORT-KRAKEN-MAIN.md` |
| 2026-12-09 | round 2 stage S1: a CPU-feature assumption for the extension sets instead of excluding feature-dependent forms | §3.8, §10.3 |
| 2026-12-09 | round 2 stage S3: lean-sail moved to `main` `e4745c82`, consuming the I-8 fix | §7 I-8 |
| 2026-12-10 | round 3 stage U2: hand-written SDM semantics and `xstepM`; D-K (a) extended to it | §10.4 |
| 2026-12-10 | round 3: `bsr r32` with a zero source becomes a named idealisation | §3.8 |
| 2026-12-10 | round 4 stage U1: model regenerated at ACL2 master with the three-byte maps; translator pinned (I-3 closed) | §4.4, §10.5 |
| 2026-12-10 | round 4 stage S: D-K (c) by user decision | §3.3, D-K |
| 2026-12-10 | round 4 stage P4: I-6 and I-7 fixed in the pinned translator, superseding D-L (i) and D-Q (i) | §4.4, §7, §10.5 |
| 2026-12-11 | round 4 integrated; stage F's feature bounds proved | §3.8, §10.3 |
| 2026-12-11 | Intel probe run (i7-12650H): `bsr r32` zero source as on AMD; I-130 AMD-only | §3.8, §7 I-130 |
| 2026-12-11 | upstream reports: I-110, I-111 and I-160 filed; the I-200 and I-201 texts not posted | §7, README "Bugs found" |

---

## §9 (reference part) Glossary

- **app-view**: x86isa without paging; key = low 48 bits of the linear address.
- **Canonical**: bits 63..47 equal.
- **CanonSucc / step1C**: the canonical-successor condition (D-A (a), §2.5).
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
- **GT-acl2 / GT-hw**: model vs ACL2 / model vs hardware differential test gates (§4.4; round 1
  named them T1/T2).
- **UserMode64 / userInit**: the pinned user-mode configuration (§3.3).
- **cell**: one operation × width × operand kind, as EXTEND-ABC §1.7 counts them; a (cell, mode)
  variant adds the addressing mode of a memory operand.
- **S_ext / S_extX / S_extM, `xstepM`**: the extension sets and the model step with hand-written
  semantics (§10).
