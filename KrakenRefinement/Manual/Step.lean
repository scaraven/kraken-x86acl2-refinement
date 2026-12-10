import KrakenRefinement.Statement.Defs
import KrakenRefinement.Manual.Exec
import KrakenRefinement.Manual.ExecMem

/-!
# Stage U2: the step with manual semantics, `xstepM`

`xstepM σ` is the model's step `xstep σ` whenever that succeeds. When the model fails (it has no
semantics for any intercepted pattern: its decoder ends in `x86_model_error`), and the bytes at
`rip` form an intercepted pattern (`Manual/Decode.lean`) in 64-bit mode with the application
view, the step is the manual handler `execM` (`Manual/Exec.lean`). Stage P3 adds the memory
forms of the same operations: where `interceptM` finds no register form, `interceptMemM` decodes
a memory form (`Manual/DecodeMem.lean`) and the step is `execMemM` (`Manual/ExecMem.lean`).
Otherwise it is `xstep σ`.

* `xstepM_of_not_intercepted`: on states whose bytes are intercepted by neither `interceptM` nor
  `interceptMemM`, `xstepM = xstep`;
* `xstepM_of_xstep`: a successful model step is an `xstepM` step (the manual semantics never
  overrides the model), hence `runNM_of_runN`.

The instruction bytes are read as the model's fetch reads them in the application view: byte `j`
at the key `memKey (rip + j)`, and only at canonical addresses (`codeByteM`); the address one
past the last byte must be canonical too, as for the model, whose `add_to_iptr` faults otherwise.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Manual

variable [SailChoice]

/-- Instruction byte `j` of the instruction at `pc`: present in the model's memory at a canonical
address. -/
def codeByteM (σ : XState) (pc : BitVec 64) (j : Nat) : Option (BitVec 8) :=
  if Canonical (pc + BitVec.ofNat 64 j) then σ.mem[memKey (pc + BitVec.ofNat 64 j)]? else none

/-- The model runs in 64-bit mode in `σ`. -/
def mode64 (σ : XState) : Bool :=
  match (x86_operation_mode ()).run σ with
  | .ok .Mode_64bit _ => true
  | _ => false

/-- The intercepted instruction at `rip`, with its start address, if any: the application view,
64-bit mode, the bytes an intercepted pattern of at most 15 bytes, and the address after it
canonical. -/
def interceptM (σ : XState) : Option (BitVec 64 × MDec) :=
  match σ.regs.get? .app_view, σ.regs.get? .rip with
  | some true, some pc =>
    if mode64 σ then
      match decodeM (codeByteM σ pc) with
      | some d => if d.len ≤ 15 ∧ Canonical (pc + BitVec.ofNat 64 d.len) then some (pc, d) else none
      | none => none
    else none
  | _, _ => none

/-- The intercepted memory form at `rip`, with its start address, if any: the application view,
64-bit mode, and the bytes up to ModRM and SIB a memory pattern of `decodeMemM`. The length and
the canonical next `rip` are checked by `execMemM`, which reads the displacement. -/
def interceptMemM (σ : XState) : Option (BitVec 64 × MemDec) :=
  match σ.regs.get? .app_view, σ.regs.get? .rip with
  | some true, some pc =>
    if mode64 σ then
      match decodeMemM (codeByteM σ pc) with
      | some m => some (pc, m)
      | none => none
    else none
  | _, _ => none

/-- The manual step: `execM` on the intercepted register form, else `execMemM` on the intercepted
memory form. -/
def manualStep (σ : XState) : Option XState :=
  match interceptM σ with
  | some (pc, d) =>
    match (execM pc d).run σ with
    | .ok () σ' => some σ'
    | .error _ _ => none
  | none =>
    match interceptMemM σ with
    | some (pc, m) =>
      match (execMemM pc m).run σ with
      | .ok () σ' => some σ'
      | .error _ _ => none
    | none => none

/-- One step with manual semantics: the model's step if it succeeds, else the manual handler on
an intercepted instruction. -/
def xstepM (σ : XState) : Option XState :=
  match xstep σ with
  | some σ' => some σ'
  | none => manualStep σ

/-- `n` successful `xstepM` steps. -/
def runNM : Nat → XState → Option XState
  | 0, σ => some σ
  | n + 1, σ => (xstepM σ).bind (runNM n)

/-- On a state whose bytes are not intercepted, `xstepM` is the model's step. -/
theorem xstepM_of_not_intercepted {σ : XState} (h : interceptM σ = none)
    (hm : interceptMemM σ = none) : xstepM σ = xstep σ := by
  unfold xstepM manualStep
  cases xstep σ <;> simp [h, hm]

/-- A successful model step is an `xstepM` step. -/
theorem xstepM_of_xstep {σ σ' : XState} (h : xstep σ = some σ') : xstepM σ = some σ' := by
  simp [xstepM, h]

/-- Every successful model run is a successful `runNM` run. -/
theorem runNM_of_runN : ∀ {n : Nat} {σ σ' : XState}, runN n σ = some σ' → runNM n σ = some σ'
  | 0, _, _, h => h
  | n + 1, σ, σ', h => by
    simp only [runN] at h
    cases hx : xstep σ with
    | none => simp [hx] at h
    | some τ =>
      simp only [hx, Option.bind_some] at h
      simp only [runNM, xstepM_of_xstep hx, Option.bind_some]
      exact runNM_of_runN h

/-- Where the model fails, `xstepM` is the manual step. -/
theorem xstepM_of_xstep_none {σ : XState} (h : xstep σ = none) : xstepM σ = manualStep σ := by
  simp [xstepM, h]

theorem runNM_one {σ σ' : XState} (h : xstepM σ = some σ') : runNM 1 σ = some σ' := by
  simp [runNM, h]

theorem runNM_trans {m n : Nat} {σ σ₁ σ₂ : XState} (h₁ : runNM m σ = some σ₁)
    (h₂ : runNM n σ₁ = some σ₂) : runNM (m + n) σ = some σ₂ := by
  induction m generalizing σ with
  | zero => cases h₁; simpa using h₂
  | succ m ih =>
    rw [Nat.succ_add, runNM]
    rw [runNM] at h₁
    cases hx : xstepM σ with
    | none => simp [hx] at h₁
    | some σ' => simp only [hx, Option.bind_some] at h₁ ⊢; exact ih h₁

end KrakenRefinement.Manual
