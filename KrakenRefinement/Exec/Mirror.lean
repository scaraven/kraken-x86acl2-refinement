module

public import Kraken.X64.Semantics

/-!
# Total mirrors of Kraken's executable interpreters

`Executable.eval` (with its local `handleEffects`; fork `Kraken/X64/Semantics.lean:1098-1121`)
and the fuzz runner's `evalEffects` (`KrakenRunnerX64.lean:104-108`) are `partial def`s, so Lean
cannot unfold them. This module copies them as total functions, as close to verbatim as
possible:

* `handleEffectsT ρ k` is `Executable.eval.handleEffects` with the `undefined` resolution taken
  from a resolver `ρ` and the `.done` continuation (`eval e s until_ labels`) taken as `k`. It is
  structural on `Effects`. `hashResolver s` is the resolver `eval` uses: `t.from_hash (hash s.1.regs)`,
  where `s` is the state at which the current `eval` call started (the block start), not the
  state at the `undefined` node.
* `evalT fuel` is `Executable.eval` with one unit of fuel spent per call, and the error
  `outOfFuel` when it runs out. The `until_` test sits exactly where `eval` has it: at the start of
  each call, that is at block boundaries reached through `handleEffects`'s `.done` case.
* `evalEffectsT` is `evalEffects`, verbatim, now structural on `Effects`.

The mirrors are tested against the originals (`test/exec-diff/`), not proved equal to them;
`doc/evidence/exec-link.md` gives the line-by-line correspondence.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
@[expose] public section

namespace KrakenRefinement.Exec

/-- A resolution of Kraken's `undefined` effect: one value for every `NondetSupportingType`. -/
abbrev Resolver := ∀ (α : Type) [NondetSupportingType α], α

/-- The resolver of `Executable.eval` at block start `s`: `t.from_hash (hash s.1.regs)`. -/
def hashResolver (s : MachineState) : Resolver :=
  fun _ [t : NondetSupportingType _] => t.from_hash (hash s.1.regs)

/-- Mirror of `Executable.eval.handleEffects`, with resolver `ρ` and `.done` continuation `k`. -/
def handleEffectsT (ρ : Resolver) (k : MachineState → Except String MachineState) :
    Effects → Except String MachineState
  | .done s => k s
  | .unimplemented msg => .error msg
  | .gp_unaligned addr w => .error s!"#GP: Memory op at {repr addr} did not have mandatory alignment of {w}"
  | .require_read_access _ ok => handleEffectsT ρ k (ok ())
  | .require_write_access _ ok => handleEffectsT ρ k (ok ())
  | .require_exec_access _ ok => handleEffectsT ρ k (ok ())
  | .nonmem_load _ addr _ _ => .error s!"Load at unmapped address {repr addr}"
  | .nonmem_store _ addr _ _ => .error s!"Store at unmapped address {repr addr}"
  | @Effects.undefined α t cont => handleEffectsT ρ k (cont (@ρ α t))

/-- The error `evalT` returns when its fuel runs out (where `Executable.eval` would recurse on). -/
def outOfFuel : String := "evalT: out of fuel"

/-- The GOT-slot function `Executable.eval` installs when called without labels. -/
def panicSlots : Label → Int64 := fun name => panic! s!"unresolved GOT slot: {name}"

/-- Mirror of `Executable.eval` with fuel: one unit per call. -/
def evalT : Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) →
    (labels : Option Labels) → Except String MachineState
  | 0, _, _, _, _ => .error outOfFuel
  | fuel + 1, e, s, until_, labels =>
  match labels with
  | some labels' =>
    if until_ s then .ok s else
    handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels)
      (Executable.straightline e s .done labels')
  | none =>
    if e.program.any (fun d => match d.directive with
      | .instr i => i.hasSlot
      | .word _ e => e.hasSlot
      | _ => false) then .error "No GOT slot address mapping supplied" else
    evalT fuel e s until_ (some (e.labels panicSlots))

/-- Mirror of `evalEffects` (`KrakenRunnerX64.lean`): runs `Effects` to completion, resolving every
`undefined` with `h`, and reports whether any `undefined` was met. -/
def evalEffectsT (h : UInt64) (sawUndef : Bool) : Effects → Option (MachineData × Bool)
  | .done st => some (st.data, sawUndef)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok => evalEffectsT h sawUndef (ok ())
  | @Effects.undefined _ t cont => evalEffectsT h true (cont (t.from_hash h))
  | _ => none

end KrakenRefinement.Exec
