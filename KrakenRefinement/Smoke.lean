import KrakenRefinement.Imports

/-!
Type-checking smoke test: one proposition that mentions both Kraken's `step1`/`Eventually`
and the x86isa model's `x86_fetch_decode_execute`, with the model's choice source
universally quantified.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Smoke

/-- One x86isa step from `σ` succeeds, for the choice source `cs`. -/
def modelStepOk (cs : ChoiceSource) (σ : SequentialState RegisterType cs) : Prop :=
  letI : SailChoice := ⟨cs⟩
  ∃ σ', (x86_fetch_decode_execute ()).run σ = .ok () σ'

/-- A statement mentioning both semantics: if Kraken proves `post` from `s`, then for every
choice source and model state the model step succeeds. (Not claimed true; it only has to
type-check.) -/
def bothMentioned (e : Executable) (gotSlot : Label → Option Int64) (post : MachineState → Prop)
    (s : MachineState) : Prop :=
  Eventually (step1 e gotSlot) post s →
    ∀ (cs : ChoiceSource) (σ : SequentialState RegisterType cs), modelStepOk cs σ

example : True := by
  have := @step1
  have := @Eventually
  have := @x86_fetch_decode_execute
  have := @bothMentioned
  trivial

/-- Instantiating the generic model at Sail's `trivialChoiceSource` gives the original model
(undefined values read as 0/false/""). -/
example : (⟨trivialChoiceSource⟩ : SailChoice).src = trivialChoiceSource := rfl

end KrakenRefinement.Smoke
