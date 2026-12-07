import KrakenRefinement.Statement
open Kraken X64 Sail Sail.ConcurrencyInterfaceV1 Out
namespace KrakenRefinement
set_option autoImplicit false
/-- Weaker hypothesis: the invariant only has to be re-established while `post` does not hold. -/
theorem eventually_step1C_of_inv_until [Host] (Inv : MachineState → Prop)
    {post : MachineState → Prop}
    (hinv : ∀ s Q, Inv s → ¬ post s → step1 Host.exe s Q →
      step1 Host.exe s (fun s' => Inv s' ∧ CanonSucc s'))
    {s : MachineState}
    (hev : Eventually (step1 Host.exe) post s) (hs : Inv s) :
    Eventually step1C post s := by
  induction hev with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    by_cases hp : post s
    · exact .done s hp
    · refine .step s (fun s' => mid s' ∧ Inv s') ?_ (fun s' h => ih s' h.1 h.2)
      exact Effects.all_imp (fun x h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) _
        (Effects.all_and _ hstep (hinv s mid hs hp hstep))
#print axioms eventually_step1C_of_inv_until
end KrakenRefinement
