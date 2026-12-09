import KrakenRefinement.Statement.Main
import KrakenRefinement.Check.Clauses
import KrakenRefinement.Check.Leaves

/-!
# One lockstep step decides an instance of `StepSimFor`'s conclusion

For a concrete Kraken state `s` and model state `σ`, the harness finds a leaf `s'` of Kraken's
step tree (`findLeaf`), runs the model `n` steps (`runN n σ = some σ'`), and evaluates the
checkers of `Check/Clauses.lean`. `stepSim_at_of_checks` shows that when all of them return
`true`, the conclusion of `StepSimFor` holds at `(s, σ)` for every postcondition `Q` that `step1C`
guarantees: the checked step is an instance of the statement, decided against the compiled
definitions. `findLeaf`'s predicate `p` is arbitrary (the harness uses the R checker itself and a
cheap prefilter); only the returned state is used.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Check

open KrakenRefinement.Exec

/-- `step1` under `Host` is `Effects.All` of the tree `Executable.step` builds with `Host`'s labels. -/
theorem step1_eq_all [Host] (s : MachineState) (P : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s P = (Executable.step Host.exe s .done inferInstance).All P := rfl

/-- A found leaf satisfies every postcondition `step1C` guarantees, and `CanonSucc`. -/
theorem post_of_findLeaf [Host] {ws : List Nat} {p : MachineState → Bool} {s s' : MachineState}
    (hleaf : findLeaf ws p (Executable.step Host.exe s .done inferInstance) = some s')
    {Q : MachineState → Prop} (hstep : step1C s Q) : Q s' ∧ CanonSucc s' :=
  (findLeaf_sound hleaf).1.post hstep

/-- A reachable failure under the candidate values makes `step1C` false at `s`. -/
theorem not_step1C_of_anyFail [Host] {ws : List Nat} {s : MachineState}
    (h : anyFail ws (Executable.step Host.exe s .done inferInstance) = true) (Q : MachineState → Prop) :
    ¬ step1C s Q :=
  (fails_of_anyFail h).not_all _

/-- **A passing lockstep step is an instance of `StepSimFor`'s conclusion.** -/
theorem stepSim_at_of_checks [Host] [SailChoice] (E : Encoder) (hints : Nat → E.Hint)
    {L : List (BitVec 64)} {ws : List Nat} {p : MachineState → Bool} {s s' : MachineState}
    {σ σ' : XState} {n : Nat}
    (hleaf : findLeaf ws p (Executable.step Host.exe s .done inferInstance) = some s')
    (hrun : runN n σ = some σ')
    (hR : checkR (codeList E hints) L s' σ' = true)
    (hF : frameB L s σ σ' = true) (hD : sameDomB L s s' = true)
    (Q : MachineState → Prop) (hstep : step1C s Q) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  ⟨n, σ', s', hrun, (post_of_findLeaf hleaf hstep).1, r_of_checkR E hints hR, frame_of hF,
    sameDom_of hD⟩

end KrakenRefinement.Check
