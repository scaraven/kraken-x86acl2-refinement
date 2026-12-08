import KrakenRefinement.Check.Map
import KrakenRefinement.Check.Clauses
import KrakenRefinement.Check.Leaves
import KrakenRefinement.Check.Step

/-!
# Checkers for the lockstep harness (DESIGN §5.3)

Bool checkers that decide the compiled clauses of `R`, `Frame`, `SameDom` and `Encodable` on
concrete states, a leaf search over Kraken's `Effects` trees, each with a soundness lemma, and
`stepSim_at_of_checks`, which turns one passing lockstep step into an instance of `StepSimFor`'s
conclusion. Used by `test/lockstep3/` (`doc/evidence/lockstep3.md`).
-/
