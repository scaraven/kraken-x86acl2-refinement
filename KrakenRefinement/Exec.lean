import KrakenRefinement.Exec.Mirror
import KrakenRefinement.Exec.Tree
import KrakenRefinement.Exec.Param
import KrakenRefinement.Exec.Handle
import KrakenRefinement.Exec.Straightline
import KrakenRefinement.Exec.Eval
import KrakenRefinement.Exec.Determinism
import KrakenRefinement.Exec.SizeBound
import KrakenRefinement.Exec.FakeLayout
import KrakenRefinement.Exec.Witness

/-!
# Kraken's executable interpreters and `step1`

Total mirrors of `Executable.eval` and the fuzz runner's `evalEffects`, and the proof that their
results are `step1` outcomes (`evalT_ok`, `evalT_error`, `fuzzStep_leaf`, `fuzzStep_unique`); see
`doc/evidence/exec-link.md`.
-/
