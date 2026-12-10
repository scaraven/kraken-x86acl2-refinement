import KrakenRefinement.HeadlineExtX
import KrakenRefinement.Manual.Statement

/-!
# Stage U2: the headline over the step with manual semantics

`headline_extX_M` is `headline_extX` (`HeadlineExtX.lean`) restated over `runNM`, the run of the
model extended with the hand-written SDM semantics (`Manual/`): every `S_extX` program, laid out
with `Enc.encX`, refines the extended model. It follows from `headline_extX` because a successful
model step is an `xstepM` step (`runNM_of_runN`). No instruction with manual semantics is in
`S_extX`; the per-form simulations for those (`InstrSimForM` against `xstepM`) are not landed
(doc/design/EXTEND-3.md, "Stage U2 as landed").
-/

open KrakenRefinement.Ext

namespace KrakenRefinement

/-- `headline_extX` over the model with manual semantics. -/
theorem headline_extX_M : RefinementForM Enc.encX S_extX :=
  refinementForM_of_refinementFor headline_extX

end KrakenRefinement
