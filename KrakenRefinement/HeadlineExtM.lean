import KrakenRefinement.HeadlineExtX
import KrakenRefinement.Manual.Statement
import KrakenRefinement.Manual.SetD

/-!
# Stage U2: the headline over the step with manual semantics

`headline_extX_M` is `headline_extX` (`HeadlineExtX.lean`) restated over `runNM`, the run of the
model extended with the hand-written SDM semantics (`Manual/`): every `S_extX` program, laid out
with `Enc.encX`, refines the extended model. It follows from `headline_extX` because a successful
model step is an `xstepM` step (`runNM_of_runN`). No instruction with manual semantics is in
`S_extX`; the per-form simulations for those (`InstrSimForM` against `xstepM`) are not landed
(doc/design/EXTEND-3.md, "Stage U2 as landed").

`headline_extM` is the refinement theorem over `S_extM := S_extX ∨ S_D` (`Manual/SetD.lean`):
the `S_extX` forms through `headline_extX` and `instrSimM_of_instrSim`, and the forms of `S_D`,
which only the manual semantics covers, through their simulations over `xstepM`.
`headline_extX_M_of_extM` recovers `headline_extX_M` from it.
-/

open KrakenRefinement.Ext KrakenRefinement.Manual

namespace KrakenRefinement

/-- `headline_extX` over the model with manual semantics. -/
theorem headline_extX_M : RefinementForM Enc.encX S_extX :=
  refinementForM_of_refinementFor headline_extX

/-- Every `S_extM` form is simulated over `xstepM`. -/
theorem instrSimM_extM : InstrSimForM Enc.encX S_extM :=
  instrSimM_or (instrSimM_of_instrSim instrSim_extX) instrSimM_D

/-- Kraken's semantics refines the x86isa model extended with the hand-written SDM semantics on
every program over `S_extM`, laid out with `Enc.encX`. -/
theorem headline_extM : RefinementForM Enc.encX S_extM :=
  refinementM_of_stepSimM Enc.encX S_extM (stepSimM_of_instrSimM instrSimM_extM)

/-- `headline_extX_M`'s statement, from `headline_extM`. -/
theorem headline_extX_M_of_extM : RefinementForM Enc.encX S_extX :=
  refinementForM_mono extX_le_extM headline_extM

end KrakenRefinement
