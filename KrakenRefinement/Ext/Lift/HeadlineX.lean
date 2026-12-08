import KrakenRefinement.Ext.Lift.Headline
import KrakenRefinement.HeadlineExtX

/-!
# The step1 route over the extended discipline, under `Enc.encX` (stage E10)

`headline_extX_step1X` is `headline_ext_step1X` (`Ext/Lift/Headline.lean`) for `S_extX` and the
extended encoder `Enc.encX`, from `headline_extX` through `refinementStep1X_of_refinement`. The
vector instructions are straight-line (`avxKeep`, `Ext/Lift/Kinds.lean`), so the discipline needs
nothing new for them.
-/

namespace KrakenRefinement

open KrakenRefinement.Ext

/-- `headline_extX` from Kraken's plain `step1`, for programs under `StackDisciplineX`. -/
theorem headline_extX_step1X : RefinementStep1XFor Enc.encX S_extX :=
  refinementStep1X_of_refinement headline_extX

end KrakenRefinement
