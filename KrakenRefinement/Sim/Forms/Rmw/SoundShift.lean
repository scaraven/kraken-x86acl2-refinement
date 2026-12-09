import KrakenRefinement.Sim.Forms.RmwShift
import KrakenRefinement.Sim.Forms.Rmw.ClassifyShift

/-!
# Stage S4 (read-modify-write): soundness of `rmwShiftB`

`rmwShiftB_sound`: an instruction `rmwShiftB` accepts is in `S_rmwShift`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwShiftB_sound {i : Instr} (h : rmwShiftB i = true) : S_rmwShift i := by
  unfold rmwShiftB at h
  split at h <;>
    first
    | exact ⟨(.rol, false), _, _, _, _, rfl⟩ | exact ⟨(.ror, false), _, _, _, _, rfl⟩
    | exact ⟨(.rcl, false), _, _, _, _, rfl⟩ | exact ⟨(.rcr, false), _, _, _, _, rfl⟩
    | exact ⟨(.shl, false), _, _, _, _, rfl⟩ | exact ⟨(.shr, false), _, _, _, _, rfl⟩
    | exact ⟨(.sar, false), _, _, _, _, rfl⟩
    | exact ⟨(.rol, true), _, _, _, _, rfl⟩ | exact ⟨(.ror, true), _, _, _, _, rfl⟩
    | exact ⟨(.rcl, true), _, _, _, _, rfl⟩ | exact ⟨(.rcr, true), _, _, _, _, rfl⟩
    | exact ⟨(.shl, true), _, _, _, _, rfl⟩ | exact ⟨(.shr, true), _, _, _, _, rfl⟩
    | exact ⟨(.sar, true), _, _, _, _, rfl⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
