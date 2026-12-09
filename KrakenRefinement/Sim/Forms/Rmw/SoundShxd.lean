import KrakenRefinement.Sim.Forms.RmwShxd
import KrakenRefinement.Sim.Forms.Rmw.ClassifyShxd

/-!
# Stage S4b (read-modify-write): soundness of `rmwShxdB`

`rmwShxdB_sound`: an instruction `rmwShxdB` accepts is in `S_rmwShxd`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwShxdB_sound {i : Instr} (h : rmwShxdB i = true) : S_rmwShxd i := by
  unfold rmwShxdB at h
  split at h <;>
    first
    | exact ⟨(true, false), _, _, _, _, _, rfl⟩ | exact ⟨(false, false), _, _, _, _, _, rfl⟩
    | exact ⟨(true, true), _, _, _, _, _, rfl⟩ | exact ⟨(false, true), _, _, _, _, _, rfl⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
