import KrakenRefinement.Sim.Forms.RmwUnary
import KrakenRefinement.Sim.Forms.Rmw.ClassifyUnary

/-!
# Stage S4 (read-modify-write): soundness of `rmwUnaryB`

`rmwUnaryB_sound`: an instruction `rmwUnaryB` accepts is in `S_rmwUnary`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwUnaryB_sound {i : Instr} (h : rmwUnaryB i = true) : S_rmwUnary i := by
  unfold rmwUnaryB at h
  split at h <;>
    first
    | exact ⟨(.inc, _), _, _, _, rfl⟩ | exact ⟨(.dec, _), _, _, _, rfl⟩
    | exact ⟨(.not, _), _, _, _, rfl⟩ | exact ⟨(.neg, _), _, _, _, rfl⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
