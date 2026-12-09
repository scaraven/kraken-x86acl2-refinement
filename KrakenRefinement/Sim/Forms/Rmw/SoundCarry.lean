import KrakenRefinement.Sim.Forms.RmwCarry
import KrakenRefinement.Sim.Forms.Rmw.ClassifyCarry

/-!
# Stage S4 (read-modify-write): soundness of `rmwCarryB`

`rmwCarryB_sound`: an instruction `rmwCarryB` accepts is in `S_rmwCarry`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwCarryB_sound {i : Instr} (h : rmwCarryB i = true) : S_rmwCarry i := by
  unfold rmwCarryB at h
  split at h <;>
    first
    | exact ⟨(.adc, _), .inl ⟨_, _, _, _, rfl⟩⟩ | exact ⟨(.sbb, _), .inl ⟨_, _, _, _, rfl⟩⟩
    | exact ⟨(.adc, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.sbb, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.adc, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.sbb, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
