import KrakenRefinement.Sim.Forms.Rmw
import KrakenRefinement.Sim.Forms.Rmw.Classify

/-!
# Stage S4 (read-modify-write): soundness of the classifier

`rmwAluB_sound`: an instruction `rmwAluB` accepts is in `S_rmwAlu`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Narrow

theorem rmwAluB_sound {i : Instr} (h : rmwAluB i = true) : S_rmwAlu i := by
  unfold rmwAluB at h
  split at h <;>
    first
    | exact ⟨(.add, _), .inl ⟨_, _, _, _, rfl⟩⟩ | exact ⟨(.or, _), .inl ⟨_, _, _, _, rfl⟩⟩
    | exact ⟨(.and, _), .inl ⟨_, _, _, _, rfl⟩⟩ | exact ⟨(.sub, _), .inl ⟨_, _, _, _, rfl⟩⟩
    | exact ⟨(.xor, _), .inl ⟨_, _, _, _, rfl⟩⟩ | exact ⟨(.cmp, _), .inl ⟨_, _, _, _, rfl⟩⟩
    | exact ⟨(.test, _), .inl ⟨_, _, _, _, rfl⟩⟩
    | exact ⟨(.add, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.or, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.sub, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.cmp, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.add, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.or, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.sub, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.cmp, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
