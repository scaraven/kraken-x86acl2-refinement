import KrakenRefinement.Sim.Forms.VexStoreY
import KrakenRefinement.Sim.Forms.VexStoreY.Classify

/-!
# Stage P4 (round 4): soundness of the classifier of `S_vexStoreY`

`vexStoreYB_sound`: an instruction `vexStoreYB` accepts is in `S_vexStoreY`.
-/

namespace KrakenRefinement.Sim.VexStoreY.Classify

theorem vexStoreYB_sound {i : Instr} (h : vexStoreYB i = true) : S_vexStoreY i := by
  unfold vexStoreYB at h
  split at h <;>
    first
    | exact .inl ⟨_, _, .inl rfl⟩
    | exact .inl ⟨_, _, .inr rfl⟩
    | exact .inr (.inl ⟨_, _, .inl rfl⟩)
    | exact .inr (.inl ⟨_, _, .inr rfl⟩)
    | exact .inr (.inr (.inl ⟨_, none, _, _, .inl rfl⟩))
    | exact .inr (.inr (.inl ⟨_, some _, _, _, .inl rfl⟩))
    | exact .inr (.inr (.inl ⟨_, none, _, _, .inr rfl⟩))
    | exact .inr (.inr (.inl ⟨_, some _, _, _, .inr rfl⟩))
    | exact .inr (.inr (.inr ⟨_, none, _, _, .inl rfl⟩))
    | exact .inr (.inr (.inr ⟨_, some _, _, _, .inl rfl⟩))
    | exact .inr (.inr (.inr ⟨_, none, _, _, .inr rfl⟩))
    | exact .inr (.inr (.inr ⟨_, some _, _, _, .inr rfl⟩))
    | cases h

end KrakenRefinement.Sim.VexStoreY.Classify
