import KrakenRefinement.Sim.Forms.MemSrc
import KrakenRefinement.Sim.Forms.MemSrc.Classify

/-!
# Stage S5 (`MemSrc`): soundness of the classifier

`memSrcB_sound`: an instruction `memSrcB` accepts is in `S_memSrc`.
-/

namespace KrakenRefinement.Sim.MemSrc.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, _, _, rfl⟩ | exact ⟨_, _, _, _, _, rfl⟩
    | exact ⟨_, _, _, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem memSrcB_sound {i : Instr} (h : memSrcB i = true) : S_memSrc i := by
  simp only [memSrcB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (by classify_sound movsx8M32B h)
  · exact .inr (.inl (by classify_sound movsx16M32B h))
  · exact .inr (.inr (.inl (by classify_sound movzx8M64B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound movzx16M64B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound cmovM64B h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by classify_sound cmovM32B h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound mulM64B h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound mulM32B h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound imul1M64B h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound imul1M32B h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound imulRM64B h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound imulRM32B h))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound imulRMI64B h)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (by classify_sound imulRMI32B h)))))))))))))

end KrakenRefinement.Sim.MemSrc.Classify
