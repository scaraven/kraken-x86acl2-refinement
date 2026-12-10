import KrakenRefinement.Sim.Forms.RmwAny
import KrakenRefinement.Sim.Forms.RmwAny.Classify

/-!
# Stage T5: soundness of `rmwAnyB`

`rmwAnyB_sound`: an instruction `rmwAnyB` accepts is in `S_rmwAny`; one lemma per sub-classifier
(the proofs of S4's and S4b's `…B_sound` with the operand's witness `mA` in place of `b ix e`).
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Narrow

theorem rmwAluAnyB_sound {i : Instr} (h : rmwAluAnyB i = true) : S_rmwAluAny i := by
  unfold rmwAluAnyB at h
  split at h <;>
    first
    | exact ⟨(.add, _), .inl ⟨_, _, rfl⟩⟩ | exact ⟨(.or, _), .inl ⟨_, _, rfl⟩⟩
    | exact ⟨(.and, _), .inl ⟨_, _, rfl⟩⟩ | exact ⟨(.sub, _), .inl ⟨_, _, rfl⟩⟩
    | exact ⟨(.xor, _), .inl ⟨_, _, rfl⟩⟩ | exact ⟨(.cmp, _), .inl ⟨_, _, rfl⟩⟩
    | exact ⟨(.test, _), .inl ⟨_, _, rfl⟩⟩
    | exact ⟨(.add, _), .inr (.inl ⟨_, _, rfl⟩)⟩ | exact ⟨(.or, _), .inr (.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inl ⟨_, _, rfl⟩)⟩ | exact ⟨(.sub, _), .inr (.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inl ⟨_, _, rfl⟩)⟩ | exact ⟨(.cmp, _), .inr (.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨(.add, _), .inr (.inr ⟨_, _, rfl⟩)⟩ | exact ⟨(.or, _), .inr (.inr ⟨_, _, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inr ⟨_, _, rfl⟩)⟩ | exact ⟨(.sub, _), .inr (.inr ⟨_, _, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inr ⟨_, _, rfl⟩)⟩ | exact ⟨(.cmp, _), .inr (.inr ⟨_, _, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inr ⟨_, _, rfl⟩)⟩
    | cases h

theorem rmwCarryAnyB_sound {i : Instr} (h : rmwCarryAnyB i = true) : S_rmwCarryAny i := by
  unfold rmwCarryAnyB at h
  split at h <;>
    first
    | exact ⟨(.adc, _), .inl ⟨_, _, rfl⟩⟩ | exact ⟨(.sbb, _), .inl ⟨_, _, rfl⟩⟩
    | exact ⟨(.adc, _), .inr (.inl ⟨_, _, rfl⟩)⟩ | exact ⟨(.sbb, _), .inr (.inl ⟨_, _, rfl⟩)⟩
    | exact ⟨(.adc, _), .inr (.inr ⟨_, _, rfl⟩)⟩ | exact ⟨(.sbb, _), .inr (.inr ⟨_, _, rfl⟩)⟩
    | cases h

theorem rmwUnaryAnyB_sound {i : Instr} (h : rmwUnaryAnyB i = true) : S_rmwUnaryAny i := by
  unfold rmwUnaryAnyB at h
  split at h <;>
    first
    | exact ⟨(.inc, _), _, rfl⟩ | exact ⟨(.dec, _), _, rfl⟩
    | exact ⟨(.not, _), _, rfl⟩ | exact ⟨(.neg, _), _, rfl⟩
    | cases h

theorem rmwShiftAnyB_sound {i : Instr} (h : rmwShiftAnyB i = true) : S_rmwShiftAny i := by
  unfold rmwShiftAnyB at h
  split at h <;>
    first
    | exact ⟨(.rol, false), _, _, rfl⟩ | exact ⟨(.ror, false), _, _, rfl⟩
    | exact ⟨(.rcl, false), _, _, rfl⟩ | exact ⟨(.rcr, false), _, _, rfl⟩
    | exact ⟨(.shl, false), _, _, rfl⟩ | exact ⟨(.shr, false), _, _, rfl⟩
    | exact ⟨(.sar, false), _, _, rfl⟩
    | exact ⟨(.rol, true), _, _, rfl⟩ | exact ⟨(.ror, true), _, _, rfl⟩
    | exact ⟨(.rcl, true), _, _, rfl⟩ | exact ⟨(.rcr, true), _, _, rfl⟩
    | exact ⟨(.shl, true), _, _, rfl⟩ | exact ⟨(.shr, true), _, _, rfl⟩
    | exact ⟨(.sar, true), _, _, rfl⟩
    | cases h

theorem rmwShiftNAnyB_sound {i : Instr} (h : rmwShiftNAnyB i = true) : S_rmwShiftNAny i := by
  unfold rmwShiftNAnyB at h
  split at h <;>
    first
    | exact ⟨(.shl, false), _, _, rfl, trivial⟩
    | exact ⟨(.shr, false), _, _, rfl, trivial⟩
    | exact ⟨(.sar, false), _, _, rfl, trivial⟩
    | exact ⟨(.shl, true), _, _, rfl, trivial⟩
    | exact ⟨(.shr, true), _, _, rfl, trivial⟩
    | exact ⟨(.sar, true), _, _, rfl, trivial⟩
    | exact ⟨(.rol, false), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, false), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, false), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, false), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rol, true), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, true), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, true), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, true), _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | cases h

theorem rmwShxdAnyB_sound {i : Instr} (h : rmwShxdAnyB i = true) : S_rmwShxdAny i := by
  unfold rmwShxdAnyB at h
  split at h <;>
    first
    | exact ⟨(true, false), _, _, _, rfl⟩ | exact ⟨(false, false), _, _, _, rfl⟩
    | exact ⟨(true, true), _, _, _, rfl⟩ | exact ⟨(false, true), _, _, _, rfl⟩
    | cases h

theorem rmwAnyB_sound {i : Instr} (h : rmwAnyB i = true) : S_rmwAny i := by
  simp only [rmwAnyB, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact .inl (rmwAluAnyB_sound h)
  · exact .inr (.inl (rmwCarryAnyB_sound h))
  · exact .inr (.inr (.inl (rmwUnaryAnyB_sound h)))
  · exact .inr (.inr (.inr (.inl (rmwShiftAnyB_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (rmwShiftNAnyB_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (rmwShxdAnyB_sound h)))))

end KrakenRefinement.Sim.Rmw.Classify
