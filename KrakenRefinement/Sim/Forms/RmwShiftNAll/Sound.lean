import KrakenRefinement.Sim.Forms.RmwShiftNAll
import KrakenRefinement.Sim.Forms.RmwShiftNAll.Classify

/-!
# Stage P4 (round 4): soundness of the classifier of `S_rmwShiftNAll`

`rmwShiftNAllB_sound`: an instruction `rmwShiftNAllB` accepts is in `S_rmwShiftNAll`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwShiftNAllB_sound {i : Instr} (h : rmwShiftNAllB i = true) : S_rmwShiftNAll i := by
  unfold rmwShiftNAllB at h
  split at h <;>
    first
    | exact .inl ⟨(.rol, false), _, _, rfl, trivial⟩
    | exact .inl ⟨(.ror, false), _, _, rfl, trivial⟩
    | exact .inl ⟨(.rcl, false), _, _, rfl, trivial⟩
    | exact .inl ⟨(.rcr, false), _, _, rfl, trivial⟩
    | exact .inl ⟨(.rol, true), _, _, rfl, trivial⟩
    | exact .inl ⟨(.ror, true), _, _, rfl, trivial⟩
    | exact .inl ⟨(.rcl, true), _, _, rfl, trivial⟩
    | exact .inl ⟨(.rcr, true), _, _, rfl, trivial⟩
    | exact .inr ⟨(.rol, false), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.ror, false), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.rcl, false), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.rcr, false), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.rol, true), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.ror, true), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.rcl, true), _, _, by simp, rfl, trivial⟩
    | exact .inr ⟨(.rcr, true), _, _, by simp, rfl, trivial⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
