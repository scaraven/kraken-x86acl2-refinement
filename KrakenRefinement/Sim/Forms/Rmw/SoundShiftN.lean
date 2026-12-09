import KrakenRefinement.Sim.Forms.RmwShiftN
import KrakenRefinement.Sim.Forms.Rmw.ClassifyShiftN

/-!
# Stage S4 (read-modify-write): soundness of `rmwShiftNB`

`rmwShiftNB_sound`: an instruction `rmwShiftNB` accepts is in `S_rmwShiftN`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

theorem rmwShiftNB_sound {i : Instr} (h : rmwShiftNB i = true) : S_rmwShiftN i := by
  unfold rmwShiftNB at h
  split at h <;>
    first
    | exact ⟨(.shl, false), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.shr, false), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.sar, false), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.shl, true), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.shr, true), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.sar, true), _, _, _, _, rfl, trivial⟩
    | exact ⟨(.rol, false), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, false), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, false), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, false), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rol, true), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, true), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, true), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, true), _, _, _, _, rfl, _, rfl, of_decide_eq_true h⟩
    | cases h

end KrakenRefinement.Sim.Rmw.Classify
