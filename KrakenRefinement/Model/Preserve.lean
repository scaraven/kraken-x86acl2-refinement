import KrakenRefinement.Model.Frame
import KrakenRefinement.Model.Flags
import KrakenRefinement.Model.Mode

/-!
# `UserMode64` is kept by every post-state shape of the pilot step lemmas

`UserMode64` reads only the register file, and only untracked registers and rflags bits 1, 8
and 18, none of which is in `flagMask`. So Frame's register clauses imply it
(`UserMode64.of_regs`). The shape lemmas below apply that to the four register files the step
lemmas produce; memory is irrelevant (`UserMode64.with_mem`). Step lemmas can therefore be
chained: each needs `UserMode64` of its pre-state.
-/

open Sail Out

namespace KrakenRefinement

variable [SailChoice]

/-- `UserMode64` depends on the register file only. -/
theorem UserMode64.with_mem {σ : XState} (h : UserMode64 σ) (m : Std.ExtHashMap Nat (BitVec 8)) :
    UserMode64 { σ with mem := m } := h

/-- Frame's register clauses preserve `UserMode64`. -/
theorem UserMode64.of_regs {σ σ' : XState} (h : UserMode64 σ)
    (hr : ∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) {f f' : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hf' : σ'.regs.get? .rflags = some f')
    (hm : f &&& ~~~flagMask = f' &&& ~~~flagMask) : UserMode64 σ' := by
  obtain ⟨hp, ⟨m, hm1, hm2⟩, ⟨b, hb1, hb2⟩, ⟨g, hg, g1, g8, g18⟩⟩ := h
  rw [hf] at hg; cases hg
  have bit : ∀ i, i < 32 → flagMask.getLsbD i = false → f'.getLsbD i = f.getLsbD i := by
    intro i hi hmi
    have := congrArg (·.getLsbD i) hm
    simpa [-BitVec.getLsbD_eq_getElem, hi, hmi] using this.symm
  refine ⟨fun r hr' => (hr r hr'.1).trans (hp r hr'), ⟨m, (hr _ (by decide)).trans hm1, hm2⟩,
    ⟨b, (hr _ (by decide)).trans hb1, hb2⟩, ⟨f', hf', ?_, ?_, ?_⟩⟩
  · rw [← BitVec.getLsbD_eq_getElem] at g1 ⊢; rw [bit 1 (by decide) (by decide)]; exact g1
  · rw [← BitVec.getLsbD_eq_getElem] at g8 ⊢; rw [bit 8 (by decide) (by decide)]; exact g8
  · rw [← BitVec.getLsbD_eq_getElem] at g18 ⊢; rw [bit 18 (by decide) (by decide)]; exact g18

namespace Model

omit [SailChoice] in
theorem not_tracked_ne {k : Register} (hk : ¬ Tracked k) : k ≠ .rflags ∧ k ≠ .rip := by
  constructor <;> rintro rfl <;> exact hk rfl

/-- add: dst GPR, rflags (any value equal to the old one outside `flagMask`), rip. -/
theorem userMode64_gpr_flags_rip {σ σ' : XState} (h : UserMode64 σ) (d : Reg64) (v : BitVec 64)
    {f fl : BitVec 32} (hf : σ.regs.get? .rflags = some f)
        (hm : f &&& ~~~flagMask = fl &&& ~~~flagMask)
    (r : BitVec 64) (hσ : σ'.regs = ((gprSet σ.regs d v).insert .rflags fl).insert .rip r) :
    UserMode64 σ' :=
  h.of_regs (fun _ hk => hσ ▸ frame_gpr_flags_rip _ d v fl r (gpr_ne_of_not_tracked hk d).symm
    (not_tracked_ne hk).1 (not_tracked_ne hk).2) hf
    (by rw [hσ, get?_insert_ne (by decide)]; exact Std.ExtDHashMap.get?_insert_self) hm

omit [SailChoice] in
theorem rflags_gprSet (m : RegFile) (d : Reg64) (v : BitVec 64) :
    (gprSet m d v).get? .rflags = m.get? .rflags :=
  get?_gprSet_ne_gpr _ _ _ (by cases d <;> decide)

/-- mov load, ret: dst GPR, rip. -/
theorem userMode64_gpr_rip {σ σ' : XState} (h : UserMode64 σ) (d : Reg64) (v r : BitVec 64)
    (hσ : σ'.regs = (gprSet σ.regs d v).insert .rip r) : UserMode64 σ' := by
  obtain ⟨f, hf, -⟩ := h.2.2.2
  exact h.of_regs (fun _ hk => hσ ▸ frame_gpr_rip _ d v r (gpr_ne_of_not_tracked hk d).symm
    (not_tracked_ne hk).2) hf (by rw [hσ, get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl

/-- call: rip, then rsp. -/
theorem userMode64_rip_gpr {σ σ' : XState} (h : UserMode64 σ) (d : Reg64) (v r : BitVec 64)
    (hσ : σ'.regs = gprSet (σ.regs.insert .rip r) d v) : UserMode64 σ' := by
  obtain ⟨f, hf, -⟩ := h.2.2.2
  exact h.of_regs (fun _ hk => hσ ▸ frame_rip_gpr _ d v r (gpr_ne_of_not_tracked hk d).symm
    (not_tracked_ne hk).2) hf (by rw [hσ, rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

/-- mov store, jcc: rip only. -/
theorem userMode64_rip {σ σ' : XState} (h : UserMode64 σ) (r : BitVec 64)
    (hσ : σ'.regs = σ.regs.insert .rip r) : UserMode64 σ' := by
  obtain ⟨f, hf, -⟩ := h.2.2.2
  exact h.of_regs (fun _ hk => hσ ▸ frame_rip _ r (not_tracked_ne hk).2) hf
    (by rw [hσ, get?_insert_ne (by decide)]; exact hf) rfl

end Model

end KrakenRefinement
