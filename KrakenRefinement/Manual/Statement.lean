import KrakenRefinement.Glue.Reduction
import KrakenRefinement.Manual.Step

/-!
# Stage U2: the refinement statements over `xstepM`

`StepSimForM`, `RefinementForM` and `InstrSimForM` are `StepSimFor`, `RefinementFor`
(`Statement/Main.lean`) and `InstrSimFor` (`Glue/Reduction.lean`) with the model run `runN`
replaced by `runNM`, the run of the step with manual semantics `xstepM` (`Manual/Step.lean`).
Every other part (`R`, `Frame`, `SameDom`, `ProgIn`, `Encodable`, `step1C`) is the same
definition.

* `refinementForM_of_refinementFor`: the old statement implies the new one, for every encoder
  and instruction set (`runNM_of_runN`); likewise `instrSimM_of_instrSim`;
* `refinementM_of_stepSimM`, `stepSimM_of_instrSimM`: the reduction of `Statement/Main.lean`
  and `Glue/Reduction.lean`, repeated for `runNM`;
* `instrSimM_or`, `instrSimM_mono`: unions and subsets of instruction sets.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Manual

namespace KrakenRefinement

/-- `StepSimFor` with the step with manual semantics. -/
def StepSimForM (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (Q : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → step1C s Q →
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- `RefinementFor` with the step with manual semantics: whatever Kraken proves with
`Eventually step1C` also holds on the model extended by the manual semantics. -/
def RefinementForM (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runNM n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- `InstrSimFor` with the step with manual semantics. -/
def InstrSimForM (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (k : Nat) (i : Instr) (s : MachineState)
    (σ : XState) (Q : MachineState → Prop),
    Host.prog[k]? = some (.instr i : Directive) → S i → ¬ PopToRsp i →
    s.pc = Host.addrOf k → Encodable E hints → R E hints s σ →
    (instrEffect k i s.data).All (fun s' => Q s' ∧ CanonSucc s') →
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-! ## The old statements imply the new ones -/

/-- `RefinementFor` implies `RefinementForM`: every model run is an `xstepM` run. -/
theorem refinementForM_of_refinementFor {E : Encoder} {S : Instr → Prop}
    (h : RefinementFor E S) : RefinementForM E S := by
  intro _ _ hints s σ post hp he hR hev
  obtain ⟨n, σ', s', hrun, hpost, hR', hF, hD⟩ := h hints s σ post hp he hR hev
  exact ⟨n, σ', s', runNM_of_runN hrun, hpost, hR', hF, hD⟩

/-- `InstrSimFor` implies `InstrSimForM`. -/
theorem instrSimM_of_instrSim {E : Encoder} {S : Instr → Prop} (h : InstrSimFor E S) :
    InstrSimForM E S := by
  intro _ _ hints k i s σ Q hk hS hpop hpc he hR hstep
  obtain ⟨n, σ', s', hrun, hQ, hR', hF, hD⟩ := h hints k i s σ Q hk hS hpop hpc he hR hstep
  exact ⟨n, σ', s', runNM_of_runN hrun, hQ, hR', hF, hD⟩

/-! ## The reduction, for `runNM` -/

/-- `refinement_of_stepSim` for `runNM`. -/
theorem refinementM_of_stepSimM (E : Encoder) (S : Instr → Prop) (h : StepSimForM E S) :
    RefinementForM E S := by
  intro instH instC hints s σ post hp he hR hev
  induction hev generalizing σ with
  | done s hpost => exact ⟨0, σ, s, rfl, hpost, hR, frame_refl hR.flags, fun _ => Iff.rfl⟩
  | step s mid hstep _ ih =>
    obtain ⟨n₁, σ₁, s₁, hrun₁, hmid, hR₁, hF₁, hD₁⟩ := h hints s σ mid hp he hR hstep
    obtain ⟨n₂, σ₂, s₂, hrun₂, hpost, hR₂, hF₂, hD₂⟩ := ih s₁ hmid σ₁ hR₁
    exact ⟨n₁ + n₂, σ₂, s₂, runNM_trans hrun₁ hrun₂, hpost, hR₂, frame_trans hF₁ hF₂ hD₁,
      sameDom_trans hD₁ hD₂⟩

/-- `stepSim_of_instrSim` for `runNM`. -/
theorem stepSimM_of_instrSimM {E : Encoder} {S : Instr → Prop} (h : InstrSimForM E S) :
    StepSimForM E S := by
  intro _ _ hints s σ Q hp he hR hstep
  rw [step1C] at hstep
  by_cases hz : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0
  · rw [step1_eq_of_forall_size_eq_zero hz] at hstep
    exact ⟨0, σ, s, rfl, hstep.1, hR, frame_refl hR.flags, fun _ => Iff.rfl⟩
  · obtain ⟨c, hc, hpos⟩ : ∃ c ∈ Host.exe.directivesAtAddress s.pc, c.size ≠ 0 := by
      simpa using hz
    obtain ⟨k, hck, hpc⟩ := Glue.exists_index_of_mem_directivesAtAddress hc
    obtain ⟨dir, hdir, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hck)
    cases dir with
    | instr i =>
      rw [step1_eq_instrEffect hdir hpc.symm] at hstep
      exact h hints k i s σ Q hdir (hp k i hdir).1 (hp k i hdir).2 hpc.symm he hR hstep
    | label l => exact absurd (Host.size_label hdir) hpos
    | byteArray bs =>
      rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
      have hne : bs.isEmpty = false := by
        simpa [ByteArray.isEmpty, Host.size_byteArray hdir] using hpos
      simp only [Directive.interp, hne, Bool.false_eq_true, ↓reduceIte, Effects.All] at hstep
    | word n e =>
      have hn : n ≠ 0 := Host.size_word hdir ▸ hpos
      rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Directive.interp, Nat.succ_eq_add_one, Effects.All] at hstep

/-- Per-form results combine. -/
theorem instrSimM_or {E : Encoder} {S T : Instr → Prop} (hS : InstrSimForM E S)
    (hT : InstrSimForM E T) : InstrSimForM E (fun i => S i ∨ T i) :=
  fun hints k i s σ Q hk hST hpop hpc he hR hstep => hST.elim
    (fun h => hS hints k i s σ Q hk h hpop hpc he hR hstep)
    (fun h => hT hints k i s σ Q hk h hpop hpc he hR hstep)

/-- The obligation is antitone in the instruction set. -/
theorem instrSimM_mono {E : Encoder} {S T : Instr → Prop} (hTS : ∀ i, T i → S i)
    (h : InstrSimForM E S) : InstrSimForM E T :=
  fun hints k i s σ Q hk hT hpop hpc he hR hstep =>
    h hints k i s σ Q hk (hTS i hT) hpop hpc he hR hstep

/-- `RefinementForM` is antitone in the instruction set. -/
theorem refinementForM_mono {E : Encoder} {S T : Instr → Prop} (hTS : ∀ i, T i → S i)
    (h : RefinementForM E S) : RefinementForM E T := by
  intro _ _ hints s σ post hp he hR hev
  exact h hints s σ post (fun k i hk => ⟨hTS i (hp k i hk).1, (hp k i hk).2⟩) he hR hev

end KrakenRefinement
