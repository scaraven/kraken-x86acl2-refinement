import KrakenRefinement.Statement.Defs

/-!
# The refinement statements (DESIGN.md §2.2) and the cheap proofs

Statements are `Prop`-valued definitions, so nothing here needs `sorry`:
* `StepSimFor E S`: one Kraken step (strengthened by `CanonSucc`, PROVISIONAL D-A) from an
  `R`-related state is matched by `n` successful model steps (D-D: parametric in `S`).
* `RefinementFor E S`: the same for `Eventually step1C`.
* `RDeterminesStatement`, `Step1ConjStatement`, `RTotalStatement`.

Proved here: `refinement_of_stepSim` (`StepSimFor E S → RefinementFor E S`), `rDetermines`,
`step1_conj`, and `eventually_step1C_of_inv` / `eventually_step1C_of_inv_until` (lifting a Kraken
`Eventually step1` proof to `step1C` from a per-step invariant). `StepSimFor` is not proved here
for a general `S`; for `S_xmss` it is `stepSim_xmss` (`Sim/Xmss.lean`), and `Headline.lean`
states the result. `RTotalStatement` is proved in `Statement/RTotal.lean` (`rTotal`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-! ## Statements -/

/-- PROVISIONAL until frozen after the pilot (D-D): Kraken's step is sound for `S`. -/
def StepSimFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (Q : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → step1C s Q →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- `R` pins the Kraken state, given the data-memory domain. -/
def RDeterminesStatement (E : Encoder) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s₁ s₂ : MachineState) (σ : XState),
    R E hints s₁ σ → R E hints s₂ σ → SameDom s₁ s₂ → s₁ = s₂

/-- Kraken's `step1` is conjunctive in its postcondition (review r2-E E-2 (3)). -/
def Step1ConjStatement : Prop :=
  ∀ (e : Executable) (gotSlot : Label → Option Int64) (s : MachineState)
    (Q Q' : MachineState → Prop),
    step1 e gotSlot s Q → step1 e gotSlot s Q' → step1 e gotSlot s (fun x => Q x ∧ Q' x)

/-- Non-vacuity of `R`: every reasonable Kraken state has a model partner. `CodeConsistent`
is review r2-E E-5's fix; `Nonempty` is needed because a choice source may have an empty
state type, and then no model state exists at all. -/
def RTotalStatement (E : Encoder) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState),
    Nonempty SailChoice.src.α → Encodable E hints → CodeConsistent E hints →
    (∀ a ∈ s.data.dmem, Canonical a) → Canonical s.pc.toBitVec →
    CodeDisjoint E hints s.data.dmem → ∃ σ, R E hints s σ

/-! ## Kraken-side lemmas -/

/-- `Effects.All` is conjunctive. -/
theorem Effects.all_and {Q Q' : MachineState → Prop} :
    ∀ e : Effects, e.All Q → e.All Q' → e.All (fun x => Q x ∧ Q' x)
  | .done _, h, h' => ⟨h, h'⟩
  | .unimplemented _, h, _ => h
  | .gp_unaligned .., h, _ => h
  | .nonmem_load .., h, _ => h
  | .nonmem_store .., h, _ => h
  | @Effects.undefined _ _ k, h, h' => fun v => Effects.all_and (k v) (h v) (h' v)
  | .require_read_access _ k, h, h' => Effects.all_and (k ()) h h'
  | .require_write_access _ k, h, h' => Effects.all_and (k ()) h h'
  | .require_exec_access _ k, h, h' => Effects.all_and (k ()) h h'

/-- `Effects.All` is monotone. -/
theorem Effects.all_imp {Q Q' : MachineState → Prop} (hQ : ∀ x, Q x → Q' x) :
    ∀ e : Effects, e.All Q → e.All Q'
  | .done _, h => hQ _ h
  | .unimplemented _, h => h
  | .gp_unaligned .., h => h
  | .nonmem_load .., h => h
  | .nonmem_store .., h => h
  | @Effects.undefined _ _ k, h => fun v => Effects.all_imp hQ (k v) (h v)
  | .require_read_access _ k, h => Effects.all_imp hQ (k ()) h
  | .require_write_access _ k, h => Effects.all_imp hQ (k ()) h
  | .require_exec_access _ k, h => Effects.all_imp hQ (k ()) h

theorem step1_conj : Step1ConjStatement :=
  fun _ _ _ _ _ h h' => Effects.all_and _ h h'

/-- Lift a Kraken `Eventually step1` proof to `step1C`, given an invariant that every
successful step from it re-establishes, together with `CanonSucc`. This is how a leanVM proof
can supply `CanonSucc` as a separate per-step fact instead of restating every postcondition. -/
theorem eventually_step1C_of_inv [Host] (Inv : MachineState → Prop)
    (hinv : ∀ s Q, Inv s → step1 Host.exe Host.gotSlot s Q →
      step1 Host.exe Host.gotSlot s (fun s' => Inv s' ∧ CanonSucc s'))
    {post : MachineState → Prop} {s : MachineState}
    (hev : Eventually (step1 Host.exe Host.gotSlot) post s) (hs : Inv s) :
    Eventually step1C post s := by
  induction hev with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    refine .step s (fun s' => mid s' ∧ Inv s') ?_ (fun s' h => ih s' h.1 h.2)
    exact Effects.all_imp (fun x h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) _
      (Effects.all_and _ hstep (hinv s mid hs hstep))

/-- Weaker hypothesis than `eventually_step1C_of_inv`: the invariant only has to be
re-established by steps taken while `post` does not yet hold. This is the form a leanVM callee
lemma can use, since after `post` (e.g. `pc = retAddr`) the run continues in code the lemma knows
nothing about (review r3-G G-1; proof from the reviewer's `revG-work/Lift.lean`). -/
theorem eventually_step1C_of_inv_until [Host] (Inv : MachineState → Prop)
    {post : MachineState → Prop}
    (hinv : ∀ s Q, Inv s → ¬ post s → step1 Host.exe Host.gotSlot s Q →
      step1 Host.exe Host.gotSlot s (fun s' => Inv s' ∧ CanonSucc s'))
    {s : MachineState}
    (hev : Eventually (step1 Host.exe Host.gotSlot) post s) (hs : Inv s) :
    Eventually step1C post s := by
  induction hev with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    by_cases hp : post s
    · exact .done s hp
    · refine .step s (fun s' => mid s' ∧ Inv s') ?_ (fun s' h => ih s' h.1 h.2)
      exact Effects.all_imp (fun x h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) _
        (Effects.all_and _ hstep (hinv s mid hs hp hstep))

/-! ## refinement from step_sim -/

section Compose
variable [SailChoice]

theorem runN_trans {m n : Nat} {σ σ₁ σ₂ : XState} (h₁ : runN m σ = some σ₁)
    (h₂ : runN n σ₁ = some σ₂) : runN (m + n) σ = some σ₂ := by
  induction m generalizing σ with
  | zero => cases h₁; simpa using h₂
  | succ m ih =>
    rw [Nat.succ_add, runN]
    rw [runN] at h₁
    cases hx : xstep σ with
    | none => simp [hx] at h₁
    | some σ' => simp only [hx, Option.bind_some] at h₁ ⊢; exact ih h₁

theorem frame_refl {s : MachineState} {σ : XState} (h : FlagsAgree s.data σ) : Frame s σ σ := by
  obtain ⟨f, hf, -⟩ := h
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, f, f, hf, hf, rfl⟩

theorem frame_trans {s s₁ : MachineState} {σ σ₁ σ₂ : XState} (h₁ : Frame s σ σ₁)
    (h₂ : Frame s₁ σ₁ σ₂) (hd : SameDom s s₁) : Frame s σ σ₂ := by
  obtain ⟨m₁, r₁, f, f₁, hf, hf₁, e₁⟩ := h₁
  obtain ⟨m₂, r₂, g₁, g₂, hg₁, hg₂, e₂⟩ := h₂
  have : f₁ = g₁ := Option.some.inj (hf₁.symm.trans hg₁)
  subst this
  refine ⟨fun k hk => ?_, fun r hr => (r₂ r hr).trans (r₁ r hr), f, g₂, hf, hg₂, e₁.trans e₂⟩
  exact (m₂ k fun a ha => hk a ((hd a).mp ha)).trans (m₁ k hk)

end Compose

theorem sameDom_trans {s s₁ s₂ : MachineState} (h₁ : SameDom s s₁) (h₂ : SameDom s₁ s₂) :
    SameDom s s₂ := fun a => (h₂ a).trans (h₁ a)

/-- `refinement` follows from `step_sim`, for every encoder and instruction set. -/
theorem refinement_of_stepSim (E : Encoder) (S : Instr → Prop) (h : StepSimFor E S) :
    RefinementFor E S := by
  intro instH instC hints s σ post hp he hR hev
  induction hev generalizing σ with
  | done s hpost => exact ⟨0, σ, s, rfl, hpost, hR, frame_refl hR.flags, fun _ => Iff.rfl⟩
  | step s mid hstep _ ih =>
    obtain ⟨n₁, σ₁, s₁, hrun₁, hmid, hR₁, hF₁, hD₁⟩ := h hints s σ mid hp he hR hstep
    obtain ⟨n₂, σ₂, s₂, hrun₂, hpost, hR₂, hF₂, hD₂⟩ := ih s₁ hmid σ₁ hR₁
    exact ⟨n₁ + n₂, σ₂, s₂, runN_trans hrun₁ hrun₂, hpost, hR₂, frame_trans hF₁ hF₂ hD₁,
      sameDom_trans hD₁ hD₂⟩

/-! ## R determines the Kraken state -/

section Determines

theorem reg64s_ext {a b : Reg64s} (h : ∀ r, a.get64 r = b.get64 r) : a = b := by
  cases a; cases b
  simp only [Reg64s.mk.injEq]
  exact ⟨UInt64.toBitVec_inj.mp (h .rax), UInt64.toBitVec_inj.mp (h .rbx),
    UInt64.toBitVec_inj.mp (h .rcx), UInt64.toBitVec_inj.mp (h .rdx),
    UInt64.toBitVec_inj.mp (h .rsi), UInt64.toBitVec_inj.mp (h .rdi),
    UInt64.toBitVec_inj.mp (h .rsp), UInt64.toBitVec_inj.mp (h .rbp),
    UInt64.toBitVec_inj.mp (h .r8), UInt64.toBitVec_inj.mp (h .r9),
    UInt64.toBitVec_inj.mp (h .r10), UInt64.toBitVec_inj.mp (h .r11),
    UInt64.toBitVec_inj.mp (h .r12), UInt64.toBitVec_inj.mp (h .r13),
    UInt64.toBitVec_inj.mp (h .r14), UInt64.toBitVec_inj.mp (h .r15)⟩

theorem zmmVec_inj {a b : RegZmms} (h : zmmVec a = zmmVec b) : a = b := by
  have g : ∀ i (hi : i < 32), (zmmVec a)[i] = (zmmVec b)[i] := fun i hi => by rw [h]
  cases a; cases b
  simp only [RegZmms.mk.injEq]
  exact ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), g 14 (by decide), g 15 (by decide), g 16 (by decide), g 17 (by decide), g 18 (by decide), g 19 (by decide), g 20 (by decide), g 21 (by decide), g 22 (by decide), g 23 (by decide), g 24 (by decide), g 25 (by decide), g 26 (by decide), g 27 (by decide), g 28 (by decide), g 29 (by decide), g 30 (by decide), g 31 (by decide)⟩

variable [SailChoice]

theorem gprs_eq {d₁ d₂ : MachineData} {σ : XState} (h₁ : RegsAgree d₁ σ) (h₂ : RegsAgree d₂ σ) :
    d₁.regs = d₂.regs :=
  reg64s_ext fun r => Option.some.inj ((h₁.1 r).symm.trans (h₂.1 r))

theorem zmms_eq {d₁ d₂ : MachineData} {σ : XState} (h₁ : RegsAgree d₁ σ) (h₂ : RegsAgree d₂ σ) :
    d₁.zmms = d₂.zmms :=
  zmmVec_inj (Option.some.inj (h₁.2.symm.trans h₂.2))

theorem flags_eq {d₁ d₂ : MachineData} {σ : XState} (h₁ : FlagsAgree d₁ σ)
    (h₂ : FlagsAgree d₂ σ) : d₁.status = d₂.status ∧ d₁.df = d₂.df := by
  obtain ⟨f, hf, c₁, p₁, a₁, z₁, s₁, o₁, d₁⟩ := h₁
  obtain ⟨g, hg, c₂, p₂, a₂, z₂, s₂, o₂, d₂⟩ := h₂
  have : f = g := Option.some.inj (hf.symm.trans hg)
  subst this
  refine ⟨?_, d₁.symm.trans d₂⟩
  cases h : MachineData.status ‹_›
  cases h' : MachineData.status ‹_›
  simp_all

omit [SailChoice] in
theorem dmem_eq {m₁ m₂ : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)} (h₁ : MemAgree m₁ xm)
    (h₂ : MemAgree m₂ xm) (hd : ∀ a, a ∈ m₂ ↔ a ∈ m₁) : m₁ = m₂ := by
  apply Std.ExtHashMap.ext_getElem?
  intro a
  cases e₁ : m₁[a]? with
  | none =>
    have : a ∉ m₁ := by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, e₁]; simp
    exact (Std.ExtHashMap.getElem?_eq_none fun h => this ((hd a).mp h)).symm
  | some v =>
    have : a ∈ m₁ := by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, e₁]; rfl
    obtain ⟨w, e₂⟩ := Option.isSome_iff_exists.mp
      (Std.ExtHashMap.mem_iff_isSome_getElem?.mp ((hd a).mpr this))
    rw [e₂]
    have k := (h₁ a v e₁).2.symm.trans (h₂ a w e₂).2
    exact congrArg some (UInt8.toBitVec_inj.mp (Option.some.inj k))

end Determines

theorem rDetermines (E : Encoder) : RDeterminesStatement E := by
  intro _ _ hints s₁ s₂ σ h₁ h₂ hd
  obtain ⟨⟨r₁, z₁, st₁, df₁, m₁⟩, pc₁⟩ := s₁
  obtain ⟨⟨r₂, z₂, st₂, df₂, m₂⟩, pc₂⟩ := s₂
  have hr := gprs_eq h₁.regs h₂.regs
  have hz := zmms_eq h₁.regs h₂.regs
  have ⟨hs, hdf⟩ := flags_eq h₁.flags h₂.flags
  have hm := dmem_eq h₁.dmem h₂.dmem hd
  have hpc : pc₁ = pc₂ := Int64.toBitVec_inj.mp (Option.some.inj (h₁.pc.1.symm.trans h₂.pc.1))
  simp_all

end KrakenRefinement
