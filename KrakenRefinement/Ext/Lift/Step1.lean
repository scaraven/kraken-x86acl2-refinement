import KrakenRefinement.Ext.Lift.Kinds
import KrakenRefinement.Lift.Step1

/-!
# The lift from `step1` to `step1C` over the extended discipline `StackDisciplineX`

`eventually_step1C_of_step1X` is `eventually_step1C_of_step1` (`Lift/Step1.lean`) with
`StackDisciplineX` (classifier `rspKindX`, `Ext/Lift/Kinds.lean`) in place of `StackDiscipline`
(`doc/design/EXTEND-ABC.md` §2.6). `StackDisciplineX` is `StackDiscipline` read through `rspKindX`,
plus one clause: an indirect `jmp` (`.jmpInd`) directly follows an instruction that
`Establishes`, as a `sub $n, %rsp` must. `stackDisciplineX_of` shows the old discipline implies
the new one.

The proof is the old one with one change to the invariant: `rsp` is near a mapped byte not only
at a `sub` (`AtSub`) but at every instruction that needs it (`AtNeed`: a `sub` or an indirect
`jmp`). At an indirect `jmp` the invariant gives `StackNear`, and the jump keeps `rsp` and the
domain, so `StackNear` holds at its target, whatever that is. An `AtNeed` state reached by falling
through has an `Establishes` predecessor; one reached through a label is impossible (the
predecessor of an `AtNeed` instruction is an instruction, so no label shares its address).
-/

namespace KrakenRefinement.Ext.Lift

open KrakenRefinement.Sim KrakenRefinement.Lift

/-! ## Specification -/

/-- `StackDiscipline` over `rspKindX`, plus: an indirect `jmp` directly follows an instruction
that establishes `rsp` near mapped memory, as a `sub $n, %rsp` must. -/
def StackDisciplineX (p : Program) : Prop :=
  ∀ k i, p[k]? = some (.instr i : Directive) →
    rspKindX i ≠ .old .other ∧
    (∀ n, rspKindX i = .old (.subRsp n) → n.toBitVec.toNat ≤ 2 ^ 12 ∧
      ∃ k' i', k = k' + 1 ∧ p[k']? = some (.instr i' : Directive) ∧ Establishes i') ∧
    (∀ n, rspKindX i = .old (.addRsp n) → ∃ i', p[k + 1]? = some (.instr i' : Directive) ∧
      (Establishes i' ∨ rspKind i' = .ret)) ∧
    (∀ l, (rspKindX i = .old (.branch l) ∨ rspKindX i = .old (.jmp l)) →
      ∃ j : Nat, p[j]? = some (.label l : Directive)) ∧
    (rspKindX i = .jmpInd →
      ∃ k' i', k = k' + 1 ∧ p[k']? = some (.instr i' : Directive) ∧ Establishes i')

/-- The old discipline implies the new one: the old step1 headlines stay derivable. -/
theorem stackDisciplineX_of {p : Program} (h : StackDiscipline p) : StackDisciplineX p := by
  intro k i hk
  obtain ⟨h1, h2, h3, h4⟩ := h k i hk
  rw [rspKindX_of_ne h1]
  refine ⟨fun e => h1 (RspKindX.old.inj e), fun n e => h2 n (RspKindX.old.inj e),
    fun n e => h3 n (RspKindX.old.inj e), fun l e => h4 l ?_, fun e => nomatch e⟩
  rcases e with e | e
  · exact Or.inl (RspKindX.old.inj e)
  · exact Or.inr (RspKindX.old.inj e)

/-! ## The invariant and one step -/

section Main
variable [Host]

/-- An instruction whose start state must have `rsp` near mapped memory: a `sub $n, %rsp` or an
indirect `jmp`. -/
def NeedsNear (i : Instr) : Prop :=
  (∃ n, rspKindX i = .old (.subRsp n)) ∨ rspKindX i = .jmpInd

/-- The pc is at a `NeedsNear` instruction. -/
def AtNeed (s : MachineState) : Prop :=
  ∃ k i, Host.prog[k]? = some (.instr i : Directive) ∧ NeedsNear i ∧ s.pc = Host.addrOf k

/-- The invariant of the lift, relative to the start domain `m₀`. -/
def LiftInvX (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop :=
  Eventually (step1 Host.exe Host.gotSlot) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧
    (post s ∨ (StackTop s.data ∧ (AtNeed s → StackNear s.data)))

/-- A `NeedsNear` instruction at directive `k` follows an `Establishes` instruction. -/
theorem pred_of_needsNear (hp : StackDisciplineX Host.prog) {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) (hn : NeedsNear i) :
    ∃ k' i', k = k' + 1 ∧ Host.prog[k']? = some (.instr i' : Directive) ∧ Establishes i' := by
  obtain ⟨-, hsub, -, -, hjmp⟩ := hp k i hk
  rcases hn with ⟨n, hn⟩ | hn
  · exact (hsub n hn).2
  · exact hjmp hn

/-- A `NeedsNear` instruction reached by falling through from directive `k`: directive `k`
establishes. -/
theorem establishes_of_atNeed (hp : StackDisciplineX Host.prog) {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) {s' : MachineState}
    (hpc : s'.pc = fallOf k) (h : AtNeed s') : Establishes i := by
  obtain ⟨k', i', hk', hneed, hpc'⟩ := h
  obtain ⟨k'', i'', rfl, hk'', hest⟩ := pred_of_needsNear hp hk' hneed
  have := eq_of_addrOf_eq_instr hk' hk'' ((fallOf_eq hk).symm.trans (hpc.symm.trans hpc'))
  have hkk : k = k'' := by omega
  subst hkk
  rw [hk] at hk''
  cases hk''
  exact hest

/-- No `NeedsNear` instruction sits at the address of a label. -/
theorem not_atNeed_label (hp : StackDisciplineX Host.prog) {j : Nat} {l : Kraken.Label}
    (hj : Host.prog[j]? = some (.label l : Directive)) {s' : MachineState}
    (hpc : s'.pc = Host.addrOf j) (h : AtNeed s') : False := by
  obtain ⟨k', i', hk', hneed, hpc'⟩ := h
  obtain ⟨k'', i'', rfl, hk'', -⟩ := pred_of_needsNear hp hk' hneed
  have := eq_of_addrOf_eq_instr hk' hk'' (hpc.symm.trans hpc')
  subst this
  rw [hj] at hk'
  cases hk'

omit [Host] in
/-- An `Establishes` instruction has an old kind that is a push, pop or access. -/
theorem not_establishesX {i : Instr} {κ : RspKind} (hκ : rspKindX i = .old κ)
    (h1 : κ ≠ .push) (h2 : κ ≠ .pop) (h3 : ∀ j, κ ≠ .access j) : ¬ Establishes i := by
  intro he
  have hne : rspKind i ≠ .other := by
    rcases he with h | h | ⟨j, h, -⟩ <;> rw [h] <;> exact nofun
  rw [rspKindX_of_ne hne] at hκ
  exact not_establishes (RspKindX.old.inj hκ) h1 h2 h3 he

omit [Host] in
/-- `rspKindX` agrees with `rspKind` on every kind other than `keep` and `other`. -/
theorem rspKind_of_rspKindX {i : Instr} {κ : RspKind} (h : rspKindX i = .old κ)
    (h1 : κ ≠ .keep) (h2 : κ ≠ .other) : rspKind i = κ := by
  by_cases ho : rspKind i = .other
  · rw [rspKindX_of_eq ho] at h
    rcases extraKind_cases i with e | e | e <;> rw [e] at h <;> cases h
    · exact absurd rfl h1
    · exact absurd rfl h2
  · exact RspKindX.old.inj ((rspKindX_of_ne ho).symm.trans h)

omit [Host] in
/-- `StackNear` survives a step that keeps `rsp` and the domain. -/
theorem stackNear_of_keep {d d' : MachineData} (h : StackNear d) (hk : Keep d d') :
    StackNear d' := by
  obtain ⟨a, ha, h1, h2⟩ := h
  exact ⟨a, (hk.2 a).mpr ha, by rw [rspOf, hk.1]; exact h1, by rw [rspOf, hk.1]; exact h2⟩

/-- Every class but `other` keeps the domain. -/
theorem kindPostX_domEq {k : Nat} {d : MachineData} {κ : RspKindX} {s' : MachineState}
    (h : KindPostX k d κ s') (hκ : κ ≠ .old .other) : DomEq d s'.data := by
  cases κ with
  | old κ => exact kindPost_domEq h fun e => hκ (congrArg RspKindX.old e)
  | jmpInd => exact fun a => (h.2 a)

/-- One step of the lift: every successor keeps the invariant and has a canonical pc and rsp. -/
theorem lift_stepX (hc : CodeFits) (hp : StackDisciplineX Host.prog)
    {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem}
    (hm : DomMargin m₀) :
    ∀ s Q, LiftInvX post m₀ s → ¬ post s → step1 Host.exe Host.gotSlot s Q →
      step1 Host.exe Host.gotSlot s (fun s' => LiftInvX post m₀ s' ∧ CanonSucc s') := by
  intro s Q ⟨hev, hdom, hst⟩ hn _
  have hst := hst.resolve_left hn
  have hms : DomMargin s.data.dmem := hm.of_domEq hdom
  obtain ⟨k, i, hk, hpc⟩ := pc_of_eventually hev hn
  obtain ⟨mid, hmid, hcont⟩ := eventually_inv hev hn
  rw [step1_eq_instrEffect hk hpc] at hmid ⊢
  refine Effects.all_imp (fun s' h => ?_) _
    (all_of_safe _ hmid (safe_kindX (k := k) (d := s.data) i))
  obtain ⟨hmid', hkind⟩ := h
  have hev' := hcont s' hmid'
  obtain ⟨hother, hsub, hadd, hlab, -⟩ := hp k i hk
  have hdeq := kindPostX_domEq hkind hother
  have hdom' : ∀ a, a ∈ s'.data.dmem ↔ a ∈ m₀ := fun a => (hdeq a).trans (hdom a)
  have hm' : DomMargin s'.data.dmem := hm.of_domEq hdom'
  by_cases hp' : post s'
  · exact ⟨⟨hev', hdom', Or.inl hp'⟩, hpost s' hp'⟩
  obtain ⟨k', i', hk', hpc'⟩ := pc_of_eventually hev' hp'
  have hcan : Canonical s'.pc.toBitVec := hpc' ▸ canonical_addrOf hc hk'
  suffices h : StackTop s'.data ∧ (AtNeed s' → StackNear s'.data) from
    ⟨⟨hev', hdom', Or.inr h⟩, hcan, h.1.canonical hm'⟩
  have nearOf : StackNear s'.data → StackTop s'.data ∧ (AtNeed s' → StackNear s'.data) :=
    fun h => ⟨h.top, fun _ => h⟩
  generalize hκ : rspKindX i = κx at hkind hother hsub hadd hlab
  cases κx with
  | jmpInd =>
    have hnear : StackNear s.data := hst.2 ⟨k, i, hk, Or.inr hκ, hpc⟩
    exact nearOf (stackNear_of_keep hnear hkind)
  | old κ =>
  have hkind : KindPost k s.data κ s' := hkind
  cases κ with
  | keep =>
    refine ⟨hst.1.of_keep hkind.2,
      fun hat => absurd (establishes_of_atNeed hp hk hkind.1 hat) ?_⟩
    exact not_establishesX hκ nofun nofun (fun _ => nofun)
  | branch l =>
    refine ⟨hst.1.of_keep hkind.2, fun hat => ?_⟩
    rcases hkind.1 with hf | hl
    · exact absurd (establishes_of_atNeed hp hk hf hat)
        (not_establishesX hκ nofun nofun (fun _ => nofun))
    · obtain ⟨j, hj, hlj⟩ := label_addr (hlab l (Or.inl rfl))
      exact (not_atNeed_label hp hj (hl.trans hlj) hat).elim
  | jmp l =>
    refine ⟨hst.1.of_keep hkind.2, fun hat => ?_⟩
    obtain ⟨j, hj, hlj⟩ := label_addr (hlab l (Or.inr rfl))
    exact (not_atNeed_label hp hj (hkind.1.trans hlj) hat).elim
  | push => exact nearOf (stackNear_of_mem ((hdeq _).mpr hkind.2.2.2))
  | call => exact nearOf (stackNear_of_mem ((hdeq _).mpr hkind.2.2))
  | pop => exact nearOf (stackNear_add8 hms hkind.2.2.1 hdeq hkind.2.2.2)
  | ret => exact nearOf (stackNear_add8 hms hkind.2.1 hdeq hkind.2.2)
  | subRsp n =>
    obtain ⟨a, ha, h1, h2⟩ := hst.2 ⟨k, i, hk, Or.inl ⟨n, hκ⟩, hpc⟩
    have hn12 := (hsub n rfl).1
    have hma := hms a ha
    have hr : (rspOf s'.data).toNat = (rspOf s.data).toNat - n.toBitVec.toNat := by
      rw [hkind.2.2, BitVec.toNat_sub_of_le]
      rw [BitVec.le_def]
      omega
    refine ⟨⟨a, (hdeq a).mpr ha, by omega⟩,
      fun hat => absurd (establishes_of_atNeed hp hk hkind.1 hat) ?_⟩
    exact not_establishesX hκ nofun nofun (fun _ => nofun)
  | addRsp n =>
    obtain ⟨i', hk1, hi'⟩ := hadd n rfl
    obtain ⟨mid'', hmid'', -⟩ := eventually_inv hev' hp'
    rw [step1_eq_instrEffect hk1 (hkind.1.trans (fallOf_eq hk))] at hmid''
    obtain ⟨x, -, hx⟩ := exists_of_all _
      (all_of_safe _ hmid'' (safe_kind (k := k + 1) (d := s'.data) i'))
    exact nearOf (stackNear_of_kind hm' hi' hx)
  | access j =>
    refine ⟨hst.1.of_keep hkind.2.1, fun hat => ?_⟩
    have hold : rspKind i = .access j := rspKind_of_rspKindX hκ nofun nofun
    obtain (h | h | ⟨j', h, hj'⟩) := establishes_of_atNeed hp hk hkind.1 hat <;> rw [hold] at h
    · cases h
    · cases h
    · cases h
      have hnear := stackNear_of_add_mem hms hj' hkind.2.2
      obtain ⟨a, ha, h1, h2⟩ := hnear
      have hr : rspOf s'.data = rspOf s.data := hkind.2.1.1
      exact ⟨a, (hkind.2.1.2 a).mpr ha, by rw [hr]; exact h1, by rw [hr]; exact h2⟩
  | other => exact absurd rfl hother

/-- **The lift over the extended discipline.** `eventually_step1C_of_step1` with
`StackDisciplineX` in place of `StackDiscipline`. -/
theorem eventually_step1C_of_step1X (hc : CodeFits) (hp : StackDisciplineX Host.prog)
    {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState}
    (hm : DomMargin s.data.dmem) (hnear : StackNear s.data)
    (hev : Eventually (step1 Host.exe Host.gotSlot) post s) : Eventually step1C post s :=
  eventually_step1C_of_inv_until (LiftInvX post s.data.dmem) (lift_stepX hc hp hpost hm) hev
    ⟨hev, fun _ => Iff.rfl, Or.inr ⟨hnear.top, fun _ => hnear⟩⟩

end Main

end KrakenRefinement.Ext.Lift
