import KrakenRefinement.Lift.Kinds

/-!
# From Kraken's `step1` to `step1C`, for every program that keeps a stack discipline

The headline's premise is `Eventually step1C post s`: Kraken's step with every successor at a
canonical pc and rsp (`CanonSucc`). leanVM proves `Eventually (step1 Host.exe Host.gotSlot) post s`.
`eventually_step1C_of_step1` turns the second into the first, for every `Host`, under:

* `CodeFits` (half of `Encodable`, already a headline hypothesis): every instruction address is
  canonical. A state that has not reached `post` must take a real step, so its pc is the address
  of an instruction (`pc_of_eventually`); that gives the pc half of `CanonSucc` without any
  invariant.
* `post s' → CanonSucc s'`: the states where the run stops have a canonical pc and rsp. For a
  leanVM function this is a canonical return address and `rsp_entry + 8`.
* `DomMargin`: every mapped byte `a` has `2^13 ≤ a < 2^47 - 2^12` (Linux: `mmap_min_addr` keeps
  the bottom 64 KiB unmapped, and the top page below `2^47` is never mapped).
* `StackNear s`: at the start, `rsp` is within 4 KiB of a mapped byte (at a function entry it
  points at the return address).
* `StackDiscipline Host.prog`, a syntactic condition decided per program (`stackCheck`): every
  instruction is classified by `rspKind` (no `other`); every `sub $n, %rsp` has `n ≤ 2^12` and
  directly follows an instruction that accesses memory near `rsp` (`Establishes`: `push`, `pop`,
  or a `mov`/`cmp` at `j(%rsp)` with `0 ≤ j ≤ 2^12`); every `add $n, %rsp` is directly followed
  by such an instruction or `ret`; every label a `jcc` or `jmp` names is defined.

The rsp half is an invariant: `rsp` is at most 4 KiB above a mapped byte (`StackTop`), hence
below `2^47` and canonical. Pushes, pops, calls and returns touch memory at the new or old `rsp`;
other instructions keep `rsp`, except `sub` and `add` of an immediate. A `sub` lowers `rsp` by at
most 4 KiB from a state where `rsp` was just used to access memory (`StackNear`), so it cannot
wrap below zero. After an `add`, the next instruction accesses memory near `rsp`, so a successor
that has not reached `post` has `rsp` near a mapped byte. The `sub` rule is checked
syntactically: the instruction before it is an access and no label sits at its address, so
control reaches it only by falling through.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Lift

open Sim

/-! ## Specification -/

/-- Every mapped byte is at least `2^13` and at most `2^47 - 2^12 - 1`. -/
def DomMargin (m : DataMem) : Prop := ∀ a ∈ m, 2 ^ 13 ≤ a.toNat ∧ a.toNat + 2 ^ 12 < 2 ^ 47

/-- `rsp` is within 4 KiB of a mapped byte. -/
def StackNear (d : MachineData) : Prop :=
  ∃ a ∈ d.dmem, (rspOf d).toNat ≤ a.toNat + 2 ^ 12 ∧ a.toNat ≤ (rspOf d).toNat + 2 ^ 12

/-- `rsp` is at most 4 KiB above a mapped byte. -/
def StackTop (d : MachineData) : Prop := ∃ a ∈ d.dmem, (rspOf d).toNat ≤ a.toNat + 2 ^ 12

/-- An instruction after which `rsp` is near a byte it has just accessed. -/
def Establishes (i : Instr) : Prop :=
  rspKind i = .push ∨ rspKind i = .pop ∨
    ∃ j, rspKind i = .access j ∧ j.toBitVec.toNat ≤ 2 ^ 12

/-- The stack discipline of a program (DESIGN-level condition G4a; decided by `stackCheck`). -/
def StackDiscipline (p : Program) : Prop :=
  ∀ k i, p[k]? = some (.instr i : Directive) →
    rspKind i ≠ .other ∧
    (∀ n, rspKind i = .subRsp n → n.toBitVec.toNat ≤ 2 ^ 12 ∧
      ∃ k' i', k = k' + 1 ∧ p[k']? = some (.instr i' : Directive) ∧ Establishes i') ∧
    (∀ n, rspKind i = .addRsp n → ∃ i', p[k + 1]? = some (.instr i' : Directive) ∧
      (Establishes i' ∨ rspKind i' = .ret)) ∧
    (∀ l, (rspKind i = .branch l ∨ rspKind i = .jmp l) →
      ∃ j : Nat, p[j]? = some (.label l : Directive))

/-! ## Proof helpers -/

section Helpers

/- A copy of `Programs.canonical_of_lt` (`Programs/Layout.lean`): the generic lift does not
import the `Programs` layer. -/
private theorem canonical_of_lt' {x : BitVec 64} (h : x.toNat < 2 ^ 47) : Canonical x := by
  unfold Canonical
  have hmsb : (x.setWidth 48).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, decide_eq_false_iff_not, Nat.not_le]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem StackNear.top {d : MachineData} (h : StackNear d) : StackTop d :=
  let ⟨a, ha, h1, _⟩ := h; ⟨a, ha, h1⟩

theorem StackTop.canonical {d : MachineData} (hm : DomMargin d.dmem) (h : StackTop d) :
    Canonical (rspOf d) := by
  obtain ⟨a, ha, h1⟩ := h
  have := hm a ha
  exact canonical_of_lt' (by omega)

theorem DomMargin.of_domEq {m m' : DataMem} (h : DomMargin m) (he : ∀ a, a ∈ m' ↔ a ∈ m) :
    DomMargin m' := fun a ha => h a ((he a).mp ha)

/-- A mapped `rsp` is near itself. -/
theorem stackNear_of_mem {d : MachineData} (h : rspOf d ∈ d.dmem) : StackNear d :=
  ⟨_, h, by omega, by omega⟩

end Helpers

section Host
variable [Host]

/-- `Eventually` is stable under `step1` from a state that has not reached `post`. -/
theorem eventually_inv {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe Host.gotSlot) post s) (hn : ¬ post s) :
    ∃ mid, step1 Host.exe Host.gotSlot s mid ∧ ∀ x, mid x → Eventually (step1 Host.exe Host.gotSlot) post x := by
  cases h with
  | done _ hp => exact absurd hp hn
  | step _ mid hs hm => exact ⟨mid, hs, hm⟩

/-- A state that has not reached `post` but eventually does sits at an instruction. -/
theorem pc_of_eventually {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe Host.gotSlot) post s) (hn : ¬ post s) :
    ∃ k i, Host.prog[k]? = some (.instr i : Directive) ∧ s.pc = Host.addrOf k := by
  induction h with
  | done _ hp => exact absurd hp hn
  | step s mid hstep _ ih =>
    by_cases hz : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0
    · rw [step1_eq_of_forall_size_eq_zero hz] at hstep
      exact ih s hstep hn
    · obtain ⟨c, hc, hpos⟩ : ∃ c ∈ Host.exe.directivesAtAddress s.pc, c.size ≠ 0 := by
        simpa using hz
      obtain ⟨k, hck, hpc⟩ := Glue.exists_index_of_mem_directivesAtAddress hc
      obtain ⟨dir, hdir, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hck)
      cases dir with
      | instr i => exact ⟨k, i, hdir, hpc.symm⟩
      | label l => exact absurd (Host.size_label hdir) hpos
      | byteArray bs =>
        rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
        have hne : bs.isEmpty = false := by
          have := Host.size_byteArray hdir ▸ hpos
          simpa [ByteArray.isEmpty] using this
        simp only [Directive.interp, hne, Bool.false_eq_true, ↓reduceIte, Effects.All] at hstep
      | word n e =>
        have hn : n ≠ 0 := Host.size_word hdir ▸ hpos
        rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
        simp only [Directive.interp, Effects.All] at hstep

/-- The address of an instruction is canonical under `CodeFits`. -/
theorem canonical_addrOf (hc : CodeFits) {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) : Canonical (Host.addrOf k).toBitVec := by
  have := hc k i hk 0 (Nat.zero_le _)
  simpa [byteAddr] using this

/-- No other directive shares the address of an instruction whose predecessor is an
instruction. -/
theorem eq_of_addrOf_eq_instr {j k : Nat} {i i' : Instr}
    (hk : Host.prog[k + 1]? = some (.instr i : Directive))
    (hk' : Host.prog[k]? = some (.instr i' : Directive))
    (h : Host.addrOf j = Host.addrOf (k + 1)) : j = k + 1 := by
  have hs := Host.sizeBefore_eq_of_addrOf_eq h
  have e1 : Host.exe.program[k + 1]? = some ⟨.instr i, Host.layout.instrSize (k + 1)⟩ := by
    rw [Host.exe_getElem?_of hk, Host.size_instr hk]
  have e2 : Host.exe.program[k]? = some ⟨.instr i', Host.layout.instrSize k⟩ := by
    rw [Host.exe_getElem?_of hk', Host.size_instr hk']
  have h1 := Host.exe.sizeBefore_succ e1
  have h2 := Host.exe.sizeBefore_succ e2
  have p1 := Host.layout.instrSize_pos (k + 1)
  have p2 := Host.layout.instrSize_pos k
  rcases Nat.lt_trichotomy j (k + 1) with hlt | heq | hgt
  · have := Host.exe.sizeBefore_mono (show j ≤ k by omega)
    simp only at h1 h2
    omega
  · exact heq
  · have := Host.exe.sizeBefore_mono (show k + 1 + 1 ≤ j by omega)
    simp only at h1 h2
    omega

omit [Host] in
private theorem exists_least {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k < j, ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ k < n, P k
    · obtain ⟨k, hk, hpk⟩ := hm
      obtain ⟨j, hj, h1, h2⟩ := ih k hk hpk
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨n, Nat.le_refl _, h, fun k hk hp => hm ⟨k, hk, hp⟩⟩

/-- A defined label resolves to the address of a `.label` directive. -/
theorem label_addr {l : Kraken.Label}
    (h : ∃ j : Nat, Host.prog[j]? = some (.label l : Directive)) :
    ∃ j : Nat, Host.prog[j]? = some (.label l : Directive) ∧
      label! l = Host.addrOf j := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, -, hj, hmin⟩ :=
    exists_least (P := fun j => Host.prog[j]? = some (.label l : Directive)) hn
  exact ⟨j, hj, label_eq_addrOf hj hmin⟩

/-- The fall-through address of directive `k` is the address of directive `k + 1`. -/
theorem fallOf_eq {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) :
    fallOf k = Host.addrOf (k + 1) := by
  rw [Host.addrOf_succ hk, Host.size_instr hk]; rfl

end Host

/-! ## The invariant and one step -/

section Main
variable [Host]

/-- The pc is at a `sub $n, %rsp`. -/
def AtSub (s : MachineState) : Prop :=
  ∃ k i n, Host.prog[k]? = some (.instr i : Directive) ∧ rspKind i = .subRsp n ∧
    s.pc = Host.addrOf k

/-- The invariant of the lift, relative to the start domain `m₀`. -/
def LiftInv (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop :=
  Eventually (step1 Host.exe Host.gotSlot) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧
    (post s ∨ (StackTop s.data ∧ (AtSub s → StackNear s.data)))

theorem kindPost_domEq {k : Nat} {d : MachineData} {κ : RspKind} {s' : MachineState}
    (h : KindPost k d κ s') (hκ : κ ≠ .other) : DomEq d s'.data := by
  cases κ with
  | keep | branch | jmp => exact h.2.2
  | access => exact h.2.1.2
  | push | pop | subRsp | addRsp => exact h.2.1
  | call | ret => exact h.1
  | other => exact absurd rfl hκ

omit [Host] in
theorem StackTop.of_keep {d d' : MachineData} (h : StackTop d) (hk : Keep d d') : StackTop d' := by
  obtain ⟨a, ha, h1⟩ := h
  exact ⟨a, (hk.2 a).mpr ha, by rw [rspOf, hk.1]; exact h1⟩

/-- A `sub` reached by falling through from directive `k`: directive `k` establishes. -/
theorem establishes_of_atSub (hp : StackDiscipline Host.prog) {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) {s' : MachineState}
    (hpc : s'.pc = fallOf k) (h : AtSub s') : Establishes i := by
  obtain ⟨k', i', n, hk', hκ, hpc'⟩ := h
  obtain ⟨-, k'', i'', rfl, hk'', hest⟩ := (hp k' i' hk').2.1 n hκ
  have := eq_of_addrOf_eq_instr hk' hk'' ((fallOf_eq hk).symm.trans (hpc.symm.trans hpc'))
  have hkk : k = k'' := by omega
  subst hkk
  rw [hk] at hk''
  cases hk''
  exact hest

/-- No `sub` sits at the address of a label. -/
theorem not_atSub_label (hp : StackDiscipline Host.prog) {j : Nat} {l : Kraken.Label}
    (hj : Host.prog[j]? = some (.label l : Directive)) {s' : MachineState}
    (hpc : s'.pc = Host.addrOf j) (h : AtSub s') : False := by
  obtain ⟨k', i', n, hk', hκ, hpc'⟩ := h
  obtain ⟨-, k'', i'', rfl, hk'', -⟩ := (hp k' i' hk').2.1 n hκ
  have := eq_of_addrOf_eq_instr hk' hk'' (hpc.symm.trans hpc')
  subst this
  rw [hj] at hk'
  cases hk'

omit [Host] in
theorem not_establishes {i : Instr} {κ : RspKind} (hκ : rspKind i = κ)
    (h1 : κ ≠ .push) (h2 : κ ≠ .pop) (h3 : ∀ j, κ ≠ .access j) : ¬ Establishes i := by
  rintro (h | h | ⟨j, h, -⟩) <;> rw [hκ] at h
  · exact h1 h
  · exact h2 h
  · exact h3 j h

omit [Host] in
/-- `rsp + 8` from a mapped `rsp` is near it. -/
theorem stackNear_add8 {d d' : MachineData} (hm : DomMargin d.dmem) (hmem : rspOf d ∈ d.dmem)
    (hdom : DomEq d d') (hr : rspOf d' = rspOf d + 8) : StackNear d' := by
  have := hm _ hmem
  have h8 : (rspOf d').toNat = (rspOf d).toNat + 8 := by
    rw [hr, BitVec.toNat_add]
    have : (8 : BitVec 64).toNat = 8 := rfl
    rw [this]
    omega
  exact ⟨_, (hdom _).mpr hmem, by omega, by omega⟩

omit [Host] in
/-- `rsp + j` mapped, with `j ≤ 2^12`: `rsp` is near it. -/
theorem stackNear_of_add_mem {d : MachineData} (hm : DomMargin d.dmem) {j : BitVec 64}
    (hj : j.toNat ≤ 2 ^ 12) (hmem : rspOf d + j ∈ d.dmem) : StackNear d := by
  have hma := hm _ hmem
  have hsum : (rspOf d + j).toNat = (rspOf d).toNat + j.toNat := by
    rw [BitVec.toNat_add] at hma ⊢
    rcases Nat.lt_or_ge ((rspOf d).toNat + j.toNat) (2 ^ 64) with hlt | hge
    · exact Nat.mod_eq_of_lt hlt
    · have := (rspOf d).isLt
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hma
      omega
  exact ⟨_, hmem, by omega, by omega⟩

omit [Host] in
/-- `rsp - 8` mapped: `rsp` is near it. -/
theorem stackNear_of_sub8_mem {d : MachineData} (hm : DomMargin d.dmem)
    (hmem : rspOf d - 8 ∈ d.dmem) : StackNear d := by
  have hma := hm _ hmem
  have : (rspOf d).toNat = (rspOf d - 8).toNat + 8 := by
    rw [BitVec.toNat_sub] at hma ⊢
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8] at hma ⊢
    have := (rspOf d).isLt
    omega
  exact ⟨_, hmem, by omega, by omega⟩

/-- A successful step of an instruction that `Establishes` (or a `ret`) from data `d`: `rsp` is
near a mapped byte of `d`. -/
theorem stackNear_of_kind {k : Nat} {i : Instr} {d : MachineData} (hm : DomMargin d.dmem)
    (hi : Establishes i ∨ rspKind i = .ret) {s'' : MachineState}
    (h : KindPost k d (rspKind i) s'') : StackNear d := by
  rcases hi with (hκ | hκ | ⟨j, hκ, hj⟩) | hκ <;> rw [hκ] at h
  · exact stackNear_of_sub8_mem hm (h.2.2.1 ▸ h.2.2.2)
  · exact stackNear_of_mem h.2.2.1
  · exact stackNear_of_add_mem hm hj h.2.2
  · exact stackNear_of_mem h.2.1

/-- One step of the lift: every successor keeps the invariant and has a canonical pc and rsp. -/
theorem lift_step (hc : CodeFits) (hp : StackDiscipline Host.prog) {post : MachineState → Prop}
    (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem} (hm : DomMargin m₀) :
    ∀ s Q, LiftInv post m₀ s → ¬ post s → step1 Host.exe Host.gotSlot s Q →
      step1 Host.exe Host.gotSlot s (fun s' => LiftInv post m₀ s' ∧ CanonSucc s') := by
  intro s Q ⟨hev, hdom, hst⟩ hn _
  have hst := hst.resolve_left hn
  have hms : DomMargin s.data.dmem := hm.of_domEq hdom
  obtain ⟨k, i, hk, hpc⟩ := pc_of_eventually hev hn
  obtain ⟨mid, hmid, hcont⟩ := eventually_inv hev hn
  rw [step1_eq_instrEffect hk hpc] at hmid ⊢
  refine Effects.all_imp (fun s' h => ?_) _
    (all_of_safe _ hmid (safe_kind (k := k) (d := s.data) i))
  obtain ⟨hmid', hkind⟩ := h
  have hev' := hcont s' hmid'
  obtain ⟨hother, hsub, hadd, hlab⟩ := hp k i hk
  have hdeq := kindPost_domEq hkind hother
  have hdom' : ∀ a, a ∈ s'.data.dmem ↔ a ∈ m₀ := fun a => (hdeq a).trans (hdom a)
  have hm' : DomMargin s'.data.dmem := hm.of_domEq hdom'
  by_cases hp' : post s'
  · exact ⟨⟨hev', hdom', Or.inl hp'⟩, hpost s' hp'⟩
  obtain ⟨k', i', hk', hpc'⟩ := pc_of_eventually hev' hp'
  have hcan : Canonical s'.pc.toBitVec := hpc' ▸ canonical_addrOf hc hk'
  suffices h : StackTop s'.data ∧ (AtSub s' → StackNear s'.data) from
    ⟨⟨hev', hdom', Or.inr h⟩, hcan, h.1.canonical hm'⟩
  have nearOf : StackNear s'.data → StackTop s'.data ∧ (AtSub s' → StackNear s'.data) :=
    fun h => ⟨h.top, fun _ => h⟩
  generalize hκ : rspKind i = κ at hkind hother hsub hadd hlab
  cases κ with
  | keep =>
    refine ⟨hst.1.of_keep hkind.2,
      fun hat => absurd (establishes_of_atSub hp hk hkind.1 hat) ?_⟩
    exact not_establishes hκ nofun nofun (fun _ => nofun)
  | branch l =>
    refine ⟨hst.1.of_keep hkind.2, fun hat => ?_⟩
    rcases hkind.1 with hf | hl
    · exact absurd (establishes_of_atSub hp hk hf hat)
        (not_establishes hκ nofun nofun (fun _ => nofun))
    · obtain ⟨j, hj, hlj⟩ := label_addr (hlab l (Or.inl rfl))
      exact (not_atSub_label hp hj (hl.trans hlj) hat).elim
  | jmp l =>
    refine ⟨hst.1.of_keep hkind.2, fun hat => ?_⟩
    obtain ⟨j, hj, hlj⟩ := label_addr (hlab l (Or.inr rfl))
    exact (not_atSub_label hp hj (hkind.1.trans hlj) hat).elim
  | push => exact nearOf (stackNear_of_mem ((hdeq _).mpr hkind.2.2.2))
  | call => exact nearOf (stackNear_of_mem ((hdeq _).mpr hkind.2.2))
  | pop => exact nearOf (stackNear_add8 hms hkind.2.2.1 hdeq hkind.2.2.2)
  | ret => exact nearOf (stackNear_add8 hms hkind.2.1 hdeq hkind.2.2)
  | subRsp n =>
    obtain ⟨a, ha, h1, h2⟩ := hst.2 ⟨k, i, n, hk, hκ, hpc⟩
    have hn12 := (hsub n rfl).1
    have hma := hms a ha
    have hr : (rspOf s'.data).toNat = (rspOf s.data).toNat - n.toBitVec.toNat := by
      rw [hkind.2.2, BitVec.toNat_sub_of_le]
      rw [BitVec.le_def]
      omega
    refine ⟨⟨a, (hdeq a).mpr ha, by omega⟩,
      fun hat => absurd (establishes_of_atSub hp hk hkind.1 hat) ?_⟩
    exact not_establishes hκ nofun nofun (fun _ => nofun)
  | addRsp n =>
    obtain ⟨i', hk1, hi'⟩ := hadd n rfl
    obtain ⟨mid'', hmid'', -⟩ := eventually_inv hev' hp'
    rw [step1_eq_instrEffect hk1 (hkind.1.trans (fallOf_eq hk))] at hmid''
    obtain ⟨x, -, hx⟩ := exists_of_all _
      (all_of_safe _ hmid'' (safe_kind (k := k + 1) (d := s'.data) i'))
    exact nearOf (stackNear_of_kind hm' hi' hx)
  | access j =>
    refine ⟨hst.1.of_keep hkind.2.1, fun hat => ?_⟩
    obtain (h | h | ⟨j', h, hj'⟩) := establishes_of_atSub hp hk hkind.1 hat <;> rw [hκ] at h
    · cases h
    · cases h
    · cases h
      have hnear := stackNear_of_add_mem hms hj' hkind.2.2
      obtain ⟨a, ha, h1, h2⟩ := hnear
      have hr : rspOf s'.data = rspOf s.data := hkind.2.1.1
      exact ⟨a, (hkind.2.1.2 a).mpr ha, by rw [hr]; exact h1, by rw [hr]; exact h2⟩
  | other => exact absurd rfl hother

/-- **The lift.** Kraken's own `Eventually (step1 Host.exe Host.gotSlot) post s` gives the headline's premise
`Eventually step1C post s`, for every host whose code is canonical and whose program keeps the
stack discipline, from a start state whose `rsp` is near a mapped byte of a domain with the
Linux margins, when `post` states have a canonical pc and rsp. -/
theorem eventually_step1C_of_step1 (hc : CodeFits) (hp : StackDiscipline Host.prog)
    {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState}
    (hm : DomMargin s.data.dmem) (hnear : StackNear s.data)
    (hev : Eventually (step1 Host.exe Host.gotSlot) post s) : Eventually step1C post s :=
  eventually_step1C_of_inv_until (LiftInv post s.data.dmem) (lift_step hc hp hpost hm) hev
    ⟨hev, fun _ => Iff.rfl, Or.inr ⟨hnear.top, fun _ => hnear⟩⟩

end Main

end KrakenRefinement.Lift
