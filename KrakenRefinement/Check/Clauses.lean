import KrakenRefinement.Statement.UserInit
import KrakenRefinement.Check.Map

/-!
# Bool checkers for the compiled clauses of `R`, `Frame`, `SameDom` and `Encodable`

Each checker decides one definition of `KrakenRefinement/Statement/Defs.lean` on concrete states
and comes with a soundness lemma `check … = true → Clause …`. The lockstep harness
(`test/lockstep3/`) evaluates these checkers (compiled, never in the kernel), so a passing run is
evidence for the frozen definitions themselves, not for a re-transcription of them (DESIGN §5.3,
reviews G-2, H-2).

The quantifiers of the definitions are discharged as follows.
* Over `Reg64` and `Register`: the explicit lists `allReg64` (here) and `allRegisters`
  (`Statement/UserInit.lean`), complete by `mem_allReg64` and `mem_allRegisters` (a `cases` over
  the constructors).
* Over the keys of Kraken's data memory (`MemAgree`, `Frame`, `SameDom`): a key list `L` that the
  checker proves complete with `coversB` (`Check/Map.lean`).
* Over directives (`CodeAt`, `CodeDisjoint`, `Encodable`): the directives `k < Host.prog.length`;
  beyond the program `codeBytes` is empty and `Host.prog[k]?` is `none`. `CodeAt` and
  `CodeDisjoint` are checked against `codeList E hints`, the list of every instruction byte with
  its address, which the harness computes once per layout.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Std

namespace KrakenRefinement.Check

/-! ## Finite enumerations -/

/-- Kraken's sixteen general-purpose registers. -/
def allReg64 : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem mem_allReg64 (r : Reg64) : r ∈ allReg64 := by
  cases r <;> simp [allReg64]

/-- Equality of model register values is decidable at every register. -/
instance decEqRegisterType : (r : Register) → DecidableEq (RegisterType r) := by
  intro r; cases r <;> infer_instance

instance (r : Register) : Decidable (Pinned r) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The register, flag and pc clauses -/

section State
variable [SailChoice]

/-- Decides `RegsAgree`. -/
def regsAgreeB (d : MachineData) (σ : XState) : Bool :=
  allReg64.all (fun r => gprGet? σ.regs r == some (d.regs.get64 r)) &&
    decide (σ.regs.get? .zmms = some (zmmVec d.zmms))

theorem regsAgree_of {d : MachineData} {σ : XState} (h : regsAgreeB d σ = true) :
    RegsAgree d σ := by
  simp only [regsAgreeB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨fun r => h.1 r (mem_allReg64 r), h.2⟩

/-- Decides `FlagsAgree`. -/
def flagsAgreeB (d : MachineData) (σ : XState) : Bool :=
  match (σ.regs.get? .rflags : Option (BitVec 32)) with
  | some f => f[0] == d.status.cf && f[2] == d.status.pf && f[4] == d.status.af &&
      f[6] == d.status.zf && f[7] == d.status.sf && f[11] == d.status.of && f[10] == d.df
  | none => false

theorem flagsAgree_of {d : MachineData} {σ : XState} (h : flagsAgreeB d σ = true) :
    FlagsAgree d σ := by
  unfold flagsAgreeB at h
  split at h
  · next f hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨f, hf, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · exact absurd h Bool.false_ne_true

/-- Decides `PcAgree`. -/
def pcAgreeB (s : MachineState) (σ : XState) : Bool :=
  decide (σ.regs.get? .rip = some s.pc.toBitVec) && decide (Canonical s.pc.toBitVec)

theorem pcAgree_of {s : MachineState} {σ : XState} (h : pcAgreeB s σ = true) : PcAgree s σ := by
  simp only [pcAgreeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-! ## Memory -/

/-- Decides `MemAgree m xm`, given a list `L` of the keys of `m` (checked complete). -/
def memAgreeB (L : List (BitVec 64)) (m : DataMem) (xm : ExtHashMap Nat (BitVec 8)) : Bool :=
  coversB L m && L.all fun a => match m[a]? with
    | some v => decide (Canonical a) && xm[memKey a]? == some v.toBitVec
    | none => true

omit [SailChoice] in
theorem memAgree_of {L : List (BitVec 64)} {m : DataMem} {xm : ExtHashMap Nat (BitVec 8)}
    (h : memAgreeB L m xm = true) : MemAgree m xm := by
  simp only [memAgreeB, Bool.and_eq_true, List.all_eq_true] at h
  intro a v hv
  have ha : a ∈ L := mem_of_coversB h.1 (ExtHashMap.isSome_getElem?_iff_mem.mp (by simp [hv]))
  have := h.2 a ha
  rw [hv] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

/-! ## UserMode64 -/

/-- Decides `UserMode64`. -/
def userMode64B (σ : XState) : Bool :=
  allRegisters.all (fun r => !decide (Pinned r) || decide (σ.regs.get? r = some (userInitVal r))) &&
  (match (σ.regs.get? .msrs : Option (Vector (BitVec 64) 7)) with
    | some m => m[0] == 0xD01
    | none => false) &&
  (match (σ.regs.get? .seg_hidden_bases : Option (Vector (BitVec 64) 6)) with
    | some b => b[0] == 0 && b[1] == 0 && b[2] == 0 && b[3] == 0
    | none => false) &&
  (match (σ.regs.get? .rflags : Option (BitVec 32)) with
    | some f => f[1] == true && f[8] == false && f[18] == false
    | none => false)

theorem userMode64_of {σ : XState} (h : userMode64B σ = true) : UserMode64 σ := by
  unfold userMode64B at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp, hm⟩, hb⟩, hf⟩ := h
  refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
  · have := List.all_eq_true.mp hp r (mem_allRegisters r)
    simpa [hr] using this
  · split at hm
    · next m hm' => exact ⟨m, hm', by simpa using hm⟩
    · exact absurd hm Bool.false_ne_true
  · split at hb
    · next b hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact ⟨b, hb', hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
    · exact absurd hb Bool.false_ne_true
  · split at hf
    · next f hf' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      exact ⟨f, hf', hf.1.1, hf.1.2, hf.2⟩
    · exact absurd hf Bool.false_ne_true

end State

/-! ## Code: `codeList`, `CodeAt`, `CodeDisjoint`, `Encodable` -/

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- Every instruction byte of the program with its address: `(byteAddr k j, (codeBytes k)[j])`. -/
def codeList : List (BitVec 64 × UInt8) :=
  (List.range Host.prog.length).flatMap fun k =>
    let bs := codeBytes E hints k
    (List.range bs.length).map fun j => (byteAddr k j, bs.getD j 0)

theorem codeBytes_eq_nil_of_le {k : Nat} (hk : Host.prog.length ≤ k) : codeBytes E hints k = [] := by
  unfold codeBytes
  rw [List.getElem?_eq_none hk]

/-- Every instruction byte is listed in `codeList`. -/
theorem mem_codeList {k j : Nat} (h : j < (codeBytes E hints k).length) :
    (byteAddr k j, (codeBytes E hints k)[j]) ∈ codeList E hints := by
  have hk : k < Host.prog.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [codeBytes_eq_nil_of_le E hints hle] at h
    exact Nat.not_lt_zero _ h
  simp only [codeList, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, hk, j, h, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩

/-- Decides `CodeAt` from the byte list `cl` (the harness passes `codeList E hints`). -/
def codeAtB [SailChoice] (cl : List (BitVec 64 × UInt8)) (σ : XState) : Bool :=
  cl.all fun (a, b) => σ.mem[memKey a]? == some b.toBitVec

theorem codeAt_of [SailChoice] {σ : XState} (h : codeAtB (codeList E hints) σ = true) :
    CodeAt E hints σ := by
  intro k j hj
  have := List.all_eq_true.mp h _ (mem_codeList E hints hj)
  simpa using this

/-- Decides `CodeDisjoint` from the byte list `cl`. -/
def codeDisjointB (cl : List (BitVec 64 × UInt8)) (m : DataMem) : Bool :=
  cl.all fun (a, _) => !m.contains a

theorem codeDisjoint_of {m : DataMem} (h : codeDisjointB (codeList E hints) m = true) :
    CodeDisjoint E hints m := by
  intro k j hj hm
  have := List.all_eq_true.mp h _ (mem_codeList E hints hj)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact absurd (ExtHashMap.mem_iff_contains.mp hm) (by simp [this])

/-- Decides `CodeFits`. -/
def codeFitsB : Bool :=
  (List.range Host.prog.length).all fun k => match Host.prog[k]? with
    | some (.instr _) => (List.range (Host.layout.instrSize k + 1)).all fun j => decide (Canonical (byteAddr k j))
    | _ => true

theorem codeFits_of (h : codeFitsB = true) : CodeFits := by
  intro k i hk j hj
  have hlt : k < Host.prog.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [List.getElem?_eq_none hle] at hk
    cases hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hlt)
  rw [hk] at this
  simpa using List.all_eq_true.mp this j (List.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Decides `Encodable E hints`. -/
def encodableB : Bool :=
  (List.range Host.prog.length).all (fun k => match Host.prog[k]? with
    | some (.instr i) => match E.encode inferInstance (ctxAt E hints k) i with
      | some bs => bs.length == Host.layout.instrSize k
      | none => false
    | _ => true) && codeFitsB

theorem encodable_of (h : encodableB E hints = true) : Encodable E hints := by
  simp only [encodableB, Bool.and_eq_true] at h
  refine ⟨fun k i hk => ?_, codeFits_of h.2⟩
  have hlt : k < Host.prog.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [List.getElem?_eq_none hle] at hk
    cases hk
  have := List.all_eq_true.mp h.1 k (List.mem_range.mpr hlt)
  rw [hk] at this
  simp only at this
  split at this
  · next bs hbs => exact ⟨bs, hbs, by simpa using this⟩
  · exact absurd this Bool.false_ne_true

end Code

/-! ## R, Frame, SameDom, CanonSucc -/

section Rel
variable [Host] [SailChoice] (E : Encoder) (hints : Nat → E.Hint)

/-- Decides `R E hints s σ`. `L` must list the keys of `s.data.dmem` (checked), and `cl` is the
instruction-byte list (the soundness lemma takes `cl = codeList E hints`). -/
def checkR (cl : List (BitVec 64 × UInt8)) (L : List (BitVec 64)) (s : MachineState) (σ : XState) :
    Bool :=
  regsAgreeB s.data σ && flagsAgreeB s.data σ && pcAgreeB s σ && memAgreeB L s.data.dmem σ.mem &&
    codeAtB cl σ && codeDisjointB cl s.data.dmem && userMode64B σ

/-- **Soundness of the R checker.** -/
theorem r_of_checkR {L : List (BitVec 64)} {s : MachineState} {σ : XState}
    (h : checkR (codeList E hints) L s σ = true) : R E hints s σ := by
  simp only [checkR, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hr, hf⟩, hp⟩, hm⟩, hc⟩, hd⟩, hu⟩ := h
  exact ⟨regsAgree_of hr, flagsAgree_of hf, pcAgree_of hp, memAgree_of hm, codeAt_of E hints hc,
    codeDisjoint_of E hints hd, userMode64_of hu⟩

end Rel

section Frame
variable [SailChoice]

/-- Decides `Frame s σ σ'`, given a list `L` of keys of `s.data.dmem` (every element is checked
to be a key; completeness is not needed). -/
def frameB (L : List (BitVec 64)) (s : MachineState) (σ σ' : XState) : Bool :=
  L.all (fun a => s.data.dmem.contains a) &&
  eraseAll σ'.mem (L.map memKey) == eraseAll σ.mem (L.map memKey) &&
  allRegisters.all (fun r => tracked r || decide (σ'.regs.get? r = σ.regs.get? r)) &&
  (match (σ.regs.get? .rflags : Option (BitVec 32)), (σ'.regs.get? .rflags : Option (BitVec 32)) with
    | some f, some f' => f &&& ~~~flagMask == f' &&& ~~~flagMask
    | _, _ => false)

/-- **Soundness of the Frame checker.** -/
theorem frame_of {L : List (BitVec 64)} {s : MachineState} {σ σ' : XState}
    (h : frameB L s σ σ' = true) : Frame s σ σ' := by
  unfold frameB at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hL, hm⟩, hr⟩, hf⟩ := h
  refine ⟨fun k hk => ?_, fun r hr' => ?_, ?_⟩
  · refine getElem?_eq_of_eraseAll_eq hm fun hkL => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hkL
    exact hk a (ExtHashMap.mem_iff_contains.mpr (hL a ha)) rfl
  · have := hr r (mem_allRegisters r)
    simp only [Tracked] at hr'
    simpa [hr'] using this
  · split at hf
    · next f f' h1 h2 => exact ⟨f, f', h1, h2, by simpa using hf⟩
    · exact absurd hf Bool.false_ne_true

end Frame

/-- Decides `SameDom s s'`, given a list `L` of the keys of both (checked complete for both). -/
def sameDomB (L : List (BitVec 64)) (s s' : MachineState) : Bool :=
  coversB L s.data.dmem && coversB L s'.data.dmem &&
    L.all (fun a => s.data.dmem.contains a && s'.data.dmem.contains a)

/-- **Soundness of the SameDom checker.** -/
theorem sameDom_of {L : List (BitVec 64)} {s s' : MachineState} (h : sameDomB L s s' = true) :
    SameDom s s' := by
  simp only [sameDomB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro a
  constructor
  · intro ha
    exact ExtHashMap.mem_iff_contains.mpr (h3 a (mem_of_coversB h2 ha)).1
  · intro ha
    exact ExtHashMap.mem_iff_contains.mpr (h3 a (mem_of_coversB h1 ha)).2

end KrakenRefinement.Check
