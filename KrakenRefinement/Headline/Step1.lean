import KrakenRefinement.Headline
import KrakenRefinement.Headline.Lift
import KrakenRefinement.Lift.Check
import KrakenRefinement.Check.Clauses

/-!
# The headline from Kraken's own `step1`

`headline` takes `Eventually step1C post s`, Kraken's `step1` with every successor required to
have a canonical pc and rsp. leanVM's proofs give `Eventually (step1 Host.exe Host.gotSlot) post s`.
`eventually_step1C_of_step1` (`Lift/Step1.lean`) lifts the second to the first for every program
that passes a syntactic check and every start state that a Linux process can be in:

* `StackDiscipline Host.prog`: every instruction moves `rsp` only by push, pop, call, ret or an
  immediate `sub`/`add`; a `sub $n, %rsp` (`n ≤ 4096`) directly follows a push, pop or `rsp`-based
  access, and an `add $n, %rsp` is directly followed by one or by `ret`; every branch target is a
  defined label. Decided by `stackCheck`.
* `post s' → CanonSucc s'`: the postcondition itself has a canonical pc and rsp.
* `DomMargin s.data.dmem`: every mapped byte is in `[2^13, 2^47 - 2^12)`.
* `StackNear s.data`: `rsp` is within 4 KiB of a mapped byte.

`RefinementStep1For` is `RefinementFor` with that premise and these hypotheses;
`headline_step1` proves it from `headline`. `headline_ret` takes the postcondition of a leanVM
`Spec` verbatim (return to a canonical address with `rsp` 8 above a mapped entry `rsp`).

Non-vacuity: `stackCheck` holds, by kernel evaluation, on the eight vendored function bodies,
on `sixHost`'s program and on the six single-function host programs (`stack_*`); all hypotheses
hold on the leaf of `Statement/Witness.lean` (`leaf_eventually_step1C_generic` re-derives its
`step1C` run from the plain `step1` run) and on the six start states of `Programs/Start.lean`
(`start_lift_hyps`, with `sixHost_progIn` and `six_encodable`). Necessity, on the leaf:
`lift_needs_canonPost` and `lift_needs_margin` are runs Kraken proves under `step1` but not under
`step1C` when the canonical postcondition or the margin is dropped and everything else holds.
Evidence, and the necessity arguments for the other hypotheses: `doc/evidence/lift.md`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Lift

namespace KrakenRefinement

/-! ## Statement -/

/-- `RefinementFor` with Kraken's plain `step1` premise, under the stack discipline, a
canonical postcondition, the address-space margin and a stack pointer near mapped memory. -/
def RefinementStep1For (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → StackDiscipline Host.prog →
    (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data →
    R E hints s σ → Eventually (step1 Host.exe Host.gotSlot) post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem refinementStep1_of_refinement {E : Encoder} {S : Instr → Prop}
    (h : RefinementFor E S) : RefinementStep1For E S :=
  fun hints s σ post hp he hst hpost hm hn hR hev =>
    h hints s σ post hp he hR (eventually_step1C_of_step1 he.2 hst hpost hm hn hev)

/-- The headline, from Kraken's own `Eventually (step1 Host.exe Host.gotSlot) post s`. -/
theorem headline_step1 : RefinementStep1For Enc.enc S_xmss :=
  refinementStep1_of_refinement headline

/-- A return-shaped postcondition is canonical: pc is a canonical return address and `rsp` is
8 above a mapped address. -/
theorem canonSucc_of_ret {m : DataMem} (hm : DomMargin m) {a r : BitVec 64} (ha : a ∈ m)
    (hr : Canonical r) {s' : MachineState} (hpc : s'.pc.toBitVec = r)
    (hsp : rspOf s'.data = a + 8) : CanonSucc s' := by
  refine ⟨hpc ▸ hr, ?_⟩
  have := hm a ha
  rw [hsp]
  apply canonical_of_lt
  rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
  omega

/-- `headline_step1` for the postcondition of leanVM's `Spec` (`formal/elf/Elf/X64/Basic.lean`
at 3a2085219b): pc is the canonical return address `r`, `rsp` is 8 above the mapped entry `rsp`. -/
theorem headline_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState}
    {σ : XState} {r : Int64} {Q : MachineData → Prop}
    (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem)
    (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ)
    (hev : Eventually (step1 Host.exe Host.gotSlot)
      (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  headline_step1 hints s σ _ hp he hst
    (fun _ h => canonSucc_of_ret hm hrsp hr (congrArg Int64.toBitVec h.1) h.2.1) hm
    (stackNear_of_mem hrsp) hR hev

/-! ## The program condition on the vendored programs -/

theorem stack_memcpy : StackDiscipline memcpyFn.code := stackDiscipline_of_check (by decide +kernel)
theorem stack_memset : StackDiscipline memsetFn.code := stackDiscipline_of_check (by decide +kernel)
theorem stack_keccakF : StackDiscipline keccakFFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack_update : StackDiscipline updateFn.code := stackDiscipline_of_check (by decide +kernel)
theorem stack_finalize : StackDiscipline finalizeFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack_layerRead : StackDiscipline layerReadFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack_xmssVerify : StackDiscipline xmssVerifyFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack_wotsLeaf : StackDiscipline wotsLeafFn.code :=
  stackDiscipline_of_check (by decide +kernel)

/-- The program of `sixHost`. -/
theorem stack_sixHost : StackDiscipline (letI := sixHost; Host.prog) :=
  stackDiscipline_of_check (p := sixImage.prog) (by decide +kernel)

theorem stack_memcpyHost : StackDiscipline (letI := memcpyHost; Host.prog) := by
  rw [show (letI := memcpyHost; Host.prog) = memcpyFn.prog from memcpyFn.host_prog memcpy_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)
theorem stack_memsetHost : StackDiscipline (letI := memsetHost; Host.prog) := by
  rw [show (letI := memsetHost; Host.prog) = memsetFn.prog from memsetFn.host_prog memset_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)
theorem stack_keccakFHost : StackDiscipline (letI := keccakFHost; Host.prog) := by
  rw [show (letI := keccakFHost; Host.prog) = keccakFFn.prog from
    keccakFFn.host_prog keccakF_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)
theorem stack_updateHost : StackDiscipline (letI := updateHost; Host.prog) := by
  rw [show (letI := updateHost; Host.prog) = updateFn.prog from updateFn.host_prog update_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)
theorem stack_finalizeHost : StackDiscipline (letI := finalizeHost; Host.prog) := by
  rw [show (letI := finalizeHost; Host.prog) = finalizeFn.prog from
    finalizeFn.host_prog finalize_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)
theorem stack_layerReadHost : StackDiscipline (letI := layerReadHost; Host.prog) := by
  rw [show (letI := layerReadHost; Host.prog) = layerReadFn.prog from
    layerReadFn.host_prog layerRead_noWrap]
  exact stackDiscipline_of_check (by decide +kernel)

/-! ## Non-vacuity on the leaf -/

namespace Witness

section
attribute [local instance] leafHost

theorem leaf_codeFits : CodeFits := Check.codeFits_of (by decide +kernel)

theorem leaf_stack : StackDiscipline Host.prog :=
  stackDiscipline_of_check (p := leafProg) (by decide +kernel)

theorem leaf_dom (a : BitVec 64) (h : a ∈ d0.dmem) :
    0x7FFF00000FF8 ≤ a.toNat ∧ a.toNat < 0x7FFF00000FF8 + 16 := by
  have := range_of_mem_At (by decide) h
  simpa using this

theorem leaf_domMargin : DomMargin d0.dmem := fun a h => by
  have := leaf_dom a h
  omega

theorem leaf_stackNear : StackNear d0 :=
  stackNear_of_mem (mem_At_of_range (by decide) (by decide) (by decide))

theorem leaf_post_canon : ∀ s', leafPost s' → CanonSucc s' := by
  rintro ⟨d, pc⟩ ⟨hpc, -, hsp⟩
  cases hpc
  exact ⟨(by decide : Canonical 0x401100#64), by unfold rspOf; rw [hsp]; decide⟩

/-- The leaf's `step1C` run, obtained from its plain `step1` run by the generic lift. -/
theorem leaf_eventually_step1C_generic : Eventually step1C leafPost ⟨d0, 0x401000⟩ :=
  eventually_step1C_of_step1 leaf_codeFits leaf_stack leaf_post_canon leaf_domMargin
    leaf_stackNear leaf_eventually_step1

end

/-! ## Necessity: dropping a hypothesis makes the lift false

On the leaf, with `CodeFits` and the program condition holding, two runs that Kraken proves under
plain `step1` but not under `step1C`. In each, every other hypothesis of
`eventually_step1C_of_step1` holds. -/

section Necessity
attribute [local instance] leafHost

/-- At the `ret`: rsp = 0x7FFF_0000_1000, and the 8 bytes there hold `2^47`. -/
def dR : MachineData :=
  { regs := { rsp := 0x7FFF00001000 },
    dmem := ([0, 0, 0, 0, 0, 0x80, 0, 0] : List UInt8).At (0x7FFF00001000 : BitVec 64) }

theorem loadR : Mem.loadInt dR.dmem (dR.regs.get64 .rsp) Width.W64.bytes = some 0x800000000000 := by
  simp only [dR, Width.bytes, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide

/-- Returned to `2^47`, a non-canonical address. -/
def postR (s : MachineState) : Prop := s.pc.toBitVec = 0x800000000000

/-- Without `post → CanonSucc`: a `ret` to `2^47`. -/
theorem lift_needs_canonPost :
    StackDiscipline Host.prog ∧ DomMargin dR.dmem ∧ StackNear dR ∧
    Eventually (step1 Host.exe Host.gotSlot) postR ⟨dR, 0x401002⟩ ∧
    ¬ Eventually step1C postR ⟨dR, 0x401002⟩ := by
  refine ⟨leaf_stack, fun a h => ?_,
    stackNear_of_mem ((mem_At_iff _ _ _).mpr ⟨0, by decide, by decide⟩),
    .step _ postR ?_ fun _ h => .done _ h, ?_⟩
  · have := range_of_mem_At (by decide) h
    simp at this
    omega
  · rw [ret_step_eq]
    simp only [MachineData.load, Effects.All_require_read_access]
    rw [loadR]
    show postR _
    unfold postR
    decide
  · intro h
    cases h with
    | done _ h => exact absurd h (by unfold postR; decide)
    | step _ mid hs _ =>
      unfold step1C at hs
      rw [ret_step_eq] at hs
      simp only [MachineData.load, Effects.All_require_read_access] at hs
      rw [loadR] at hs
      obtain ⟨-, hc⟩ := hs
      exact absurd hc.1 (by decide)

/-- At the `push`: rbx = 0x1234, rsp = `2^64 - 2^47` (the lowest canonical upper-half address);
mapped are the 8 bytes below rsp and the 8 bytes from rsp. -/
def dM : MachineData :=
  { regs := { rbx := 0x1234, rsp := 0xFFFF800000000000 },
    dmem := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).At
      (0xFFFF7FFFFFFFFFF8 : BitVec 64) }

/-- After `push %rbx`: rsp = `2^64 - 2^47 - 8`, not canonical. -/
def dM1 : MachineData :=
  { dM with
    regs := dM.regs.set64 .rsp (dM.regs.get64 .rsp - 8)
    dmem := Mem.storeInt dM.dmem (dM.regs.get64 .rsp - 8) 8 (dM.regs.get (.low .rbx .W64)).toInt }

theorem loadM0 : Mem.loadInt dM.dmem (dM.regs.get64 .rsp - 8) Width.W64.bytes = some 0 := by
  simp only [dM, Width.bytes, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide

theorem loadM1 : Mem.loadInt dM1.dmem (dM1.regs.get64 .rsp) Width.W64.bytes = some 0x1234 := by
  simp only [dM1, dM, Width.bytes, Reg64s.get64, Reg64s.set64, Mem.loadInt, Mem.loadBytes,
    Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    get?_At, List.range_succ, List.range_zero]
  decide

/-- At the `ret`, with rsp back at `2^64 - 2^47`. -/
def postM (s : MachineState) : Prop := s.pc = 0x401002 ∧ rspOf s.data = 0xFFFF800000000000

/-- Without `DomMargin`: `push` moves rsp from `2^64 - 2^47` into the non-canonical gap, and `pop`
moves it back. -/
theorem lift_needs_margin :
    StackDiscipline Host.prog ∧ (∀ s', postM s' → CanonSucc s') ∧ StackNear dM ∧
    ¬ DomMargin dM.dmem ∧ Eventually (step1 Host.exe Host.gotSlot) postM ⟨dM, 0x401000⟩ ∧
    ¬ Eventually step1C postM ⟨dM, 0x401000⟩ := by
  refine ⟨leaf_stack, ?_, stackNear_of_mem ((mem_At_iff _ _ _).mpr ⟨8, by decide, by decide⟩),
    fun h => absurd (h _ ((mem_At_iff _ _ _).mpr ⟨0, by decide, rfl⟩)).2 (by decide),
    .step _ (· = ⟨dM1, 0x401001⟩) ?_
      fun _ e => e ▸ .step _ postM ?_ fun _ h => .done _ h, ?_⟩
  · rintro ⟨d, pc⟩ ⟨hpc, hsp⟩
    cases hpc
    exact ⟨(by decide : Canonical 0x401002#64), hsp ▸ by decide⟩
  · rw [push_step_eq]
    simp only [MachineData.store, Effects.All_require_write_access]
    rw [loadM0]
    rfl
  · rw [pop_step_eq]
    simp only [MachineData.load, Effects.All_require_read_access]
    rw [loadM1]
    exact ⟨rfl, by decide⟩
  · intro h
    cases h with
    | done _ h => exact absurd h.1 (by decide)
    | step _ mid hs _ =>
      unfold step1C at hs
      rw [push_step_eq] at hs
      simp only [MachineData.store, Effects.All_require_write_access] at hs
      rw [loadM0] at hs
      obtain ⟨-, hc⟩ := hs
      exact absurd hc.2 (by decide)

end Necessity

end Witness

/-! ## Non-vacuity on the six start states -/

theorem startMem_margin {a : BitVec 64} (h : a ∈ startMem) :
    2 ^ 13 ≤ a.toNat ∧ a.toNat + 2 ^ 12 < 2 ^ 47 := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff] at h
  rcases h with ((h | h) | h) | h
  · have := range_of_mem_At (by rw [stackBytes_length]; decide) h
    rw [stackBytes_length, stackBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [gotBytes_length]; decide) h
    rw [gotBytes_length, gotBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [bufBytes_length]; decide) h
    rw [bufBytes_length, bufBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [rodataBytes_length]; decide) h
    rw [rodataBytes_length, rodataBase_toNat] at this
    omega

theorem startMem_domMargin : DomMargin startMem := fun _ h => startMem_margin h

theorem startRsp_mem : startRsp.toBitVec ∈ startMem := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff]
  exact Or.inl <| Or.inl <| Or.inl <| mem_At_of_range (by rw [stackBytes_length]; decide)
    (by rw [stackBase_toNat]; decide) (by rw [stackBytes_length, stackBase_toNat]; decide)

/-- On `sixHost`, at each of the six start states: `R` (for a choice source with an inhabited
state type), the stack discipline, the margin, `StackNear` and a mapped `rsp`; and the 8 bytes at
`rsp` hold the canonical return address `0x2015c0`, as `headline_ret` needs. With
`sixHost_progIn` and `six_encodable` (not restated here) these give every hypothesis of
`headline_ret` (with `r = 0x2015c0`) except the Kraken run. -/
theorem start_lift_hyps [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∀ s ∈ [startMemcpy, startMemset, startKeccakF, startUpdate, startFinalize, startLayerRead],
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧ StackDiscipline Host.prog ∧
      DomMargin s.data.dmem ∧ StackNear s.data ∧ rspOf s.data ∈ s.data.dmem ∧
      Mem.loadInt s.data.dmem (rspOf s.data) 8 = some 0x2015c0 ∧
      Canonical (0x2015c0 : BitVec 64) := by
  intro s hs
  have hR := (headline_start hne s hs).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  refine ⟨hR, stack_sixHost, ?_⟩
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨startMem_domMargin, stackNear_of_mem startRsp_mem, startRsp_mem, startMem_ret_load,
      by decide⟩

end KrakenRefinement
