import KrakenRefinement.Headline990
import KrakenRefinement.Headline.Step1

/-!
# The 3a2085219b headline from Kraken's own `step1`

`Headline/Step1.lean` turns `headline` (`S_xmss`) into `headline_step1`, which takes leanVM's
`Eventually (step1 Host.exe Host.gotSlot) post s`. This module does the same for `S_xmss3a20`, the instruction
set of leanVM PR #990's head 3a2085219b (`headline_990`), and checks the program condition of the
lift on that head's programs:

* `headline_990_step1 : RefinementStep1For Enc.enc S_xmss3a20`, by `refinementStep1_of_refinement`.
* `headline_990_ret`: the same for the postcondition of leanVM's `Spec`, as `headline_ret`.
* `stack3a20_<p>`: `stackCheck` holds, by kernel evaluation, on the six function bodies of the
  3a2085219b generation, and `stack_verifyHost` on the program of `verifyHost` (xmss_verify and
  its five callees at the ELF layout).
* `start990_lift_hyps`: on `verifyHost`, each of the six start states of `Programs3a20/Start.lean`
  meets every hypothesis of `headline_990_step1` except the Kraken run.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenRefinement

/-! ## Statement -/

/-- `headline_990` from Kraken's own `Eventually (step1 Host.exe Host.gotSlot) post s`. -/
theorem headline_990_step1 : RefinementStep1For Enc.enc S_xmss3a20 :=
  refinementStep1_of_refinement refinement_xmss3a20

/-- `headline_990_step1` for the postcondition of leanVM's `Spec` (`formal/elf/Elf/X64/Basic.lean`
at 3a2085219b): pc is the canonical return address `r`, `rsp` is 8 above the mapped entry `rsp`. -/
theorem headline_990_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState}
    {σ : XState} {r : Int64} {Q : MachineData → Prop}
    (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem)
    (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ)
    (hev : Eventually (step1 Host.exe Host.gotSlot)
      (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  headline_990_step1 hints s σ _ hp he hst
    (fun _ h => canonSucc_of_ret hm hrsp hr (congrArg Int64.toBitVec h.1) h.2.1) hm
    (stackNear_of_mem hrsp) hR hev

/-! ## The program condition on the 3a2085219b programs -/

theorem stack3a20_memcpy : StackDiscipline memcpyFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack3a20_memset : StackDiscipline memsetFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack3a20_xmssVerify : StackDiscipline xmssVerifyFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack3a20_keccakF : StackDiscipline keccakFFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack3a20_update : StackDiscipline updateFn.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stack3a20_finalize : StackDiscipline finalizeFn.code :=
  stackDiscipline_of_check (by decide +kernel)

/-- The program of `verifyHost`. -/
theorem stack_verifyHost : StackDiscipline (letI := verifyHost; Host.prog) :=
  stackDiscipline_of_check (p := verifyImage.prog) (by decide +kernel)

/-! ## Non-vacuity on the six start states of `verifyHost` -/

theorem startMem990_domMargin : DomMargin Programs3a20.startMem := fun a h => by
  simp only [Programs3a20.startMem, Std.ExtHashMap.mem_union_iff] at h
  rcases h with ((h | h) | h) | h
  · have := Programs.range_of_mem_At (by rw [stackBytes_length]; decide) h
    rw [stackBytes_length, stackBase_toNat] at this
    omega
  · have := Programs.range_of_mem_At (by rw [gotBytes_length]; decide) h
    rw [gotBytes_length, gotBase_toNat] at this
    omega
  · have := Programs.range_of_mem_At (by rw [bufBytes_length]; decide) h
    rw [bufBytes_length, bufBase_toNat] at this
    omega
  · have := Programs.range_of_mem_At (by rw [Programs.rodataBytes_length]; decide) h
    rw [Programs.rodataBytes_length, rodataBase_toNat] at this
    omega

theorem startRsp990_mem : Programs3a20.startRsp.toBitVec ∈ Programs3a20.startMem := by
  simp only [Programs3a20.startMem, Std.ExtHashMap.mem_union_iff]
  exact Or.inl <| Or.inl <| Or.inl <| Programs.mem_At_of_range
    (by rw [stackBytes_length]; decide) (by rw [stackBase_toNat]; decide)
    (by rw [stackBytes_length, stackBase_toNat]; decide)

/-- On `verifyHost`, every hypothesis of `headline_990_step1` except the Kraken run holds at each of
the six start states: `R` (for a choice source with an inhabited state type), `ProgIn`,
`Encodable`, the program condition, the margin and a mapped `rsp`; and the 8 bytes at `rsp` hold
the canonical return address `0x2014b0`, as `headline_990_ret` needs. -/
theorem start990_lift_hyps [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := verifyHost
    ∀ s ∈ starts,
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧ ProgIn S_xmss3a20 Host.prog ∧
      Encodable Enc.enc (fun _ => {}) ∧ StackDiscipline Host.prog ∧
      DomMargin s.data.dmem ∧ StackNear s.data ∧ rspOf s.data ∈ s.data.dmem ∧
      Mem.loadInt s.data.dmem (rspOf s.data) 8 = some 0x2014b0 ∧
      Canonical (0x2014b0 : BitVec 64) := by
  intro s hs
  have hR := start_R hne s hs
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hs
  refine ⟨hR, verifyHost_progIn, verify_encodable, stack_verifyHost, ?_⟩
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨startMem990_domMargin, stackNear_of_mem startRsp990_mem, startRsp990_mem,
      startMem_ret_load, by decide⟩

end KrakenRefinement
