import KrakenRefinement.Ext.Lift.Check
import KrakenRefinement.HeadlineExt

/-!
# The step1 route over the extended discipline (stage EL)

`RefinementStep1XFor E S` is `RefinementStep1For E S` (`Headline/Step1.lean`) with
`StackDisciplineX` (`Ext/Lift/Step1.lean`) in place of `StackDiscipline`; otherwise the same text.
`headline_ext_step1X` proves it for `S_ext` from `headline_ext`, through the lift
`eventually_step1C_of_step1X`. `headline_ext_retX` is its form for the postcondition of leanVM's
`Spec`, as `headline_ret` is for `headline_step1` (`doc/design/EXTEND-ABC.md` §2.6).

The existing step1 headlines stay as they are. `headline_step1_of_ext`,
`headline_990_step1_of_ext`, `headline_ret_of_ext` and `headline_990_ret_of_ext` prove their
statements again from `headline_ext_step1X`, through `stackDisciplineX_of` (the old discipline
implies the new one) and `refinementStep1For_mono` with `xmss3a20_le_ext`.

Non-vacuity: `headline_ext_step1X_hyps` discharges every premise of `headline_ext_step1X` that
does not depend on the postcondition on the six start states of `verifyHost`; the program-level
premise on a program the old discipline rejects is `stackDisciplineX_witness`
(`Ext/Lift/Check.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs
open KrakenRefinement.Programs3a20 (S_xmss3a20 verifyHost)
open KrakenRefinement.Lift KrakenRefinement.Ext KrakenRefinement.Ext.Lift

namespace KrakenRefinement

/-! ## Statement -/

/-- `RefinementStep1For` with `StackDisciplineX` in place of `StackDiscipline`; otherwise the same
text as `Headline/Step1.lean`. -/
def RefinementStep1XFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → StackDisciplineX Host.prog →
    (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data →
    R E hints s σ → Eventually (step1 Host.exe Host.gotSlot) post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- The step1 refinement over the extended discipline follows from the plain refinement. -/
theorem refinementStep1X_of_refinement {E : Encoder} {S : Instr → Prop}
    (h : RefinementFor E S) : RefinementStep1XFor E S :=
  fun hints s σ post hp he hst hpost hm hn hR hev =>
    h hints s σ post hp he hR (eventually_step1C_of_step1X he.2 hst hpost hm hn hev)

/-- The extended discipline's step1 refinement gives the old one. -/
theorem refinementStep1_of_step1X {E : Encoder} {S : Instr → Prop}
    (h : RefinementStep1XFor E S) : RefinementStep1For E S :=
  fun hints s σ post hp he hst => h hints s σ post hp he (stackDisciplineX_of hst)

/-! ## The extended step1 headlines -/

/-- `headline_ext` from Kraken's plain `step1`, for programs under `StackDisciplineX`. -/
theorem headline_ext_step1X : RefinementStep1XFor Enc.enc S_ext :=
  refinementStep1X_of_refinement headline_ext

/-- `headline_ret`'s text with `S_ext` and `StackDisciplineX`. -/
theorem headline_ext_retX [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState}
    {σ : XState} {r : Int64} {Q : MachineData → Prop}
    (hp : ProgIn S_ext Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDisciplineX Host.prog) (hm : DomMargin s.data.dmem)
    (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ)
    (hev : Eventually (step1 Host.exe Host.gotSlot)
      (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  headline_ext_step1X hints s σ _ hp he hst
    (fun _ h => canonSucc_of_ret hm hrsp hr (congrArg Int64.toBitVec h.1) h.2.1) hm
    (stackNear_of_mem hrsp) hR hev

/-! ## The existing step1 headlines, derived from the extended ones -/

/-- `headline_step1`'s statement, from `headline_ext_step1X`. -/
theorem headline_step1_of_ext : RefinementStep1For Enc.enc S_xmss :=
  refinementStep1For_mono (fun i h => xmss3a20_le_ext i (Or.inl h))
    (refinementStep1_of_step1X headline_ext_step1X)

/-- `headline_990_step1`'s statement, from `headline_ext_step1X`. -/
theorem headline_990_step1_of_ext : RefinementStep1For Enc.enc S_xmss3a20 :=
  refinementStep1For_mono xmss3a20_le_ext (refinementStep1_of_step1X headline_ext_step1X)

/-- `headline_ret`'s text (`Headline/Step1.lean`), proved from `headline_step1_of_ext`. -/
theorem headline_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState}
    {σ : XState} {r : Int64} {Q : MachineData → Prop}
    (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem)
    (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ)
    (hev : Eventually (step1 Host.exe Host.gotSlot)
      (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  headline_step1_of_ext hints s σ _ hp he hst
    (fun _ h => canonSucc_of_ret hm hrsp hr (congrArg Int64.toBitVec h.1) h.2.1) hm
    (stackNear_of_mem hrsp) hR hev

/-- `headline_990_ret`'s text (`Headline990/Step1.lean`), proved from
`headline_990_step1_of_ext`. -/
theorem headline_990_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint}
    {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop}
    (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem)
    (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ)
    (hev : Eventually (step1 Host.exe Host.gotSlot)
      (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  headline_990_step1_of_ext hints s σ _ hp he hst
    (fun _ h => canonSucc_of_ret hm hrsp hr (congrArg Int64.toBitVec h.1) h.2.1) hm
    (stackNear_of_mem hrsp) hR hev

/-! ## Guards: the premises are satisfiable -/

/-- Every premise of `headline_ext_step1X` that does not depend on the postcondition holds on
each of the six start states of `verifyHost`. -/
theorem headline_ext_step1X_hyps [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := verifyHost
    ∀ s ∈ Programs3a20.starts,
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧ ProgIn S_ext Host.prog ∧
      Encodable Enc.enc (fun _ => {}) ∧ StackDisciplineX Host.prog ∧
      DomMargin s.data.dmem ∧ StackNear s.data := by
  intro s hs
  obtain ⟨hR, hp, he, hst, hm, hn⟩ := headline_ext_step1_hyps hne s hs
  exact ⟨hR, hp, he, stackDisciplineX_of hst, hm, hn⟩

end KrakenRefinement
