import KrakenRefinement.Headline
import KrakenRefinement.Headline.Witness
import KrakenRefinement.Headline.Lift
import KrakenRefinement.Programs.Census
import KrakenRefinement.Headline990

/-!
Axiom audit for the headline (Stages C3 and D). Run:
`timeout 1200 lake env lean test/headline/Axioms.lean`.

`#check_std_axioms n` fails (an error, so the run exits non-zero) unless the axioms of `n` are a
subset of `[propext, Classical.choice, Quot.sound]`; `#check_axioms_le n [..]` checks against a
given list (used to pin the classifier soundness and the kernel counts to `[propext]`).
`#print axioms` lines show the footprints. The `example`s check that the headline
theorems prove the project's statements as written, not a restatement.
-/

open Lean Elab Command in
/-- Error unless every axiom of the constant is in the given list. -/
def checkAxiomsLe (n : Name) (allowed : List Name) : CommandElabM Unit := do
  let axs ← liftCoreM (collectAxioms n)
  let bad := axs.filter (!allowed.contains ·)
  unless bad.isEmpty do
    throwError "{n}: unexpected axioms {bad.toList}"
  logInfo m!"{n}: ok {axs.toList}"

open Lean Elab Command in
elab "#check_std_axioms " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  checkAxiomsLe n [``propext, ``Classical.choice, ``Quot.sound]

open Lean Elab Command in
elab "#check_axioms_le " id:ident " [" ns:ident,* "]" : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let allowed ← ns.getElems.toList.mapM fun i => liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
  checkAxiomsLe n allowed

open KrakenRefinement KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Programs

/-! The headline proves the frozen statements for `S_xmss`, which is the plan's disjunction. -/
example : RefinementFor Enc.enc S_xmss := headline
example (W : Nat) : RefinementSigFor W Enc.enc S_xmss := headline_sig W
example : StepSimFor Enc.enc S_xmss := stepSim_xmss
example : InstrSimFor Enc.enc S_xmss := instrSim_xmss
example : S_xmss = fun i => S_pilot i ∨ S_lib7 i ∨ AluReg.S_aluReg i ∨ AluImm.S_aluImm i ∨
    MemAlu.S_memAlu i ∨ NarrowMem.S_narrowMem i ∨ Control.S_control i ∨ NopAlign.S_nopAlign i :=
  rfl

/-! Headline theorems: standard axioms only. -/
#check_std_axioms KrakenRefinement.headline
#check_std_axioms KrakenRefinement.headline_sig
#check_std_axioms KrakenRefinement.headline_at
#check_std_axioms KrakenRefinement.headline_six
#check_std_axioms KrakenRefinement.headline_memcpyHost
#check_std_axioms KrakenRefinement.headline_memsetHost
#check_std_axioms KrakenRefinement.headline_keccakFHost
#check_std_axioms KrakenRefinement.headline_updateHost
#check_std_axioms KrakenRefinement.headline_finalizeHost
#check_std_axioms KrakenRefinement.headline_layerReadHost
#check_std_axioms KrakenRefinement.headline_start
#check_std_axioms KrakenRefinement.headline_i2
#check_std_axioms KrakenRefinement.memcpy_first_step
#check_std_axioms KrakenRefinement.headline_memcpy_witness
#check_std_axioms KrakenRefinement.Witness.leaf_eventually_step1
#check_std_axioms KrakenRefinement.Witness.leaf_hinv
#check_std_axioms KrakenRefinement.Witness.leaf_eventually_step1C_lifted
#check_std_axioms KrakenRefinement.Programs.startMem_rc_load
#check_std_axioms KrakenRefinement.Programs.startMem_load_rc
#check_std_axioms KrakenRefinement.Programs.startKeccakF_rc0
#check_std_axioms KrakenRefinement.Programs.startMem_codeDisjoint
#check_axioms_le KrakenRefinement.Programs.keccakRC_eq_lfsr [propext]
#check_axioms_le KrakenRefinement.Programs.rodata_rc [propext]
#check_axioms_le KrakenRefinement.Programs.rodata_bytes_lt [propext]
#check_std_axioms KrakenRefinement.Programs.rodata_label

/-! Assembly and membership. -/
#check_std_axioms instrSim_xmss
#check_std_axioms stepSim_xmss
#check_std_axioms refinement_xmss
#check_axioms_le xmssB_sound [propext]
#check_std_axioms memcpy_progIn
#check_std_axioms memset_progIn
#check_std_axioms xmssVerify_progIn
#check_std_axioms keccakF_progIn
#check_std_axioms update_progIn
#check_std_axioms finalize_progIn
#check_std_axioms layerRead_progIn
#check_std_axioms wotsLeaf_progIn
#check_std_axioms memcpyHost_progIn
#check_std_axioms memsetHost_progIn
#check_std_axioms keccakFHost_progIn
#check_std_axioms updateHost_progIn
#check_std_axioms finalizeHost_progIn
#check_std_axioms layerReadHost_progIn
#check_std_axioms sixHost_progIn

/-! Census counts (kernel-checked over the vendored programs). -/
#check_axioms_le xmssB_eq_any [propext]
#check_axioms_le batchCount [propext]
#check_axioms_le batchTotal [propext]
#check_axioms_le batch_disjoint [propext]
#check_axioms_le xmssCount [propext]
#check_axioms_le xmss_total [propext]

/-! Non-vacuity at a concrete choice source: Sail's `trivialChoiceSource` (state type `Unit`)
discharges the `[SailChoice]` and `Nonempty SailChoice.src.α` premises of `headline_start` and
`headline_memcpy_witness`. -/
section Concrete
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example : Nonempty SailChoice.src.α := ⟨()⟩
example := headline_start (⟨()⟩ : Nonempty SailChoice.src.α)
example := headline_memcpy_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end Concrete

#print axioms KrakenRefinement.headline
#print axioms KrakenRefinement.headline_sig
#print axioms KrakenRefinement.headline_six
#print axioms KrakenRefinement.headline_start
#print axioms KrakenRefinement.headline_i2
#print axioms KrakenRefinement.headline_memcpy_witness

/-! leanVM PR #990 at 3a2085219b, on the ELF of leanVM's own link recipe (`Headline990.lean`). -/
section H990
open KrakenRefinement.Programs3a20 in
example : RefinementFor Enc.enc S_xmss3a20 := headline_990
open KrakenRefinement.Programs3a20 in
example : S_xmss3a20 = fun i => S_xmss i ∨ MovMI32.MovMI32 i := rfl
#check_std_axioms KrakenRefinement.headline_990
#check_std_axioms KrakenRefinement.headline_990_at
#check_std_axioms KrakenRefinement.headline_990_verify
#check_std_axioms KrakenRefinement.headline_990_xmssVerifyHost
#check_std_axioms KrakenRefinement.headline_990_memcpyHost
#check_std_axioms KrakenRefinement.headline_990_memsetHost
#check_std_axioms KrakenRefinement.headline_990_keccakFHost
#check_std_axioms KrakenRefinement.headline_990_updateHost
#check_std_axioms KrakenRefinement.headline_990_finalizeHost
#check_std_axioms KrakenRefinement.headline_990_start
#check_std_axioms KrakenRefinement.headline_990_layout
#check_std_axioms KrakenRefinement.Programs3a20.MovMI32.instrSim_movMI32
#check_std_axioms KrakenRefinement.Programs3a20.refinement_xmss3a20
#check_std_axioms KrakenRefinement.Programs3a20.verifyHost_progIn
#check_std_axioms KrakenRefinement.Programs3a20.verify_encodable
#check_std_axioms KrakenRefinement.Programs3a20.verify_check
#check_std_axioms KrakenRefinement.Programs3a20.xmssVerify_check_corrupt
#check_std_axioms KrakenRefinement.Programs3a20.start_R
#check_axioms_le KrakenRefinement.Programs3a20.rodata3a20_eq []
#check_axioms_le KrakenRefinement.Programs3a20.instrCount [propext]
#check_axioms_le KrakenRefinement.Programs3a20.xmssCount [propext]
#check_axioms_le KrakenRefinement.Programs3a20.movMI32Count [propext]
#check_axioms_le KrakenRefinement.Programs3a20.xmss3a20Count [propext]
#check_axioms_le KrakenRefinement.Programs3a20.noPopToRsp [propext]
#check_axioms_le KrakenRefinement.Programs3a20.batchCount [propext]
#check_axioms_le KrakenRefinement.Programs3a20.batch_disjoint [propext]
#check_axioms_le KrakenRefinement.Programs3a20.MovMI32.movMI32B_sound [propext]
#check_axioms_le KrakenRefinement.Programs3a20.callees_unchanged [propext, Quot.sound]
#check_axioms_le KrakenRefinement.Programs3a20.fns_progIn [propext, Quot.sound]
end H990

section Concrete990
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := headline_990_start (⟨()⟩ : Nonempty SailChoice.src.α)
end Concrete990

#print axioms KrakenRefinement.headline_990_verify
#print axioms KrakenRefinement.headline_990_start
