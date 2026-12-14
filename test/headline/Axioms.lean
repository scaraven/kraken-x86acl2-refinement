import KrakenRefinement.Headline
import KrakenRefinement.Headline.Witness
import KrakenRefinement.Headline.Lift
import KrakenRefinement.Programs.Census
import KrakenRefinement.Headline990
import KrakenRefinement.Programs.Resolved
import KrakenRefinement.Programs.ResolvedFns

import KrakenRefinement.Headline.Step1
import KrakenRefinement.Headline990.Step1
import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Lift.Headline
import KrakenRefinement.Ext.Unary2
import KrakenRefinement.Ext.Unary2Witness
import KrakenRefinement.Ext.Shift2
import KrakenRefinement.Ext.Shift2Witness
import KrakenRefinement.Ext.ExtMisc
import KrakenRefinement.Ext.ExtMiscWitness
import KrakenRefinement.Ext.E1.Embed
import KrakenRefinement.Ext.E1.Witness
import KrakenRefinement.Sim.Forms.Rot816.Excluded
import KrakenRefinement.Ext.Rot816
import KrakenRefinement.Ext.Rot816Witness
import KrakenRefinement.Ext.EncXScalar
import KrakenRefinement.Ext.Narrow
import KrakenRefinement.Ext.NarrowWitness
import KrakenRefinement.Ext.Addr32
import KrakenRefinement.Ext.Addr32Witness
import KrakenRefinement.Ext.Lift.HeadlineX
import KrakenRefinement.Ext.SseWitness
import KrakenRefinement.Ext.NarrowRI
import KrakenRefinement.Ext.NarrowRIWitness
import KrakenRefinement.Ext.Bt
import KrakenRefinement.Ext.BtWitness
import KrakenRefinement.Ext.Rep
import KrakenRefinement.Ext.RepWitness
import KrakenRefinement.Ext.RepJointWitness
import KrakenRefinement.Ext.VexWitness
import KrakenRefinement.Model.Forms.Vex.StoreI7
import KrakenRefinement.Ext.VexI7
import KrakenRefinement.Ext.UpstreamOps
import KrakenRefinement.Ext.VexCWitness
import KrakenRefinement.Ext.SseMemWitness
import KrakenRefinement.Ext.VexMemWitness
import KrakenRefinement.Ext.SseArithWitness
import KrakenRefinement.Ext.MemSrc
import KrakenRefinement.Ext.MemSrcWitness
import KrakenRefinement.Ext.MulxMemWitness
import KrakenRefinement.Ext.ImulRmiWitness
import KrakenRefinement.Ext.VpadddMemWitness
import KrakenRefinement.Ext.MemIx
import KrakenRefinement.Ext.MemIxWitness
import KrakenRefinement.Ext.Bts
import KrakenRefinement.Ext.BtsWitness
import KrakenRefinement.Model.LeanSailMain
import KrakenRefinement.Ext.Bts16
import KrakenRefinement.Ext.Bts16Witness
import KrakenRefinement.Ext.NarrowShift
import KrakenRefinement.Ext.NarrowShiftWitness
import KrakenRefinement.Ext.NarrowCarry
import KrakenRefinement.Ext.NarrowCarryWitness
import KrakenRefinement.Ext.NarrowMul
import KrakenRefinement.Ext.NarrowMulWitness
import KrakenRefinement.Ext.NarrowImul
import KrakenRefinement.Ext.NarrowImulWitness
import KrakenRefinement.Ext.BitCount
import KrakenRefinement.Ext.BitCountWitness
import KrakenRefinement.Ext.Bmi2Witness
import KrakenRefinement.Ext.BitCountRunWitness
import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Ext.RmwWitness
import KrakenRefinement.Ext.RmwCarry
import KrakenRefinement.Ext.RmwCarryWitness
import KrakenRefinement.Ext.RmwUnary
import KrakenRefinement.Ext.RmwUnaryWitness
import KrakenRefinement.Ext.RmwShift
import KrakenRefinement.Ext.RmwShiftWitness
import KrakenRefinement.Ext.RmwShiftN
import KrakenRefinement.Ext.RmwShiftNWitness
import KrakenRefinement.Ext.RmwKindsWitness
import KrakenRefinement.Ext.RmwShxd
import KrakenRefinement.Ext.RmwShxdWitness
import KrakenRefinement.Ext.AddrAny
import KrakenRefinement.Ext.AddrAnyWitness
import KrakenRefinement.Sim.Forms.AddrAny.BitCount
import KrakenRefinement.Ext.AddrAnyXWitness
import KrakenRefinement.Ext.Xchg
import KrakenRefinement.Ext.XchgWitness
import KrakenRefinement.Ext.XchgAnyWitness
import KrakenRefinement.Ext.VexAWitness
import KrakenRefinement.Ext.AddrAny32XWitness
import KrakenRefinement.Model.Lib.Sse67
import KrakenRefinement.Model.Lib.Vec67Vex
import KrakenRefinement.Sim.Forms.AddrAny32X
import KrakenRefinement.Sim.Forms.AddrAny32X.Bmi2
import KrakenRefinement.Sim.Forms.AddrAny32X.Mulx
import KrakenRefinement.Sim.Forms.AddrAny32X.SseArith
import KrakenRefinement.Sim.Forms.AddrAny32X.SseMove
import KrakenRefinement.Sim.Forms.AddrAny32X.VexMove
import KrakenRefinement.Sim.Forms.AddrAny32X.Vpaddd
import KrakenRefinement.Sim.Lib.AddrAny32X
import KrakenRefinement.Sim.Lib.Sse67Decode
import KrakenRefinement.Sim.Lib.Vec67Decode
import KrakenRefinement.Ext.T3
import KrakenRefinement.Ext.T3Witness
import KrakenRefinement.Ext.T4Mul
import KrakenRefinement.Ext.T4MulWitness
import KrakenRefinement.Ext.T4Shxd16
import KrakenRefinement.Ext.T4Shxd16Witness
import KrakenRefinement.Ext.T4Shxd16M
import KrakenRefinement.Ext.T4Shxd16MWitness
import KrakenRefinement.Ext.T4BtcM
import KrakenRefinement.Ext.T4BtcMWitness
import KrakenRefinement.Ext.RmwAny
import KrakenRefinement.Ext.RmwAnyWitness
import KrakenRefinement.Ext.RmwAny32
import KrakenRefinement.Ext.RmwAny32Witness
import KrakenRefinement.Ext.BitCount32
import KrakenRefinement.Ext.BitCount32Witness
import KrakenRefinement.HeadlineExtM
import KrakenRefinement.Ext.UpstreamOps.U2
import KrakenRefinement.Manual.Agree
import KrakenRefinement.Manual.Witness
import KrakenRefinement.Manual.Sim.LegacyDispatch
import KrakenRefinement.Manual.WitnessLegacy
import KrakenRefinement.Manual.Sim.EvexDispatch
import KrakenRefinement.Manual.WitnessEvex
import KrakenRefinement.Ext.T3StepWitness
import KrakenRefinement.Features.Sets
import KrakenRefinement.Features.Enc
import KrakenRefinement.Model.XsavePin
import KrakenRefinement.Manual.OldPin
import KrakenRefinement.Sim.Forms.PushPop.Sound
import KrakenRefinement.Ext.P1Witness
import KrakenRefinement.Sim.Forms.PushPop.Sound32
import KrakenRefinement.Ext.P1A32Witness
import KrakenRefinement.Ext.P2BtcMR
import KrakenRefinement.Ext.P2BtcMRWitness
import KrakenRefinement.Ext.Adx
import KrakenRefinement.Ext.AdxWitness
import KrakenRefinement.Model.Forms.Rot816.SpecAll
import KrakenRefinement.Model.Forms.Vex.StoreY
import KrakenRefinement.Model.Forms.Vex.StoreY67
import KrakenRefinement.Sim.Forms.Rmw.ShiftAgreeNB
import KrakenRefinement.Sim.Forms.RmwAny.ShiftN
import KrakenRefinement.Sim.Forms.RmwAny32.ShiftN
import KrakenRefinement.Sim.Forms.RmwShiftNAll
import KrakenRefinement.Sim.Forms.RmwShiftNAll.Classify
import KrakenRefinement.Sim.Forms.RmwShiftNAll.Sound
import KrakenRefinement.Sim.Forms.Rot816.SimAll
import KrakenRefinement.Sim.Forms.Rot816X
import KrakenRefinement.Sim.Forms.Rot816X.Classify
import KrakenRefinement.Sim.Forms.Rot816X.Forms
import KrakenRefinement.Sim.Forms.Rot816X.Sound
import KrakenRefinement.Sim.Forms.VexStoreY
import KrakenRefinement.Sim.Forms.VexStoreY.Bridge
import KrakenRefinement.Sim.Forms.VexStoreY.Classify
import KrakenRefinement.Sim.Forms.VexStoreY.Rows
import KrakenRefinement.Sim.Forms.VexStoreY.Rows32
import KrakenRefinement.Sim.Forms.VexStoreY.Sound
import KrakenRefinement.Ext.Rot816X
import KrakenRefinement.Ext.Rot816XWitness
import KrakenRefinement.Ext.RmwShiftNAll
import KrakenRefinement.Ext.RmwShiftNAllWitness
import KrakenRefinement.Ext.VexStoreYWitness
import KrakenRefinement.Ext.VexStoreYAWitness
import KrakenRefinement.Manual.WitnessMem
import KrakenRefinement.Manual.WitnessEvexMem
import KrakenRefinement.Manual.WitnessEvexMemI
import KrakenRefinement.Manual.WitnessDisp8N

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
#check_std_axioms KrakenRefinement.Programs.sixHost_labels_resolved
#check_std_axioms KrakenRefinement.Programs.verifyHost_labels_resolved
#check_std_axioms KrakenRefinement.Programs.usedLabels_count
#check_std_axioms KrakenRefinement.Programs.step_labels_irrelevant
#check_std_axioms KrakenRefinement.Programs.sixHost_step_labels_irrelevant
#check_std_axioms KrakenRefinement.Programs.verifyHost_step_labels_irrelevant
#check_std_axioms KrakenRefinement.Programs.ElfFn.labels_resolved
#check_std_axioms KrakenRefinement.Programs.ElfFn.step_labels_irrelevant
#check_std_axioms KrakenRefinement.Programs.ae85Hosts_labels_resolved
#check_std_axioms KrakenRefinement.Programs.a3a20Hosts_labels_resolved
#check_std_axioms KrakenRefinement.Programs.fnHosts_usedLabels_count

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

/-! The generic lift from Kraken's `step1` (`Lift/Step1.lean`, `Headline/Step1.lean`): the lift
itself, the corollary of `headline`, the program condition on the vendored programs, and the
non-vacuity and necessity witnesses. -/
open KrakenRefinement.Lift in
example : ∀ [Host] (_ : CodeFits) (_ : StackDiscipline Host.prog) {post : MachineState → Prop}
    (_ : ∀ s, post s → CanonSucc s) {s : MachineState} (_ : DomMargin s.data.dmem)
    (_ : StackNear s.data) (_ : Eventually (step1 Host.exe Host.gotSlot) post s), Eventually step1C post s :=
  fun hc hp _ hpost _ hm hn hev =>
    KrakenRefinement.Lift.eventually_step1C_of_step1 hc hp hpost hm hn hev
example : RefinementStep1For Enc.enc S_xmss := headline_step1
#check_std_axioms KrakenRefinement.Lift.eventually_step1C_of_step1
#check_std_axioms KrakenRefinement.Lift.stackDiscipline_of_check
#check_std_axioms KrakenRefinement.refinementStep1_of_refinement
#check_std_axioms KrakenRefinement.headline_step1
#check_std_axioms KrakenRefinement.headline_ret
#check_std_axioms KrakenRefinement.stack_memcpy
#check_std_axioms KrakenRefinement.stack_memset
#check_std_axioms KrakenRefinement.stack_keccakF
#check_std_axioms KrakenRefinement.stack_update
#check_std_axioms KrakenRefinement.stack_finalize
#check_std_axioms KrakenRefinement.stack_layerRead
#check_std_axioms KrakenRefinement.stack_xmssVerify
#check_std_axioms KrakenRefinement.stack_wotsLeaf
#check_std_axioms KrakenRefinement.stack_sixHost
#check_std_axioms KrakenRefinement.stack_memcpyHost
#check_std_axioms KrakenRefinement.stack_memsetHost
#check_std_axioms KrakenRefinement.stack_keccakFHost
#check_std_axioms KrakenRefinement.stack_updateHost
#check_std_axioms KrakenRefinement.stack_finalizeHost
#check_std_axioms KrakenRefinement.stack_layerReadHost
#check_std_axioms KrakenRefinement.Witness.leaf_eventually_step1C_generic
#check_std_axioms KrakenRefinement.start_lift_hyps
#check_std_axioms KrakenRefinement.Witness.lift_needs_canonPost
#check_std_axioms KrakenRefinement.Witness.lift_needs_margin
section ConcreteLift
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := start_lift_hyps (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteLift
#print axioms KrakenRefinement.headline_step1
#print axioms KrakenRefinement.Lift.eventually_step1C_of_step1

/-! The lift at 3a2085219b (`Headline990/Step1.lean`): `headline_990` from Kraken's `step1`, the
program condition on that head's six programs and on `verifyHost`, and the start states. -/
example : RefinementStep1For Enc.enc Programs3a20.S_xmss3a20 := headline_990_step1
#check_std_axioms KrakenRefinement.headline_990_step1
#check_std_axioms KrakenRefinement.headline_990_ret
#check_std_axioms KrakenRefinement.stack3a20_memcpy
#check_std_axioms KrakenRefinement.stack3a20_memset
#check_std_axioms KrakenRefinement.stack3a20_xmssVerify
#check_std_axioms KrakenRefinement.stack3a20_keccakF
#check_std_axioms KrakenRefinement.stack3a20_update
#check_std_axioms KrakenRefinement.stack3a20_finalize
#check_std_axioms KrakenRefinement.stack_verifyHost
#check_std_axioms KrakenRefinement.startMem990_domMargin
#check_std_axioms KrakenRefinement.startRsp990_mem
#check_std_axioms KrakenRefinement.start990_lift_hyps
section ConcreteLift990
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := start990_lift_hyps (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteLift990

/-! `headline_ret` takes a leanVM `Spec` proof as it stands: `specRetOf` and `Spec'` transcribe
`retOf` and `Spec` of leanVM's `formal/elf/Elf/X64/Basic.lean` at 3a2085219b (its `rspOf` is
`KrakenRefinement.rspOf`, `d.regs.get64 .rsp`). -/
section SpecShape
open Sail Sail.ConcurrencyInterfaceV1 Out KrakenRefinement.Lift

/-- leanVM's `retOf`. -/
def specRetOf (m : MachineData) : Int64 :=
  Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))

/-- leanVM's `Spec`. -/
def Spec' [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe Host.gotSlot)
    (fun st ↦ st.pc = specRetOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data)
    ⟨m, entry⟩

example [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {entry : Int64}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec' entry P Q)
    {m : MachineData} (hP : P m) {σ : XState}
    (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog) (hm : DomMargin m.dmem) (hrsp : rspOf m ∈ m.dmem)
    (hr : Canonical (specRetOf m).toBitVec) (hR : R Enc.enc hints ⟨m, entry⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = specRetOf m ∧ rspOf s'.data = rspOf m + 8#64 ∧ Q m s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame ⟨m, entry⟩ σ σ' ∧ SameDom ⟨m, entry⟩ s' :=
  headline_ret hp he hst hm hrsp hr hR (hspec m hP)

end SpecShape

/-! `stackCheck` rejects each clause's violation and accepts stack probes (the pattern of the
3a2085219b assembly's large frames). -/
section StackCheckMutations
open Sail Sail.ConcurrencyInterfaceV1 Out KrakenRefinement.Lift

private def subI (n : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 n))))
private def addI (n : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 n))))
private def pushI : Directive := .instr (.regular .W64 .W64 (.push (.reg (.low .rbx .W64))))
private def retI : Directive := .instr (.regular .W64 .W64 .ret)
private def movRsp : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rsp .W64)) (.reg (.low .rax .W64))))
private def probeJ (j : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 j⟩) (.imm (.int64 0))))
private def probeI : Directive := probeJ 0
private def keepI : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.reg (.low .rbx .W64))))
private def jmpI (l : String) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

example : stackCheck [subI 8, retI] = false := by decide +kernel
example : stackCheck [pushI, subI 4097, retI] = false := by decide +kernel
example : stackCheck [pushI, subI 8, subI 8, retI] = false := by decide +kernel
example : stackCheck [pushI, addI 8, subI 8, retI] = false := by decide +kernel
example : stackCheck [pushI, subI (-8), retI] = false := by decide +kernel
example : stackCheck [pushI, .label "x", subI 8, retI] = false := by decide +kernel
example : stackCheck [movRsp, retI] = false := by decide +kernel
example : stackCheck [pushI, addI 8, keepI, retI] = false := by decide +kernel
example : stackCheck [jmpI "nowhere", retI] = false := by decide +kernel
example : stackCheck [.label "x", jmpI "x", retI] = true := by decide +kernel
example : stackCheck [probeJ 4097, subI 8, retI] = false := by decide +kernel
example : stackCheck [probeJ 4096, subI 8, retI] = true := by decide +kernel
example : stackCheck [pushI, subI 4096, probeI, subI 4096, probeI, subI 1096, addI 9288, retI] =
    true := by decide +kernel

end StackCheckMutations

/-! The extension to groups A and B (`doc/design/EXTEND-ABC.md`, stage E0 onward):
`headline_ext : RefinementFor Enc.enc S_ext`, the mono lemmas, the existing headlines' statements
re-derived from it, and the guards. Each stage E1-E8 appends its `#check_std_axioms` lines (fully
qualified names) at the end of this file. -/
section Ext
open KrakenRefinement.Ext
open KrakenRefinement.Programs3a20 (S_xmss3a20)
example : RefinementFor Enc.enc S_ext := headline_ext
example (W : Nat) : RefinementSigFor W Enc.enc S_ext := headline_ext_sig W
example : RefinementStep1For Enc.enc S_ext := headline_ext_step1
example : RefinementFor Enc.enc S_xmss := headline_of_ext
example : RefinementFor Enc.enc S_xmss3a20 := headline_990_of_ext
example (W : Nat) : RefinementSigFor W Enc.enc S_xmss := headline_sig_of_ext W
example : S_ext = fun i => S_xmss3a20 i ∨ S_A i ∨ S_B i := rfl
example : ∀ i, S_xmss3a20 i → S_ext i := xmss3a20_le_ext
example : ∀ i, S_xmss3a20 i → S_ext i := by ext_embed
#check_std_axioms KrakenRefinement.Ext.refinementFor_mono
#check_std_axioms KrakenRefinement.Ext.refinementSigFor_mono
#check_std_axioms KrakenRefinement.Ext.refinementStep1For_mono
#check_std_axioms KrakenRefinement.Ext.xmss3a20_le_ext
#check_std_axioms KrakenRefinement.instrSim_A
#check_std_axioms KrakenRefinement.instrSim_B
#check_std_axioms KrakenRefinement.instrSim_ext
#check_std_axioms KrakenRefinement.headline_ext
#check_std_axioms KrakenRefinement.headline_ext_sig
#check_std_axioms KrakenRefinement.headline_ext_step1
#check_std_axioms KrakenRefinement.headline_of_ext
#check_std_axioms KrakenRefinement.headline_990_of_ext
#check_std_axioms KrakenRefinement.headline_sig_of_ext
#check_std_axioms KrakenRefinement.headline_ext_memcpy_witness
#check_std_axioms KrakenRefinement.headline_ext_step1_hyps
end Ext

section ConcreteExt
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := headline_ext_memcpy_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := headline_ext_step1_hyps (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteExt

#print axioms KrakenRefinement.headline_ext
#print axioms KrakenRefinement.headline_ext_step1

/-! Stage EL (`doc/design/EXTEND-ABC.md` §2.6): the step1 route over `StackDisciplineX`. -/
section ExtLift
open KrakenRefinement.Lift KrakenRefinement.Ext KrakenRefinement.Ext.Lift
open KrakenRefinement.Programs3a20 (S_xmss3a20)
example : RefinementStep1XFor Enc.enc S_ext := headline_ext_step1X
example : RefinementStep1For Enc.enc S_xmss := headline_step1_of_ext
example : RefinementStep1For Enc.enc S_xmss3a20 := headline_990_step1_of_ext
-- The derivations prove the old statements verbatim (the two sides have the same type).
example : @headline_ret_of_ext = @headline_ret := rfl
example : @headline_990_ret_of_ext = @headline_990_ret := rfl
example (p) : StackDiscipline p → StackDisciplineX p := stackDisciplineX_of
example : stackCheckX witnessProg = true ∧ stackCheck witnessProg = false :=
  ⟨stackCheckX_witness, stackCheck_witness_false⟩
#check_std_axioms KrakenRefinement.Ext.Lift.stackDisciplineX_of
#check_std_axioms KrakenRefinement.Ext.Lift.safe_kindX
#check_std_axioms KrakenRefinement.Ext.Lift.eventually_step1C_of_step1X
#check_std_axioms KrakenRefinement.Ext.Lift.stackDisciplineX_of_check
#check_std_axioms KrakenRefinement.Ext.Lift.stackCheckX_witness
#check_std_axioms KrakenRefinement.Ext.Lift.stackCheck_witness_false
#check_std_axioms KrakenRefinement.Ext.Lift.stackDisciplineX_witness
#check_std_axioms KrakenRefinement.Ext.Lift.stackCheckX_mulRet
#check_std_axioms KrakenRefinement.Ext.Lift.stackCheck_mulRet_false
#check_std_axioms KrakenRefinement.refinementStep1X_of_refinement
#check_std_axioms KrakenRefinement.refinementStep1_of_step1X
#check_std_axioms KrakenRefinement.headline_ext_step1X
#check_std_axioms KrakenRefinement.headline_ext_retX
#check_std_axioms KrakenRefinement.headline_step1_of_ext
#check_std_axioms KrakenRefinement.headline_990_step1_of_ext
#check_std_axioms KrakenRefinement.headline_ret_of_ext
#check_std_axioms KrakenRefinement.headline_990_ret_of_ext
#check_std_axioms KrakenRefinement.headline_ext_step1X_hyps
end ExtLift
/-! Stage E2 (`S_unary2`): the batch, its embedding and classifier, the non-vacuity runs. -/
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_neg64
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_neg32
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_dec64
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_dec32
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_mul64
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_mul32
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_imul1_64
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_imul1_32
#check_std_axioms KrakenRefinement.Sim.Unary2.instrSim_unary2
#check_axioms_le KrakenRefinement.Sim.Unary2.Classify.unary2B_sound [propext]
#check_std_axioms KrakenRefinement.Ext.unary2_le_ext
#check_std_axioms KrakenRefinement.Ext.unary2Prog_progIn
#check_axioms_le KrakenRefinement.Ext.unary2Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.unary2B_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.unary2_encodable
#check_std_axioms KrakenRefinement.Ext.neg_first_step
#check_std_axioms KrakenRefinement.Ext.mul_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_neg_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_mul_witness
section ConcreteUnary2
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_neg_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_mul_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteUnary2
/-! Stage E3 (`S_shift2`): the batch, its embedding and classifier, the non-vacuity runs. -/
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_sarI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_sarCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rorI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rorCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rolCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shldI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shldCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shrdI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_sarI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_sarCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rorI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rorCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rolCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shlCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shrCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shldI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shldCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shrdI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shrdCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rclI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rclCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rcrI64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rcrCL64
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rclI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rclCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rcrI32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_rcrCL32
#check_std_axioms KrakenRefinement.Sim.Shift2.instrSim_shift2
#check_axioms_le KrakenRefinement.Sim.Shift2.Classify.shift2B_sound [propext]
#check_std_axioms KrakenRefinement.Ext.shift2_le_ext
#check_std_axioms KrakenRefinement.Ext.shift2Prog_progIn
#check_axioms_le KrakenRefinement.Ext.shift2Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.shift2B_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.shift2_encodable
#check_std_axioms KrakenRefinement.Ext.sar_first_step
#check_std_axioms KrakenRefinement.Ext.rcl_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_sar_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_rcl_witness
section ConcreteShift2
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_sar_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_rcl_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteShift2
/-! Stage E4 (`S_extMisc`): the batch, its embedding and classifier, the non-vacuity runs. -/
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx8R32
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx16R32
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx8R64
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx16R64
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsxd64R
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx8M64
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsx16M64
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_movsxd64M
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_cld
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_std
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_nopN
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_jmpReg
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_jmpMem
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_callMem
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_bswap64
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_bswap32
#check_std_axioms KrakenRefinement.Model.ExtMisc.bswap_exec_run
#check_std_axioms KrakenRefinement.Sim.ExtMisc.instrSim_extMisc
#check_axioms_le KrakenRefinement.Sim.ExtMisc.Classify.extMiscB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.extMisc_le_ext
#check_std_axioms KrakenRefinement.Ext.extMiscProg_progIn
#check_axioms_le KrakenRefinement.Ext.extMiscProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.extMiscB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.extMisc_encodable
#check_std_axioms KrakenRefinement.Ext.movsxd_first_step
#check_std_axioms KrakenRefinement.Ext.jmpReg_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movsxd_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_jmp_witness
section ConcreteExtMisc
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_movsxd_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_jmp_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteExtMisc
#check_std_axioms KrakenRefinement.Sim.AluCarry.instrSim_aluCarry
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_reg32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_testRI64
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_testRI32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_inc32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_not32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_cmov32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_imul32
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_imulRI64
#check_std_axioms KrakenRefinement.Sim.Reg32.instrSim_imulRI32
#check_std_axioms KrakenRefinement.Sim.AluCarry.aluCarryB_sound
#check_std_axioms KrakenRefinement.Sim.Reg32.reg32B_sound
#check_std_axioms KrakenRefinement.Ext.aluCarry_le_ext
#check_std_axioms KrakenRefinement.Ext.reg32_le_ext
#check_std_axioms KrakenRefinement.Ext.e1_progIn
#check_std_axioms KrakenRefinement.Ext.e1_encodable
#check_std_axioms KrakenRefinement.e1_two_steps
#check_std_axioms KrakenRefinement.headline_ext_e1_witness
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rolI8
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rorI8
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rclI8
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rcrI8
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rolI16
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rorI16
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rclI16
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rcrI16
#check_std_axioms KrakenRefinement.Sim.Rot816.instrSim_rot816
#check_axioms_le KrakenRefinement.Sim.Rot816.Classify.rot816B_sound [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rol8_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rol8_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.ror8_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.ror8_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rcl8_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rcl8_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rcr8_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rcr8_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rol16_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rol16_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.ror16_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.ror16_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rcl16_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rcl16_count_test [propext]
#check_std_axioms KrakenRefinement.Sim.Rot816.Excluded.rcr16_all
#check_axioms_le KrakenRefinement.Sim.Rot816.Excluded.rcr16_count_test [propext]
#check_std_axioms KrakenRefinement.Ext.rot816_le_ext
#check_std_axioms KrakenRefinement.Ext.rot816Prog_progIn
#check_axioms_le KrakenRefinement.Ext.rot816Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rot816B_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.rot816_encodable
#check_std_axioms KrakenRefinement.Ext.rcr8_first_step
#check_std_axioms KrakenRefinement.Ext.ror16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_rcr8_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_ror16_witness
section ConcreteRot816
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rcr8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_ror16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRot816
#check_std_axioms KrakenRefinement.instrSim_transfer
#check_std_axioms KrakenRefinement.refinementFor_enc_restrict
#check_std_axioms KrakenRefinement.Enc.encExtX
#check_std_axioms KrakenRefinement.Enc.encX_length
#check_std_axioms KrakenRefinement.Ext.instrSim_ext_encX
#check_std_axioms KrakenRefinement.Ext.headline_ext_encX
#check_std_axioms KrakenRefinement.Sim.Narrow.instrSim_rr
#check_std_axioms KrakenRefinement.Sim.Narrow.instrSim_un
#check_std_axioms KrakenRefinement.Sim.Narrow.instrSim_narrow
#check_axioms_le KrakenRefinement.Sim.Narrow.Classify.narrowB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrow_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrow_encodable
#check_std_axioms KrakenRefinement.Ext.addAh_first_step
#check_std_axioms KrakenRefinement.Ext.negAx_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_addAh_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_negAx_witness
section ConcreteNarrow
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_addAh_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_negAx_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrow
/-! Stage E5 (`S_addr32`): the batch, its embedding and classifier, the non-vacuity run. -/
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_lea64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_lea32A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movLoad64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movLoad32A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movStore64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movStore32A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movStore16A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movStore8A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movMI64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movMI32A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movMI16A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movMI8A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movzx8MA
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movzx16MA
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_xorMI8A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_cmpMI8A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_xorRM64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_xorMR64A
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movzx8RAW
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movzx8HAW
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_movzx16RAW
#check_std_axioms KrakenRefinement.Sim.Addr32.instrSim_addr32
#check_axioms_le KrakenRefinement.Sim.Addr32.Classify.addr32B_sound [propext]
#check_std_axioms KrakenRefinement.Model.Addr32.effaddr_p4_run
#check_std_axioms KrakenRefinement.Sim.Addr32.krAddrIx32_eq
#check_std_axioms KrakenRefinement.Ext.addr32_le_ext
#check_std_axioms KrakenRefinement.Ext.addr32Prog_progIn
#check_axioms_le KrakenRefinement.Ext.addr32Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.addr32B_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.addr32_encodable
#check_std_axioms KrakenRefinement.Ext.lea_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_lea_witness
section ConcreteAddr32
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_lea_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteAddr32
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseMovRR
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sse
#check_std_axioms KrakenRefinement.Ext.ext_not_vex
#check_std_axioms KrakenRefinement.Ext.ext_le_extX
#check_std_axioms KrakenRefinement.instrSim_extX_scalar
#check_std_axioms KrakenRefinement.instrSim_C
#check_std_axioms KrakenRefinement.instrSim_extX
#check_std_axioms KrakenRefinement.headline_extX
#check_std_axioms KrakenRefinement.headline_ext_of_extX
#check_std_axioms KrakenRefinement.headline_990_of_extX
#check_std_axioms KrakenRefinement.headline_of_extX
#check_std_axioms KrakenRefinement.headline_extX_step1X
#check_std_axioms KrakenRefinement.Ext.sseProg_progIn
#check_std_axioms KrakenRefinement.Ext.sse_encodableX
#check_std_axioms KrakenRefinement.Ext.headline_extX_sse_witness
section ConcreteSse
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_sse_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteSse
#check_std_axioms KrakenRefinement.Sim.Narrow.instrSim_ri
#check_std_axioms KrakenRefinement.Sim.Narrow.instrSim_narrowRI
#check_axioms_le KrakenRefinement.Sim.Narrow.Classify.narrowRIB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrowRI_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowRIProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowRIProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowRIB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrowRI_encodable
#check_std_axioms KrakenRefinement.Ext.addAl_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_addAl_witness
section ConcreteNarrowRI
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_addAl_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrowRI
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRR64
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRR32
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRI64
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRI32
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_bt
#check_axioms_le KrakenRefinement.Sim.Bt.Classify.btB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.bt_le_ext
#check_std_axioms KrakenRefinement.Ext.btProg_progIn
#check_axioms_le KrakenRefinement.Ext.btProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.btB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.bt_encodable
#check_std_axioms KrakenRefinement.Ext.btRax_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_btRax_witness
section ConcreteBt
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_btRax_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBt

/-! Stage E6 (`S_string`): the batch, its embedding and classifier, the non-vacuity run. -/
#check_std_axioms KrakenRefinement.Sim.Rep.movs_iter
#check_std_axioms KrakenRefinement.Sim.Rep.stos_iter
#check_std_axioms KrakenRefinement.Sim.Rep.rep_loop
#check_std_axioms KrakenRefinement.Sim.Rep.instrSim_movs
#check_std_axioms KrakenRefinement.Sim.Rep.instrSim_stos
#check_std_axioms KrakenRefinement.Sim.Rep.instrSim_string
#check_axioms_le KrakenRefinement.Sim.Rep.Classify.stringB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.string_le_ext
#check_std_axioms KrakenRefinement.Ext.stringProg_progIn
#check_axioms_le KrakenRefinement.Ext.stringProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.stringB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.string_encodable
#check_std_axioms KrakenRefinement.Ext.repMovsb_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_repMovsb_witness
#check_std_axioms KrakenRefinement.Ext.joint_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_step1X_joint
#check_std_axioms KrakenRefinement.Ext.mulRet_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_retX_joint
section ConcreteString
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_repMovsb_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_step1X_joint (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_retX_joint (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteString
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexMovRR
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vzeroupper
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vex
#check_std_axioms KrakenRefinement.Ext.not_extX_ymm_store
#check_std_axioms KrakenRefinement.Ext.extX_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.not_extX_upstream_ops
#check_std_axioms KrakenRefinement.Model.Vex.logand_int_nat
#check_std_axioms KrakenRefinement.Model.Vex.i7_kraken_bytes
#check_std_axioms KrakenRefinement.Ext.vexProg_progIn
#check_axioms_le KrakenRefinement.Ext.vexProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.extXVB_cases [propext]
#check_std_axioms KrakenRefinement.Ext.vex_encodableX
#check_std_axioms KrakenRefinement.Ext.vex_three_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_vex_witness
#check_std_axioms KrakenRefinement.Ext.vex_two_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_vex_witness_move
section ConcreteVex
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vex_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_extX_vex_witness_move
  (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVex
-- Stage E13a
#check_std_axioms KrakenRefinement.Model.Simd.simd_add_spec_fuel_32
#check_std_axioms KrakenRefinement.Model.Simd.packedAdd_toNat
#check_std_axioms KrakenRefinement.Model.Simd.simd_add_spec_packed
#check_std_axioms KrakenRefinement.Model.Vex.vpaddd_rr_run
#check_std_axioms KrakenRefinement.Model.Vex.mulx64_run
#check_std_axioms KrakenRefinement.Model.Vex.mulx32_run
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexPaddRR
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexPadd
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_mulxRR
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_mulx
#check_std_axioms KrakenRefinement.Ext.extXCB_sound
#check_std_axioms KrakenRefinement.Ext.extXCB_cases
#check_std_axioms KrakenRefinement.Ext.vexCProg_progIn
#check_std_axioms KrakenRefinement.Ext.vexC_encodableX
#check_std_axioms KrakenRefinement.Ext.extXVB_sound
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseLoadRow
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseStoreRow
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseMovLoad
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseMovStore
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sse
#check_std_axioms KrakenRefinement.Model.Sse.rme_size16_run
#check_std_axioms KrakenRefinement.Model.Sse.wme_size16_run
#check_std_axioms KrakenRefinement.Model.Sse.sse_load_mem_run
#check_std_axioms KrakenRefinement.Model.Sse.sse_store_mem_run
#check_std_axioms KrakenRefinement.Ext.memProg_progIn
#check_axioms_le KrakenRefinement.Ext.memProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.extXVB_mem_cases [propext]
#check_axioms_le KrakenRefinement.Ext.extXB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.mem_encodableX
#check_std_axioms KrakenRefinement.Ext.startMem16_R
#check_std_axioms KrakenRefinement.Sim.Sse.storeAvx_intro
#check_std_axioms KrakenRefinement.Ext.mem16_loadBytes
#check_std_axioms KrakenRefinement.Ext.mem_four_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_mem_witness
section ConcreteSseMem
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_mem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteSseMem
-- Stage E15
#check_std_axioms KrakenRefinement.Model.Vex.rme_size32_run
#check_std_axioms KrakenRefinement.Model.Vex.vex2_decode_sib_run
#check_std_axioms KrakenRefinement.Model.Vex.vex3_decode_sib_run
#check_std_axioms KrakenRefinement.Model.Vex.vmov_a_mem_run
#check_std_axioms KrakenRefinement.Model.Vex.vmov_b_mem_run
#check_std_axioms KrakenRefinement.Sim.Vex.decode_vex_m
#check_std_axioms KrakenRefinement.Sim.Vex.vexMov_mem_front
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexLoadRowX
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexLoadRowY
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexStoreRowX
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexMovLoad
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexMovStore
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_vexMem
#check_std_axioms KrakenRefinement.Sim.Vex.vexMemB_sound
#check_std_axioms KrakenRefinement.Ext.extXMB_sound
#check_axioms_le KrakenRefinement.Ext.extXMB_cases [propext]
#check_axioms_le KrakenRefinement.Ext.vmemProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.vmemProg_progIn
#check_std_axioms KrakenRefinement.Ext.vmem_encodableX
#check_std_axioms KrakenRefinement.Ext.startMem32_R
#check_std_axioms KrakenRefinement.Ext.mem32_loadBytes
#check_std_axioms KrakenRefinement.Ext.vmem_four_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_vmem_witness
section ConcreteVexMem
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vmem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVexMem
-- Stage E14
#check_std_axioms KrakenRefinement.Model.Sse.pshufd_eq
#check_std_axioms KrakenRefinement.Model.Sse.paddd_rr_run
#check_std_axioms KrakenRefinement.Model.Sse.pshufd_rr_run
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_padddRR
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_pshufdRR
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseArithRR
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sse
#check_std_axioms KrakenRefinement.Sim.Sse.sseB_sound
#check_axioms_le KrakenRefinement.Ext.arithProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.arithCases [propext]
#check_axioms_le KrakenRefinement.Ext.extXVB_mem_cases [propext]
#check_axioms_le KrakenRefinement.Ext.extXB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.arithProg_progIn
#check_std_axioms KrakenRefinement.Ext.arith_encodableX
#check_std_axioms KrakenRefinement.Ext.arith_start_R
#check_std_axioms KrakenRefinement.Ext.arith_three_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_arith_witness
section ConcreteSseArith
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_arith_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteSseArith
-- Stage E14, memory sources
#check_std_axioms KrakenRefinement.Model.Sse.effective_addr_imm
#check_std_axioms KrakenRefinement.Model.Sse.paddd_mem_run
#check_std_axioms KrakenRefinement.Model.Sse.pshufd_mem_run
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_padddM
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_pshufdM
#check_std_axioms KrakenRefinement.Sim.Sse.instrSim_sseArithM
-- Stage S5 (MemSrc)
#check_std_axioms KrakenRefinement.Model.MemSrc.movzx64_exec_run
#check_std_axioms KrakenRefinement.Model.MemSrc.cmov64_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.cmov32_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.mul64_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.mul32_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.imul1_64_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.imul1_32_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.imul64_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.imul32_exec_run'
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_movsx8M32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_movsx16M32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_movzx8M64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_movzx16M64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_cmovM64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_cmovM32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_mulM64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_mulM32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imul1M64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imul1M32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imulRM64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imulRM32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_memSrc
#check_std_axioms KrakenRefinement.Sim.MemSrc.Classify.memSrcB_sound
#check_std_axioms KrakenRefinement.Ext.memSrc_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_memSrc
#check_std_axioms KrakenRefinement.Ext.memSrcProg_progIn
#check_std_axioms KrakenRefinement.Ext.memSrc_encodable
#check_std_axioms KrakenRefinement.Ext.startMemSrc_R
#check_std_axioms KrakenRefinement.Ext.memSrc_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_memSrc_witness
#check_axioms_le KrakenRefinement.Ext.memSrcProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.memSrcB_rejects [propext]
section ConcreteMemSrc
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_memSrc_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteMemSrc
-- Stage S5 (MemSrc), group C: mulx with a memory source
#check_std_axioms KrakenRefinement.Model.MemSrc.mulx64_exec_run
#check_std_axioms KrakenRefinement.Model.MemSrc.mulx32_exec_run
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_mulxM64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_mulxM32
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_mulxMem
#check_std_axioms KrakenRefinement.Ext.extXS5B_sound
#check_std_axioms KrakenRefinement.Ext.mulxMemProg_progIn
#check_std_axioms KrakenRefinement.Ext.mulxMem_encodableX
#check_std_axioms KrakenRefinement.Ext.startMulxMem_R
#check_std_axioms KrakenRefinement.Ext.mulxMem_run
#check_std_axioms KrakenRefinement.Ext.headline_extX_mulxMem_witness
#check_axioms_le KrakenRefinement.Ext.mulxMemB_cases [propext]
#check_axioms_le KrakenRefinement.Ext.mulxMemProg_classified [propext]
section ConcreteMulxMem
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_mulxMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteMulxMem

-- Stage S5: the remaining new theorems (effect lemmas, helpers, witness steps)
#check_std_axioms KrakenRefinement.Ext.load_at
#check_std_axioms KrakenRefinement.Ext.memSrcHost_progIn
#check_std_axioms KrakenRefinement.Ext.memSrcImage_check
#check_std_axioms KrakenRefinement.Ext.memSrc_end
#check_std_axioms KrakenRefinement.Ext.memSrc_wf
#check_std_axioms KrakenRefinement.Ext.msMem_0_8
#check_std_axioms KrakenRefinement.Ext.msMem_12_4
#check_std_axioms KrakenRefinement.Ext.msMem_3_1
#check_std_axioms KrakenRefinement.Ext.msMem_6_2
#check_std_axioms KrakenRefinement.Ext.msMem_7_1
#check_std_axioms KrakenRefinement.Ext.msMem_8_2
#check_std_axioms KrakenRefinement.Ext.msMem_8_4
#check_std_axioms KrakenRefinement.Ext.msMem_8_8
#check_std_axioms KrakenRefinement.Ext.msMem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.msMem_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.ms_step_0
#check_std_axioms KrakenRefinement.Ext.ms_step_1
#check_std_axioms KrakenRefinement.Ext.ms_step_10
#check_std_axioms KrakenRefinement.Ext.ms_step_11
#check_std_axioms KrakenRefinement.Ext.ms_step_2
#check_std_axioms KrakenRefinement.Ext.ms_step_3
#check_std_axioms KrakenRefinement.Ext.ms_step_4
#check_std_axioms KrakenRefinement.Ext.ms_step_5
#check_std_axioms KrakenRefinement.Ext.ms_step_6
#check_std_axioms KrakenRefinement.Ext.ms_step_7
#check_std_axioms KrakenRefinement.Ext.ms_step_8
#check_std_axioms KrakenRefinement.Ext.ms_step_9
#check_std_axioms KrakenRefinement.Ext.mulxMemB_sound
#check_std_axioms KrakenRefinement.Ext.mulxMemHost_progIn
#check_std_axioms KrakenRefinement.Ext.mulxMemImage_checkX
#check_std_axioms KrakenRefinement.Ext.mulxMem_end
#check_std_axioms KrakenRefinement.Ext.mulxMem_wf
#check_std_axioms KrakenRefinement.Ext.mx_step_0
#check_std_axioms KrakenRefinement.Ext.mx_step_1
#check_std_axioms KrakenRefinement.Model.MemSrc.dispatch_cmovcc_run
#check_std_axioms KrakenRefinement.Model.MemSrc.dispatch_imulAF_run
#check_std_axioms KrakenRefinement.Sim.MemSrc.cmovM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.cmovM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.encX_mulxMem
#check_std_axioms KrakenRefinement.Sim.MemSrc.enc_vexMemG
#check_std_axioms KrakenRefinement.Sim.MemSrc.imul1M32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.imul1M64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.imulRM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.imulRM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.movsxM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.movzxM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.mulM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.mulM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.mulxM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.mulxM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.mulxMem_front
#check_std_axioms KrakenRefinement.Sim.MemSrc.sw32_zx64
#check_std_axioms KrakenRefinement.Sim.MemSrc.sx_mem16_32
#check_std_axioms KrakenRefinement.Sim.MemSrc.sx_mem8_32
#check_std_axioms KrakenRefinement.Sim.MemSrc.zx_mem32_self
#check_std_axioms KrakenRefinement.Sim.MemSrc.zx_mem64
#check_std_axioms KrakenRefinement.Sim.MemSrc.zx_mem64_self
-- Stage S5 (MemSrc), pass 2: imul r, [m], imm
#check_std_axioms KrakenRefinement.Model.MemSrc.effective_addr_nib
#check_std_axioms KrakenRefinement.Model.MemSrc.operand_mem_run_nib
#check_std_axioms KrakenRefinement.Model.MemSrc.imul_rmi64_exec_run'
#check_std_axioms KrakenRefinement.Model.MemSrc.imul_rmi32_exec_run'
#check_std_axioms KrakenRefinement.Sim.MemSrc.firstFit_append
#check_std_axioms KrakenRefinement.Sim.MemSrc.ff_ashape
#check_std_axioms KrakenRefinement.Sim.MemSrc.enc_ashape_imm
#check_std_axioms KrakenRefinement.Sim.MemSrc.enc_imulRMI64
#check_std_axioms KrakenRefinement.Sim.MemSrc.enc_imulRMI32
#check_std_axioms KrakenRefinement.Sim.MemSrc.imulRMI64_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.imulRMI32_instrEffect
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imulRMI64
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_imulRMI32
#check_std_axioms KrakenRefinement.Ext.imulRmiProg_progIn
#check_std_axioms KrakenRefinement.Ext.imulRmi_wf
#check_std_axioms KrakenRefinement.Ext.imulRmiImage_check
#check_std_axioms KrakenRefinement.Ext.imulRmi_end
#check_std_axioms KrakenRefinement.Ext.imulRmi_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.imulRmi_encodable
#check_std_axioms KrakenRefinement.Ext.imulRmiHost_progIn
#check_std_axioms KrakenRefinement.Ext.startImulRmi_R
#check_std_axioms KrakenRefinement.Ext.im_step_0
#check_std_axioms KrakenRefinement.Ext.im_step_1
#check_std_axioms KrakenRefinement.Ext.im_step_2
#check_std_axioms KrakenRefinement.Ext.im_step_3
#check_std_axioms KrakenRefinement.Ext.imulRmi_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_imulRmi_witness
#check_axioms_le KrakenRefinement.Ext.imulRmiProg_classified [propext]
section ConcreteImulRmi
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_imulRmi_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteImulRmi
-- Stage S5 (MemSrc), pass 2, group C: vpaddd with a memory source
#check_std_axioms KrakenRefinement.Model.MemSrc.vpaddd_rm_run
#check_std_axioms KrakenRefinement.Sim.MemSrc.encX_vpadddMem
#check_std_axioms KrakenRefinement.Sim.MemSrc.vpadddMX_eff
#check_std_axioms KrakenRefinement.Sim.MemSrc.vpadddMY_eff
#check_std_axioms KrakenRefinement.Sim.MemSrc.vecAddM_zmmVec
#check_std_axioms KrakenRefinement.Sim.MemSrc.vpadddMem_front
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_vpadddMX
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_vpadddMY
#check_std_axioms KrakenRefinement.Sim.MemSrc.instrSim_vpadddMem
#check_std_axioms KrakenRefinement.Ext.vpadddMemB_sound
#check_std_axioms KrakenRefinement.Ext.extXS5VB_sound
#check_std_axioms KrakenRefinement.Ext.vpmProg_progIn
#check_std_axioms KrakenRefinement.Ext.vpm_wf
#check_std_axioms KrakenRefinement.Ext.vpmImage_checkX
#check_std_axioms KrakenRefinement.Ext.vpm_end
#check_std_axioms KrakenRefinement.Ext.vpm_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.vpm_encodableX
#check_std_axioms KrakenRefinement.Ext.vpmHost_progIn
#check_std_axioms KrakenRefinement.Ext.startVpm_R
#check_std_axioms KrakenRefinement.Ext.vpm_step_0
#check_std_axioms KrakenRefinement.Ext.vpm_step_1
#check_std_axioms KrakenRefinement.Ext.vpm_run
#check_std_axioms KrakenRefinement.Ext.headline_extX_vpm_witness
#check_axioms_le KrakenRefinement.Ext.vpadddMemB_cases [propext]
#check_axioms_le KrakenRefinement.Ext.vpmProg_classified [propext]
section ConcreteVpm
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vpm_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVpm

-- Stage S2 (`MemIx`, round 2): base+index addressing residue (a)
#check_std_axioms KrakenRefinement.Model.MemIx.mov_load32_pf_exec_run
#check_std_axioms KrakenRefinement.Model.MemIx.mov_store32_pf_exec_run
#check_std_axioms KrakenRefinement.Model.MemIx.alu_eg_mem_pf_run
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movLoad32Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movStore32Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movMI64Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movMI32Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movMI16Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movMI8Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_xorMR64Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movLoad64Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_movStore64Ix
#check_std_axioms KrakenRefinement.Sim.MemIx.instrSim_memIx
#check_std_axioms KrakenRefinement.Ext.memIx_le_ext
#check_std_axioms KrakenRefinement.Ext.memIxProg_progIn
#check_std_axioms KrakenRefinement.Ext.memIx_encodable
#check_std_axioms KrakenRefinement.Ext.memIx_seven_steps
#check_std_axioms KrakenRefinement.Ext.memIxMem6_bytes
#check_std_axioms KrakenRefinement.Ext.startMemIx_R
#check_std_axioms KrakenRefinement.Ext.headline_ext_memIx_witness
#check_axioms_le KrakenRefinement.Sim.MemIx.memIxB_sound [propext]
#check_axioms_le KrakenRefinement.Ext.memIxProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.memIxB_cases [propext]
#check_std_axioms KrakenRefinement.Ext.memIxImage_check
section ConcreteMemIx
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_memIx_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteMemIx
-- Stage S3 (round 2): `bts`, `btc` on a register base, after the lean-sail bump (I-8 fixed)
#check_std_axioms KrakenRefinement.Model.LeanSail.set_slice_int_I8_main
#check_std_axioms KrakenRefinement.Model.LeanSail.set_slice_int_I8_v6
#check_std_axioms KrakenRefinement.Model.LeanSail.assert_eq_v6
#check_std_axioms KrakenRefinement.Model.Bts.set_slice_int_one_eq
#check_std_axioms KrakenRefinement.Model.Bts.bits_changeSlice_bit
#check_std_axioms KrakenRefinement.Model.Bts.bts_ab_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc_bb_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.bts32_ab_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc32_bb_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.bts_ba_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc_ba_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.bts32_ba_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc32_ba_exec_run
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRR64
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRR32
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRI64
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRI32
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRR64
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRR32
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRI64
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRI32
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_bts
#check_axioms_le KrakenRefinement.Sim.Bts.Classify.btsB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.bts_le_ext
#check_std_axioms KrakenRefinement.Ext.btsProg_progIn
#check_axioms_le KrakenRefinement.Ext.btsProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.btsB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.bts_encodable
#check_std_axioms KrakenRefinement.Ext.btsRax_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_btsRax_witness
section ConcreteBts
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_btsRax_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBts
-- Stage S3 (round 2), pass 2: `bts`, `btc` on a 16-bit register base (`S_bts16`)
#check_std_axioms KrakenRefinement.Model.Bts.bts16_ab_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc16_bb_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.bts16_ba_exec_run
#check_std_axioms KrakenRefinement.Model.Bts.btc16_ba_exec_run
#check_std_axioms KrakenRefinement.Sim.Bts.decode_66_two
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRR16
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btsRI16
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRR16
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_btcRI16
#check_std_axioms KrakenRefinement.Sim.Bts.instrSim_bts16
#check_axioms_le KrakenRefinement.Sim.Bts.Classify.bts16B_sound [propext]
#check_std_axioms KrakenRefinement.Ext.bts16_le_ext
#check_std_axioms KrakenRefinement.Ext.bts16Prog_progIn
#check_axioms_le KrakenRefinement.Ext.bts16Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.bts16B_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.bts16_encodable
#check_std_axioms KrakenRefinement.Ext.bts16Ax_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_bts16Ax_witness
section ConcreteBts16
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_bts16Ax_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBts16
-- Stage S3 (round 2), review round 1: a `btc` immediate-form run through `headline_ext`
#check_std_axioms KrakenRefinement.Ext.btcR11_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_btcR11_witness
section ConcreteBtc
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_btcR11_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBtc
-- Stage S6 (round 2), narrow shifts
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_sarI8
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_sarCL8
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shlCL8
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shrCL8
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_sarI16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_sarCL16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shlI16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shlCL16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shrI16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_shrCL16
#check_std_axioms KrakenRefinement.Sim.NarrowShift.sar8_sim
#check_std_axioms KrakenRefinement.Sim.NarrowShift.sar16_sim
#check_std_axioms KrakenRefinement.Sim.NarrowShift.shl16_sim
#check_std_axioms KrakenRefinement.Sim.NarrowShift.shr16_sim
#check_std_axioms KrakenRefinement.Sim.NarrowShift.instrSim_narrowShift
#check_axioms_le KrakenRefinement.Sim.NarrowShift.Classify.narrowShiftB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrowShift_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowShiftProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowShiftProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowShiftB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrowShift_encodable
#check_std_axioms KrakenRefinement.Ext.sarCl8_first_step
#check_std_axioms KrakenRefinement.Ext.shr16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_sarCl8_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_shr16_witness
section ConcreteNarrowShift
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_sarCl8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_shr16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrowShift
-- Stage S6 (round 2), narrow adc/sbb
#check_std_axioms KrakenRefinement.Model.NarrowCarry.adc1_run
#check_std_axioms KrakenRefinement.Model.NarrowCarry.sbb1_run
#check_std_axioms KrakenRefinement.Model.NarrowCarry.adc2_run
#check_std_axioms KrakenRefinement.Model.NarrowCarry.sbb2_run
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.crr_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.cri_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.kst_flags
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.instrSim_crr
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.instrSim_cri
#check_std_axioms KrakenRefinement.Sim.NarrowCarry.instrSim_narrowCarry
#check_axioms_le KrakenRefinement.Sim.NarrowCarry.Classify.narrowCarryB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrowCarry_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowCarryProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowCarryProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowCarryB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrowCarry_encodable
#check_std_axioms KrakenRefinement.Ext.adcHigh_first_step
#check_std_axioms KrakenRefinement.Ext.sbbShort_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_adcHigh_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_sbbShort_witness
section ConcreteNarrowCarry
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_adcHigh_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_sbbShort_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrowCarry
-- Stage S6 (round 2), narrow one-operand mul/imul
#check_std_axioms KrakenRefinement.Model.NarrowMul.nflags_tail
#check_std_axioms KrakenRefinement.Model.NarrowMul.nmul8_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMul.nimul8_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMul.nmul16_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMul.nimul16_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMul.mul8_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMul.imul8_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMul.mul16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMul.imul16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMul.instrSim_nmul8
#check_std_axioms KrakenRefinement.Sim.NarrowMul.instrSim_nmul16
#check_std_axioms KrakenRefinement.Sim.NarrowMul.instrSim_narrowMul
#check_axioms_le KrakenRefinement.Sim.NarrowMul.Classify.narrowMulB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrowMul_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowMulProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowMulProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowMulB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrowMul_encodable
#check_std_axioms KrakenRefinement.Ext.mulHigh_first_step
#check_std_axioms KrakenRefinement.Ext.imulDx_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_mulHigh_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_imulDx_witness
section ConcreteNarrowMul
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_mulHigh_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_imulDx_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrowMul
-- Stage S6 (round 2), 16-bit two- and three-operand imul
#check_std_axioms KrakenRefinement.Model.NarrowImul.nimul_rm16_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowImul.nimul_rmi16_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowImul.imulRR16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowImul.imulRI16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowImul.enc_imul16_rr
#check_std_axioms KrakenRefinement.Sim.NarrowImul.enc_imul16_ri
#check_std_axioms KrakenRefinement.Sim.NarrowImul.decode_66_0f
#check_std_axioms KrakenRefinement.Sim.NarrowImul.rri_decode
#check_std_axioms KrakenRefinement.Sim.NarrowImul.instrSim_imulRR16
#check_std_axioms KrakenRefinement.Sim.NarrowImul.instrSim_imulRI16
#check_std_axioms KrakenRefinement.Sim.NarrowImul.instrSim_narrowImul
#check_axioms_le KrakenRefinement.Sim.NarrowImul.Classify.narrowImulB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.narrowImul_le_ext
#check_std_axioms KrakenRefinement.Ext.narrowImulProg_progIn
#check_axioms_le KrakenRefinement.Ext.narrowImulProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.narrowImulB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.narrowImul_encodable
#check_std_axioms KrakenRefinement.Ext.imulRR_first_step
#check_std_axioms KrakenRefinement.Ext.imulRI_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_imulRR_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_imulRI_witness
section ConcreteNarrowImul
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_imulRR_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_imulRI_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteNarrowImul
/-! Stage S1 (`BitCount`): tzcnt, lzcnt, popcnt, bsr register forms at 64 and 32 bits. -/
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_eq
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_eq
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_eq
#check_std_axioms KrakenRefinement.Model.BitCount.toNat_ctz
#check_std_axioms KrakenRefinement.Model.BitCount.toNat_clz
#check_std_axioms KrakenRefinement.Model.BitCount.toNat_cpop'
#check_std_axioms KrakenRefinement.Model.BitCount.toNat_bsr
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_zero_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr32_zero_exec_run
#check_std_axioms KrakenRefinement.Sim.BitCount.decode_pre
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRR64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRR32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRR64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRR32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRR64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRR32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRR64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRR32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bitCount
#check_axioms_le KrakenRefinement.Sim.BitCount.Classify.bitCountB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.bitCount_le_ext
#check_std_axioms KrakenRefinement.Ext.bitCountProg_progIn
#check_axioms_le KrakenRefinement.Ext.bitCountProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.bitCountB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.bitCount_encodable
#check_std_axioms KrakenRefinement.Ext.tzcntRax_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_tzcnt_witness
section ConcreteBitCount
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_tzcnt_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBitCount
/-! Stage S1 pass 2 (`BitCount`): the register forms at 16 bits. -/
#check_std_axioms KrakenRefinement.Model.BitCount.pre_66_F3_run
#check_std_axioms KrakenRefinement.Model.BitCount.pre_66_F3_rex_run
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr16_zero_exec_run
#check_std_axioms KrakenRefinement.Sim.BitCount.decode_pre16
#check_std_axioms KrakenRefinement.Sim.BitCount.tzcnt16_instrEffect
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRR16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRR16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRR16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRR16
/-! Stage S1 pass 2 (`BitCount`): the memory-source forms at address size 64. -/
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m64_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m64_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m64_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m64_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m64_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m32_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m16_exec_run
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m16_exec_run
#check_std_axioms KrakenRefinement.Sim.BitCount.scan_pre
#check_std_axioms KrakenRefinement.Sim.BitCount.decode_mem
#check_std_axioms KrakenRefinement.Sim.BitCount.operand_mem_bytes
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRM64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRM64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRM64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRM64
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRM32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRM32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRM32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRM32
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_tzcntRM16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_lzcntRM16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_popcntRM16
#check_std_axioms KrakenRefinement.Sim.BitCount.instrSim_bsrRM16
/-! Stage S1 pass 3 (`S_bmi2`): `shlx`/`sarx`/`shrx`/`rorx` register forms at 64 and 32 bits. -/
#check_std_axioms KrakenRefinement.Model.Vex.dispatch_shx
#check_std_axioms KrakenRefinement.Model.Vex.shx64_run
#check_std_axioms KrakenRefinement.Model.Vex.shx32_run
#check_std_axioms KrakenRefinement.Sim.Vex.encX_shx
#check_std_axioms KrakenRefinement.Sim.Vex.shx64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Vex.shx32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Vex.shx_fetch
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shx64
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shx32
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shlxRR64
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_sarxRR64
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shrxRR64
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shlxRR32
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_sarxRR32
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_shrxRR32
#check_std_axioms KrakenRefinement.Model.Vex.vex3_decode_run3
#check_std_axioms KrakenRefinement.Model.Vex.dispatch_rorx
#check_std_axioms KrakenRefinement.Model.Vex.rorx_spec_8
#check_std_axioms KrakenRefinement.Model.Vex.rorx_spec_4
#check_std_axioms KrakenRefinement.Model.Vex.rorx64_run
#check_std_axioms KrakenRefinement.Model.Vex.rorx32_run
#check_std_axioms KrakenRefinement.Sim.Vex.encX_rorx
#check_std_axioms KrakenRefinement.Sim.Vex.rorx64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Vex.rorx32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Vex.decode_vex3a
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_rorxRR64
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_rorxRR32
#check_std_axioms KrakenRefinement.Sim.Vex.instrSim_bmi2
#check_std_axioms KrakenRefinement.Sim.Vex.bmi2B_sound
#check_std_axioms KrakenRefinement.Ext.extXBB_sound
#check_std_axioms KrakenRefinement.Ext.extXBB_cases
#check_std_axioms KrakenRefinement.Ext.bmi2Image_checkX
#check_std_axioms KrakenRefinement.Ext.bmi2_encodableX
#check_std_axioms KrakenRefinement.Ext.bmi2_eight_steps
#check_std_axioms KrakenRefinement.Ext.headline_extX_bmi2_witness
#check_std_axioms KrakenRefinement.instrSim_C
#check_std_axioms KrakenRefinement.headline_extX
#check_std_axioms KrakenRefinement.Ext.not_extX_upstream_ops
section ConcreteBmi2
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_bmi2_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBmi2
/-! Stage S1 (`BitCount`): a Kraken run through all 24 forms. -/
#check_std_axioms KrakenRefinement.Ext.bitCountRunProg_progIn
#check_std_axioms KrakenRefinement.Ext.bitCountRunImage_check
#check_std_axioms KrakenRefinement.Ext.bcRegs11_vals
#check_std_axioms KrakenRefinement.Ext.bitCountRun_encodable
#check_std_axioms KrakenRefinement.Ext.startBitCount_R
#check_std_axioms KrakenRefinement.Ext.bitCountRun_steps
#check_std_axioms KrakenRefinement.Ext.headline_ext_bitCountRun_witness
section ConcreteBitCountRun
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_bitCountRun_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBitCountRun
-- Stage S4 (read-modify-write), ALU family
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_eg_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_ge_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_ei_run
#check_std_axioms KrakenRefinement.Sim.Rmw.bop_spec_all
#check_std_axioms KrakenRefinement.Sim.Rmw.loadW_all
#check_std_axioms KrakenRefinement.Sim.Rmw.storeW_all
#check_std_axioms KrakenRefinement.Sim.Rmw.bop_mr_all
#check_std_axioms KrakenRefinement.Sim.Rmw.bop_rm_all
#check_std_axioms KrakenRefinement.Sim.Rmw.bop_mi_all
#check_std_axioms KrakenRefinement.Sim.Rmw.bop_mr_intro
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_bop_mr
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_bop_rm
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_bop_mi
#check_std_axioms KrakenRefinement.Sim.Rmw.mem_decode
#check_std_axioms KrakenRefinement.Sim.Rmw.rmw_finish
#check_std_axioms KrakenRefinement.Sim.Rmw.rr_finish_all
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMR
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopRM
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMI
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwAlu
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwAluB_sound
#check_std_axioms KrakenRefinement.Ext.rmwAlu_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwAluProg_progIn
#check_axioms_le KrakenRefinement.Ext.rmwAluProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwAluB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.rmwAlu_encodable
#check_std_axioms KrakenRefinement.Ext.startRmw_R
#check_std_axioms KrakenRefinement.Ext.addMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_addMem_witness
section ConcreteRmwAlu
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_addMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwAlu
-- Stage S4 (read-modify-write), adc/sbb family (pass 2)
#check_std_axioms KrakenRefinement.Model.AluCarry.gpr_adc_spec_1_run
#check_std_axioms KrakenRefinement.Model.AluCarry.gpr_sbb_spec_1_run
#check_std_axioms KrakenRefinement.Model.AluCarry.gpr_adc_spec_2_run
#check_std_axioms KrakenRefinement.Model.AluCarry.gpr_sbb_spec_2_run
#check_std_axioms KrakenRefinement.Model.AluCarry.adc_spec_816
#check_std_axioms KrakenRefinement.Model.AluCarry.sbb_spec_816
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_mr_all
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_mi_all
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_rm_all
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_mr_intro
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_cop_mr
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_cop_rm
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_cop_mi
#check_std_axioms KrakenRefinement.Sim.Rmw.dispatch_ceg
#check_std_axioms KrakenRefinement.Sim.Rmw.dispatch_cge
#check_std_axioms KrakenRefinement.Sim.Rmw.gi_dispatch_memC
#check_std_axioms KrakenRefinement.Sim.Rmw.dispatch83_memC
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_kst_eq
#check_std_axioms KrakenRefinement.Sim.Rmw.cop_spec_all
#check_std_axioms KrakenRefinement.Sim.Rmw.rmw_finish_st
#check_std_axioms KrakenRefinement.Sim.Rmw.rr_finish_st
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMR
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copRM
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMI
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwCarry
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwCarryB_sound
#check_std_axioms KrakenRefinement.Ext.rmwCarry_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwCarryProg_progIn
#check_axioms_le KrakenRefinement.Ext.rmwCarryProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwCarryB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.rmwCarry_encodable
#check_std_axioms KrakenRefinement.Ext.startCarry_R
#check_std_axioms KrakenRefinement.Ext.adcMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_adcMem_witness
section ConcreteRmwCarry
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_adcMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwCarry
-- Stage S4 (read-modify-write), unary family (pass 2)
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_incdec_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_neg_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_not_run
#check_std_axioms KrakenRefinement.Sim.Rmw.uop_mem_all
#check_std_axioms KrakenRefinement.Sim.Rmw.uop_mem_intro
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_uop_mem
#check_std_axioms KrakenRefinement.Sim.Rmw.uOpc_facts_all
#check_std_axioms KrakenRefinement.Sim.Rmw.select_size_uall
#check_std_axioms KrakenRefinement.Sim.Rmw.inc_kst_all
#check_std_axioms KrakenRefinement.Sim.Rmw.dec_kst_all
#check_std_axioms KrakenRefinement.Sim.Rmw.neg_kst_all
#check_std_axioms KrakenRefinement.Sim.Rmw.neg_cf_all
#check_std_axioms KrakenRefinement.Sim.Rmw.arith_spec_all
#check_std_axioms KrakenRefinement.Sim.Rmw.rmw_finish_keep
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_uopM
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwUnary
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwUnaryB_sound
#check_std_axioms KrakenRefinement.Ext.rmwUnary_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwUnaryProg_progIn
#check_axioms_le KrakenRefinement.Ext.rmwUnaryProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwUnaryB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.rmwUnary_encodable
#check_std_axioms KrakenRefinement.Ext.startNegM_R
#check_std_axioms KrakenRefinement.Ext.negMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_negMem_witness
section ConcreteRmwUnary
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_negMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwUnary
-- Stage S4 (read-modify-write), group-2 family at widths 32 and 64 (pass 3)
#check_std_axioms KrakenRefinement.Model.Rmw.mask_trunc_val
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2_ib_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2_one_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2_cl_run
#check_std_axioms KrakenRefinement.Sim.Rmw.sop_mem_all
#check_std_axioms KrakenRefinement.Sim.Rmw.rmw_finish_wur
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rol32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_ror32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcl32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcr32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shl32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shr32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_sar32
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rol64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_ror64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcl64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcr64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shl64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shr64
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_sar64
#check_std_axioms KrakenRefinement.Sim.Rmw.forms_sop
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_sop_ff
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_sop_m
#check_std_axioms KrakenRefinement.Sim.Rmw.cnt_mask
#check_std_axioms KrakenRefinement.Sim.Rmw.cnt_one
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopM
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_all
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwShift
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwShiftB_sound
#check_std_axioms KrakenRefinement.Ext.rmwShift_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwShiftProg_progIn
#check_std_axioms KrakenRefinement.Ext.rmwShift_encodable
#check_std_axioms KrakenRefinement.Ext.startShlM_R
#check_std_axioms KrakenRefinement.Ext.shlMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_shlMem_witness
#check_axioms_le KrakenRefinement.Ext.rmwShiftProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwShiftB_rejects [propext]
section ConcreteRmwShift
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_shlMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwShift
-- Stage S4 (read-modify-write), group-2 family at widths 8 and 16 (pass 4)
#check_std_axioms KrakenRefinement.Model.Rmw.sar8_spec_zero
#check_std_axioms KrakenRefinement.Model.Rmw.sar8_spec_one
#check_std_axioms KrakenRefinement.Model.Rmw.sar8_spec_mid
#check_std_axioms KrakenRefinement.Model.Rmw.sar8_spec_big
#check_std_axioms KrakenRefinement.Model.Rmw.shl16_spec_zero
#check_std_axioms KrakenRefinement.Model.Rmw.shl16_spec_one
#check_std_axioms KrakenRefinement.Model.Rmw.shl16_spec_mid
#check_std_axioms KrakenRefinement.Model.Rmw.shl16_spec_big
#check_std_axioms KrakenRefinement.Model.Rmw.shr16_spec_zero
#check_std_axioms KrakenRefinement.Model.Rmw.shr16_spec_one
#check_std_axioms KrakenRefinement.Model.Rmw.shr16_spec_mid
#check_std_axioms KrakenRefinement.Model.Rmw.shr16_spec_big
#check_std_axioms KrakenRefinement.Model.Rmw.sar16_spec_zero
#check_std_axioms KrakenRefinement.Model.Rmw.sar16_spec_one
#check_std_axioms KrakenRefinement.Model.Rmw.sar16_spec_mid
#check_std_axioms KrakenRefinement.Model.Rmw.sar16_spec_big
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2b_ib_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2b_one_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_grp2b_cl_run
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rol8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rol16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_ror8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_ror16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcl8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcl16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcr8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_rcr16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shl8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shl16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shr8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_shr16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_sar8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagree_sar16
#check_std_axioms KrakenRefinement.Sim.Rmw.enc_sop_mw
#check_std_axioms KrakenRefinement.Sim.Rmw.ncount_le
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMN
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeN_all
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwShiftN
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwShiftNB_sound
#check_std_axioms KrakenRefinement.Ext.rmwShiftN_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwShiftNProg_progIn
#check_std_axioms KrakenRefinement.Ext.rmwShiftN_encodable
#check_std_axioms KrakenRefinement.Ext.startRolM_R
#check_std_axioms KrakenRefinement.Ext.rolMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_rolMem_witness
#check_axioms_le KrakenRefinement.Ext.rmwShiftNProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwShiftNB_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.rmwShiftNB_rot_bound [propext]
section ConcreteRmwShiftN
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rolMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwShiftN
-- Stage S4 (read-modify-write), close-out: one-step runs through the remaining operand kinds
#check_std_axioms KrakenRefinement.Ext.addImm_first_step
#check_std_axioms KrakenRefinement.Ext.addRm_first_step
#check_std_axioms KrakenRefinement.Ext.test_first_step
#check_std_axioms KrakenRefinement.Ext.sarCl_first_step
#check_std_axioms KrakenRefinement.Ext.notMem_first_step
#check_std_axioms KrakenRefinement.Ext.shl1Mem_first_step
#check_std_axioms KrakenRefinement.Ext.rmwAlu_R_at
#check_std_axioms KrakenRefinement.Ext.rmwAlu_headline
#check_std_axioms KrakenRefinement.Ext.headline_ext_addImm_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_addRm_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_test_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_sarCl_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_notMem_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_shl1Mem_witness
section ConcreteRmwKinds
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_addImm_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_addRm_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_test_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_sarCl_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_notMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_shl1Mem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwKinds
-- Stage S4b (read-modify-write): shld/shrd [m], r, imm8|cl at widths 32 and 64
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_shxd_ib_run
#check_std_axioms KrakenRefinement.Model.Rmw.rmw_shxd_cl_run
#check_std_axioms KrakenRefinement.Sim.Rmw.shxd_mem_all
#check_std_axioms KrakenRefinement.Sim.Rmw.xagree_shld64
#check_std_axioms KrakenRefinement.Sim.Rmw.xagree_shrd64
#check_std_axioms KrakenRefinement.Sim.Rmw.xagree_shld32
#check_std_axioms KrakenRefinement.Sim.Rmw.xagree_shrd32
#check_std_axioms KrakenRefinement.Sim.Rmw.xagree_all
#check_std_axioms KrakenRefinement.Sim.Rmw.shxdByte_bv
#check_std_axioms KrakenRefinement.Sim.Rmw.forms_shxd
#check_std_axioms KrakenRefinement.Sim.Rmw.shxd_src_run
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_shxdM
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwShxd
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwShxdB_sound
#check_std_axioms KrakenRefinement.Ext.rmwShxd_le_ext
#check_std_axioms KrakenRefinement.Ext.rmwShxdProg_progIn
#check_std_axioms KrakenRefinement.Ext.rmwShxd_encodable
#check_std_axioms KrakenRefinement.Ext.startShxd_R
#check_std_axioms KrakenRefinement.Ext.shxd_steps
#check_std_axioms KrakenRefinement.Ext.headline_ext_shxdMem_witness
#check_std_axioms KrakenRefinement.Ext.rmwShxd_not_upstreamOp
#check_std_axioms KrakenRefinement.Sim.Rmw.shxdByte_cr
#check_axioms_le KrakenRefinement.Ext.rmwShxdProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwShxdB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_rmwShxd
#check_std_axioms KrakenRefinement.Ext.rmwShxdHost_progIn
#check_std_axioms KrakenRefinement.Ext.rmwShxd_wf
#check_std_axioms KrakenRefinement.Ext.rmwShxdImage_check
#check_std_axioms KrakenRefinement.Ext.rmwShxd_end
#check_std_axioms KrakenRefinement.Ext.shxdMem_codeDisjoint
section ConcreteRmwShxd
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_shxdMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwShxd
/-! Stage S7 (`AddrAny`): the generic address bridge, the any-operand memory forms (rip-relative,
base-less, base with or without index, at address size 64), four address-size-32 `movsx` forms,
the batch `S_addrAny`, and a Kraken run through a rip-relative, two base-less and an
address-size-32 load. -/
#check_std_axioms KrakenRefinement.Model.effaddr_rip_k_run
#check_std_axioms KrakenRefinement.Model.effaddr_nobase_run
#check_std_axioms KrakenRefinement.Model.effaddr_k_irrel
#check_std_axioms KrakenRefinement.Model.AddrAny.operand_mem_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.movmi8_exec_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.movmi16_exec_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.movmi64_exec_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.movmi32_exec_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.alu_ei_mem8_exec_run_k
#check_std_axioms KrakenRefinement.Model.AddrAny.mov_load64_pf_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.mov_store64_pf_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.lea64_pf_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.alu_ge_mem_pf_run
#check_std_axioms KrakenRefinement.Model.AddrAny.movsx67_exec_run
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny_reg
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny_rip
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny_none
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny_noneIx
#check_std_axioms KrakenRefinement.Sim.AddrAny.memMod_rip
#check_std_axioms KrakenRefinement.Sim.AddrAny.memMod_nobase
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_one
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_gshape
#check_std_axioms KrakenRefinement.Sim.AddrAny.gshape_split
#check_std_axioms KrakenRefinement.Sim.AddrAny.opAtG_of_opAt
#check_std_axioms KrakenRefinement.Sim.AddrAny.sibN_fields
#check_std_axioms KrakenRefinement.Sim.AddrAny.modrm_sib_p
#check_std_axioms KrakenRefinement.Sim.AddrAny.operand_any
#check_std_axioms KrakenRefinement.Sim.AddrAny.ff_one
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imm_one
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_gshape_imm
#check_std_axioms KrakenRefinement.Sim.AddrAny.movLoad64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.lea64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movLoad64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lea64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.dispatch_13_lck
#check_std_axioms KrakenRefinement.Sim.AddrAny.dispatch_1B_lck
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_adcRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sbbRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movLoad32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movLoad32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.xorMR64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorMR64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore8Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI8Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.lea32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lea32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzx8MAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzx16MAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx8MAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx16MAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsxM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzxM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx8M64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx16M64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsxM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsxd64MAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_xorMI8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_cmpMI8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.xorMI8Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmpMI8Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorMI8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmpMI8Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.sw32_zx64
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.tzcntM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.lzcntM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.popcntM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.bsrM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.tzcntM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.lzcntM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.popcntM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.bsrM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.tzcntM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.lzcntM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.popcntM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.bsrM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_tzcntRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lzcntRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_popcntRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_bsrRM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_tzcntRM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lzcntRM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_popcntRM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_bsrRM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_tzcntRM16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lzcntRM16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_popcntRM16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_bsrRM16Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.jmpMemAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.callMemAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_jmpMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_callMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.dispatch_movsx67
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx8M64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx16M64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx8M32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx16M32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_addrAny
#check_axioms_le KrakenRefinement.Sim.AddrAny.Classify.addrAnyB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.addrAny_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_addrAny
#check_axioms_le KrakenRefinement.Ext.addrAnyProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.addrAnyProg_progIn
#check_axioms_le KrakenRefinement.Ext.addrAnyB_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.aaProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.aaProg_progIn
#check_std_axioms KrakenRefinement.Ext.aa_wf
#check_std_axioms KrakenRefinement.Ext.aaImage_check
#check_std_axioms KrakenRefinement.Ext.msMem_4_4
#check_std_axioms KrakenRefinement.Ext.aa_end
#check_std_axioms KrakenRefinement.Ext.aa_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.aa_encodable
#check_std_axioms KrakenRefinement.Ext.aaHost_progIn
#check_std_axioms KrakenRefinement.Ext.startAA_R
#check_std_axioms KrakenRefinement.Ext.aa_step_0
#check_std_axioms KrakenRefinement.Ext.aa_step_1
#check_std_axioms KrakenRefinement.Ext.aa_step_2
#check_std_axioms KrakenRefinement.Ext.aa_step_3
#check_std_axioms KrakenRefinement.Ext.aa_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_addrAny_witness
section ConcreteAddrAny
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_addrAny_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteAddrAny
/-! Stage S7 pass 2 (`AddrAnyX`): the encoder bridge under `Enc.encX`, the vector, VEX and
`mulx` memory forms with any address-size-64 operand, the batch `S_addrAnyX` in `S_C`, and a
Kraken run through rip-relative, index-only and absolute `mulx` under `headline_extX`. -/
#check_std_axioms KrakenRefinement.Model.Sse.pshufd_mem_run_k
#check_std_axioms KrakenRefinement.Sim.AddrAny.ff_one1
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_sseMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_vexMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_sseLoadMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_sseStoreMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sseLoadRowAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sseStoreRowAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movupsLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movupsStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movapsLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movapsStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movdquLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movdquStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movdqaLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movdqaStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sseMovLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sseMovStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.padddMAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny.pshufdMAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_padddMAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_pshufdMAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_padddMAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_pshufdMAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sseArithMAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_vexLoadMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_vexStoreMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.vexMov_mem_frontAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vexLoadRowXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vexLoadRowYAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vexStoreRowXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovupsLoadXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovdquLoadXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovupsLoadYAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovdquLoadYAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovupsStoreXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vmovdquStoreXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vexMovLoadAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vexMovStoreAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.encX_vpadddMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.vpadddMXAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny.vpadddMYAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny.vpadddMem_frontAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vpadddMXAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_vpadddMYAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.encX_mulxMemAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulxM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulxM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulxMem_frontAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulxM64Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulxM32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_addrAnyX
#check_axioms_le KrakenRefinement.Sim.AddrAny.addrAnyXB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.addrAnyX_le_extX
#check_std_axioms KrakenRefinement.Ext.progIn_extX_of_addrAnyX
#check_axioms_le KrakenRefinement.Ext.addrAnyXProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.addrAnyXProg_progIn
#check_axioms_le KrakenRefinement.Ext.addrAnyXB_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.aaxProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.aaxProg_progIn
#check_std_axioms KrakenRefinement.Ext.aax_wf
#check_std_axioms KrakenRefinement.Ext.aaxImage_checkX
#check_std_axioms KrakenRefinement.Ext.aax_end
#check_std_axioms KrakenRefinement.Ext.aax_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.aax_encodableX
#check_std_axioms KrakenRefinement.Ext.aaxHost_progIn
#check_std_axioms KrakenRefinement.Ext.startAAX_R
#check_std_axioms KrakenRefinement.Ext.aax_step_0
#check_std_axioms KrakenRefinement.Ext.aax_step_1
#check_std_axioms KrakenRefinement.Ext.aax_step_2
#check_std_axioms KrakenRefinement.Ext.aax_run
#check_std_axioms KrakenRefinement.Ext.headline_extX_addrAnyX_witness
section ConcreteAddrAnyX
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_addrAnyX_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteAddrAnyX
-- Stage S7 pass 3: address size 32, MemSrc forms
#check_std_axioms KrakenRefinement.Model.AddrAny.movzx64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.cmov64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.cmov32_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.mul64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.mul32_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.imul1_64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.imul1_32_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.imul64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.imul32_67_exec_run
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmov_modrm_pfA
#check_std_axioms KrakenRefinement.Sim.AddrAny.dispatch_cmovcc67_run
#check_std_axioms KrakenRefinement.Sim.AddrAny.dispatch_imulAF67_run
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzxM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx8M64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx16M64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M32A
-- Stage S7 pass 3: address size 32, adc/sbb
#check_std_axioms KrakenRefinement.Sim.AddrAny.adcRM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.sbbRM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_adcRM64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sbbRM64A
-- Stage S7 pass 3: address size 32, movsxd, jmp, call
#check_std_axioms KrakenRefinement.Model.AddrAny.movsxd67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.jmp_ff67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.call_ff67_exec_run_pf
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsxM64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsxd64MA
#check_std_axioms KrakenRefinement.Sim.AddrAny.jmpMemA_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.callMemA_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_jmpMemA
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_callMemA
-- Stage S7 pass 3: address size 32, imul r, m, imm
#check_std_axioms KrakenRefinement.Model.AddrAny.operand_mem67_run_nib
#check_std_axioms KrakenRefinement.Model.AddrAny.imul_rmi64_67_exec_run
#check_std_axioms KrakenRefinement.Model.AddrAny.imul_rmi32_67_exec_run
#check_std_axioms KrakenRefinement.Sim.AddrAny.ff_ashape32
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_ashape_imm32
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI32A
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI64A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI32A_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI64A
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI32A
-- Stage S7 pass 4: base-less operands at address size 32 (Sim/Lib/AddrAny32.lean, the …AAny forms)
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny32_reg
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny32_setWidth
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny32_none
#check_std_axioms KrakenRefinement.Sim.AddrAny.krAddrAny32_eq
#check_std_axioms KrakenRefinement.Sim.AddrAny.memMod32_nobase
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_one67
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_gshape32
#check_std_axioms KrakenRefinement.Sim.AddrAny.operand_none
#check_std_axioms KrakenRefinement.Sim.AddrAny.operand_any32
#check_std_axioms KrakenRefinement.Sim.AddrAny.movLoad64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.movLoad32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movLoad64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movLoad32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore16AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore16AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movStore8AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movStore8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.lea64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.lea32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lea64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_lea32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.xorRM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.xorMR64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorRM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorMR64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzx8MAAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx8MAAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzx16MAAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx16MAAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx8M64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx16M64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx8M32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx8M32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsx16M32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsx16M32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movzxM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx8M64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movzx16M64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmovM32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmovM32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRM32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRM32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.mulM32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imul1M32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_mulM32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imul1M32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.adcRM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.sbbRM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_adcRM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_sbbRM64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movsxM64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movsxd64MAAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.jmpMemAAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.callMemAAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_jmpMemAAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_callMemAAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI16AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI16AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.movMI8AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_movMI8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_xorMI8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_cmpMI8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.xorMI8AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.cmpMI8AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_xorMI8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_cmpMI8AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_gshape_imm32
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_imulRMI32AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI64AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.imulRMI32AAny_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI64AAny
#check_std_axioms KrakenRefinement.Sim.AddrAny.instrSim_imulRMI32AAny
/-! Stage S7 review round 1: encodability of the classifier test program, the bit counts in
`S_addrAny`, and the longer witness runs. -/
#check_std_axioms KrakenRefinement.Ext.addrAnyProg_encodes
#check_std_axioms KrakenRefinement.Ext.aa_step_4
#check_std_axioms KrakenRefinement.Ext.aa_step_5
#check_std_axioms KrakenRefinement.Ext.msMem_0_16
#check_std_axioms KrakenRefinement.Ext.aax_step_3
#check_std_axioms KrakenRefinement.Ext.aa_step_6
#check_std_axioms KrakenRefinement.Ext.msMem_1_8
#check_std_axioms KrakenRefinement.Ext.aaxXmm2_ofBytes
-- Integration of S7 on top of S4/S4b: the per-batch upstream-operation guards
#check_std_axioms KrakenRefinement.Ext.addrAny_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.addrAnyX_not_upstreamOp
-- Stage T1 (round 3), `xchg`
#check_std_axioms KrakenRefinement.Model.Xchg.dispatch_xchg
#check_std_axioms KrakenRefinement.Model.Xchg.dispatch_xchg_acc
#check_std_axioms KrakenRefinement.Model.Xchg.xchg_rr_run
#check_std_axioms KrakenRefinement.Model.Xchg.xchg_acc_run
#check_std_axioms KrakenRefinement.Model.Xchg.xchg_nop_run
#check_std_axioms KrakenRefinement.Model.Xchg.xchg_mem_run
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_rr_instrEffect
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mr_all
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mr_intro
#check_std_axioms KrakenRefinement.Sim.Xchg.set_low_high_comm
#check_std_axioms KrakenRefinement.Sim.Xchg.xregs_comm
#check_std_axioms KrakenRefinement.Sim.Xchg.xregs_self
#check_std_axioms KrakenRefinement.Sim.Xchg.enc_xchg_rr
#check_std_axioms KrakenRefinement.Sim.Xchg.enc_xchg_mr
#check_std_axioms KrakenRefinement.Sim.Xchg.rr_decode_all
#check_std_axioms KrakenRefinement.Sim.Xchg.acc_decode_x
#check_std_axioms KrakenRefinement.Sim.Xchg.sim_storeN_gpr_rip
#check_std_axioms KrakenRefinement.Sim.Xchg.instrSim_xchgRR
#check_std_axioms KrakenRefinement.Sim.Xchg.instrSim_xchgMR
#check_std_axioms KrakenRefinement.Sim.Xchg.instrSim_xchg
#check_axioms_le KrakenRefinement.Sim.Xchg.Classify.xchgB_sound [propext]
#check_std_axioms KrakenRefinement.Ext.xchg_le_ext
#check_std_axioms KrakenRefinement.Ext.xchgProg_progIn
#check_axioms_le KrakenRefinement.Ext.xchgProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.xchgB_rejects [propext]
#check_std_axioms KrakenRefinement.Ext.xchg_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.xchg_encodable
#check_std_axioms KrakenRefinement.Ext.xchgHigh_first_step
#check_std_axioms KrakenRefinement.Ext.xchgMem_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_xchgHigh_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_xchgMem_witness
section ConcreteXchg
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_xchgHigh_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_xchgMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteXchg
-- Stage T1 pass 2: `xchg [m], r` at every address-size-64 operand and at address size 32
#check_std_axioms KrakenRefinement.Model.Xchg.xchg_mem_run67
#check_std_axioms KrakenRefinement.Sim.Xchg.enc_xchg_mA
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mA_all
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mA_intro
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mA32_all
#check_std_axioms KrakenRefinement.Sim.Xchg.xchg_mA32_intro
#check_std_axioms KrakenRefinement.Sim.Xchg.mem_decode_any
#check_std_axioms KrakenRefinement.Sim.Xchg.mem_decode_any32
#check_std_axioms KrakenRefinement.Sim.Xchg.instrSim_xchgMRAny
#check_std_axioms KrakenRefinement.Sim.Xchg.instrSim_xchgMR32Any
#check_axioms_le KrakenRefinement.Ext.xchgAnyProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.xchgAnyProg_progIn
#check_std_axioms KrakenRefinement.Ext.xchgAnyImage_check
#check_std_axioms KrakenRefinement.Ext.xchgAny_encodable
#check_std_axioms KrakenRefinement.Ext.xchgRip_first_step
#check_std_axioms KrakenRefinement.Ext.xchgA32_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_xchgRip_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_xchgA32_witness
section ConcreteXchgAny
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_xchgRip_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_xchgA32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteXchgAny
-- Stage T1 close-out: the pass-1 image check and the classifier bridge, listed directly
#check_std_axioms KrakenRefinement.Ext.xchgImage_check
#check_std_axioms KrakenRefinement.Ext.xchg_wf
#check_std_axioms KrakenRefinement.Ext.xchgAny_wf
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_xchg

-- Stage T2: vmovaps/vmovdqa, BMI2 with a memory source (batch S_vexA), guards and witness
#check_std_axioms KrakenRefinement.Model.Vex.dispatch_vmova
#check_std_axioms KrakenRefinement.Model.Vex.vmova_a_rr_run
#check_std_axioms KrakenRefinement.Model.Vex.vmova_b_rr_run
#check_std_axioms KrakenRefinement.Model.Vex.operand_zmm_mem_run_ac
#check_std_axioms KrakenRefinement.Model.Vex.vmova_a_mem_run
#check_std_axioms KrakenRefinement.Model.Vex.vmova_b_mem_run
#check_std_axioms KrakenRefinement.Model.Vex.shx64_exec_run
#check_std_axioms KrakenRefinement.Model.Vex.shx32_exec_run
#check_std_axioms KrakenRefinement.Model.Vex.rorx64_exec_run
#check_std_axioms KrakenRefinement.Model.Vex.rorx32_exec_run
#check_std_axioms KrakenRefinement.Model.Vex.vex3_decode_sib_run3
#check_std_axioms KrakenRefinement.Sim.VexA.enc_vexMemAnyT
#check_std_axioms KrakenRefinement.Sim.VexA.loadAvx_all256C
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovaRow
#check_std_axioms KrakenRefinement.Sim.VexA.encX_vmova
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovapsX
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovdqaX
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovapsY
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovdqaY
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexMovARR
#check_std_axioms KrakenRefinement.Sim.VexA.vexMovA_mem_frontAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexALoadRowXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexALoadRowYAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexAStoreRowXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovapsLoadXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovdqaLoadXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovapsLoadYAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovdqaLoadYAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovapsStoreXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vmovdqaStoreXAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexMovALoadAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexMovAStoreAny
#check_std_axioms KrakenRefinement.Sim.VexA.encX_shxMemAny
#check_std_axioms KrakenRefinement.Sim.VexA.encX_rorxMemAny
#check_std_axioms KrakenRefinement.Sim.VexA.shxM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.VexA.shxM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.VexA.rorxM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.VexA.rorxM32Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.VexA.shxMem_frontAny
#check_std_axioms KrakenRefinement.Sim.VexA.rorxMem_frontAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_shxM64Any
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_shxM32Any
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_rorxM64Any
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_rorxM32Any
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_bmi2MAny
#check_std_axioms KrakenRefinement.Sim.VexA.instrSim_vexA
#check_std_axioms KrakenRefinement.Sim.VexA.vexAB_sound
#check_std_axioms KrakenRefinement.Ext.vexA_le_extX
#check_std_axioms KrakenRefinement.Ext.progIn_extX_of_vexA
#check_std_axioms KrakenRefinement.Ext.vexAProg_classified
#check_std_axioms KrakenRefinement.Ext.vexAProg_progIn
#check_std_axioms KrakenRefinement.Ext.vexAB_rejects
#check_std_axioms KrakenRefinement.Ext.tvaProg_classified
#check_std_axioms KrakenRefinement.Ext.tvaProg_progIn
#check_std_axioms KrakenRefinement.Ext.tva_wf
#check_std_axioms KrakenRefinement.Ext.tvaImage_checkX
#check_std_axioms KrakenRefinement.Ext.tva_end
#check_std_axioms KrakenRefinement.Ext.take_zx128
#check_std_axioms KrakenRefinement.Ext.tva_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.tva_encodableX
#check_std_axioms KrakenRefinement.Ext.tvaHost_progIn
#check_std_axioms KrakenRefinement.Ext.startTVA_R
#check_std_axioms KrakenRefinement.Ext.tva_step_0
#check_std_axioms KrakenRefinement.Ext.tva_step_1
#check_std_axioms KrakenRefinement.Ext.tva_step_2
#check_std_axioms KrakenRefinement.Ext.tva_step_3
#check_std_axioms KrakenRefinement.Ext.tva_run
#check_std_axioms KrakenRefinement.Ext.headline_extX_vexA_witness
#check_std_axioms KrakenRefinement.Ext.vexA_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.not_extX_bmi2_mem_aw
#check_std_axioms KrakenRefinement.Ext.not_extX_vmova_out

-- Stage T2 pass 2 (item 3): the vector, VEX and BMI2 memory forms at address size 32
-- (batch S_addrAny32X), guards and witness
#check_std_axioms KrakenRefinement.Ext.addrAny32X_le_extX
#check_std_axioms KrakenRefinement.Ext.progIn_extX_of_addrAny32X
#check_std_axioms KrakenRefinement.Ext.a32xProg_classified
#check_std_axioms KrakenRefinement.Ext.a32xProg_progIn
#check_std_axioms KrakenRefinement.Ext.addrAny32XB_rejects
#check_std_axioms KrakenRefinement.Ext.tvbProg_classified
#check_std_axioms KrakenRefinement.Ext.tvbProg_progIn
#check_std_axioms KrakenRefinement.Ext.tvb_wf
#check_std_axioms KrakenRefinement.Ext.tvbImage_checkX
#check_std_axioms KrakenRefinement.Ext.tvb_end
#check_std_axioms KrakenRefinement.Ext.tvb_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.tvb_encodableX
#check_std_axioms KrakenRefinement.Ext.tvbHost_progIn
#check_std_axioms KrakenRefinement.Ext.startTVB_R
#check_std_axioms KrakenRefinement.Ext.tvb_step_0
#check_std_axioms KrakenRefinement.Ext.tvb_step_1
#check_std_axioms KrakenRefinement.Ext.tvb_step_2
#check_std_axioms KrakenRefinement.Ext.tvb_step_3
#check_std_axioms KrakenRefinement.Ext.tvb_run
#check_std_axioms KrakenRefinement.Ext.headline_extX_a32x_witness
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_lck
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_num
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_nxt
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_adr
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_seg
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_opr
#check_std_axioms KrakenRefinement.Model.Sse67.pfAF3_rep
#check_std_axioms KrakenRefinement.Model.Sse67.pre67_F3_run
#check_std_axioms KrakenRefinement.Model.Sse67.pre67_F3_rex_run
#check_std_axioms KrakenRefinement.Model.Sse67.operand_xmm_mem_run67
#check_std_axioms KrakenRefinement.Model.Sse67.operand_xmm_mem_run_imm67
#check_std_axioms KrakenRefinement.Model.Sse67.sse_load_mem_run67
#check_std_axioms KrakenRefinement.Model.Sse67.sse_store_mem_run67
#check_std_axioms KrakenRefinement.Model.Sse67.paddd_mem_run67
#check_std_axioms KrakenRefinement.Model.Sse67.pshufd_mem_run_k67
#check_std_axioms KrakenRefinement.Model.Vec67.vex2_decode_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vex3_decode_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vex2_decode_sib_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vex3_decode_sib_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vex3_decode_run367
#check_std_axioms KrakenRefinement.Model.Vec67.vex3_decode_sib_run367
#check_std_axioms KrakenRefinement.Model.Vec67.operand_zmm_mem_run67
#check_std_axioms KrakenRefinement.Model.Vec67.operand_zmm_mem_run_ac67
#check_std_axioms KrakenRefinement.Model.Vec67.vmov_a_mem_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vmov_b_mem_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vmova_a_mem_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vmova_b_mem_run67
#check_std_axioms KrakenRefinement.Model.Vec67.vpaddd_rm_run67
#check_std_axioms KrakenRefinement.Model.Vec67.mulx64_exec_run67
#check_std_axioms KrakenRefinement.Model.Vec67.mulx32_exec_run67
#check_std_axioms KrakenRefinement.Model.Vec67.shx64_exec_run67
#check_std_axioms KrakenRefinement.Model.Vec67.shx32_exec_run67
#check_std_axioms KrakenRefinement.Model.Vec67.rorx64_exec_run67
#check_std_axioms KrakenRefinement.Model.Vec67.rorx32_exec_run67
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_addrAny32X
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.sseMovLoadA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.sseMovStoreA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.sseArithMA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMovLoad32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMovStore32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vpadddMXA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vpadddMYA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.mulxM64A32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.mulxM32A32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMovALoad32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMovAStore32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.bmi2MA32B_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.addrAny32XB_sound
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.encX_shxMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.encX_rorxMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.shxM64A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.shxM32A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.rorxM64A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.rorxM32A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.shxMem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.rorxMem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_shxM64A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_shxM32A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_rorxM64A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_rorxM32A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_shxMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_rorxMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_bmi2MA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.encX_mulxMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.mulxM64A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.mulxM32A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.mulxMem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_mulxM64A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_mulxM32A32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_mulxM64A32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_mulxM32A32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.padddMA32_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.pshufdMA32_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_padddMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_pshufdMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_padddMA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_pshufdMA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_padddMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_pshufdMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_sseArithMA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_sseLoadMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_sseStoreMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_sseLoadRow32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_sseStoreRow32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movupsLoadA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movupsStoreA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movapsLoadA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movapsStoreA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movdquLoadA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movdquStoreA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movdqaLoadA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_movdqaStoreA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_sseMovLoadA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_sseMovStoreA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_vexLoadMemAny32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.enc_vexStoreMemAny32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMov_mem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexLoadRowX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexLoadRowY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexStoreRowX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovupsLoadX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdquLoadX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovupsLoadY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdquLoadY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovupsStoreX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdquStoreX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexMovLoad32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexMovStore32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vexMovA_mem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexALoadRowX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexALoadRowY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexAStoreRowX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovapsLoadX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdqaLoadX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovapsLoadY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdqaLoadY32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovapsStoreX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vmovdqaStoreX32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexMovALoad32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vexMovAStore32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.encX_vpadddMem32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vpadddMXAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vpadddMYAny_eff
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.vpadddMem_front32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vpadddMXA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vpadddMYA32Any
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vpadddMXA32
#check_std_axioms KrakenRefinement.Sim.AddrAny32X.instrSim_vpadddMYA32
#check_std_axioms KrakenRefinement.Sim.AddrAny.memMod32_ff
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_sseMemAny32
#check_std_axioms KrakenRefinement.Sim.AddrAny.enc_vexMemAny32
#check_std_axioms KrakenRefinement.Sim.Sse67.sse_pre_scan67
#check_std_axioms KrakenRefinement.Sim.Sse67.decode_sse_m67
#check_std_axioms KrakenRefinement.Sim.Vex.decode_vex_m67
#check_std_axioms KrakenRefinement.Ext.a32_sseMovLoadA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_sseMovStoreA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_sseArithMA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vexMovLoad32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vexMovStore32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vpadddMXA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vpadddMYA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_mulxM64A32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_mulxM32A32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vexMovALoad32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_vexMovAStore32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.a32_bmi2MA32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.addrAny32X_not_upstreamOp

/-! Stage T3 (`S_t3`): narrow and small forms of mov, movzx, movsx, cmovcc, bt, lea, setcc, push
and pop. -/
#check_std_axioms KrakenRefinement.Model.NarrowMovx.movzx16_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMovx.movsx16_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMov.dispatch_8A
#check_std_axioms KrakenRefinement.Model.NarrowMov.nmov_mr_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMov.nmov_rm_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movzx8R64_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movzx16R64_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movzx8R16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movsx8R16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movx16_decode
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movzx8R64
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movzx16R64
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movzx8R16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movsx8R16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.movRR_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.movLoad_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.enc_mov_rr
#check_std_axioms KrakenRefinement.Sim.NarrowMov.movOpc
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_movRR
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_movLoad8
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_movLoad16
#check_std_axioms KrakenRefinement.Model.NarrowMov.ncmov16_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.cmov16RR_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.set_get_self16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.dispatch_cmovcc_run'
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_cmov16RR
#check_std_axioms KrakenRefinement.Sim.T3.instrSim_t3
#check_std_axioms KrakenRefinement.Ext.t3_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_t3
#check_std_axioms KrakenRefinement.Ext.t3Prog_progIn
#check_std_axioms KrakenRefinement.Ext.t3_encodable
#check_std_axioms KrakenRefinement.Ext.movHigh_first_step
#check_std_axioms KrakenRefinement.Ext.movsxHigh_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movHigh_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_movsx_witness
#check_std_axioms KrakenRefinement.Ext.t3_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.A_not_upstreamOp
#check_axioms_le KrakenRefinement.Sim.T3.Classify.t3B_sound [propext]
#check_axioms_le KrakenRefinement.Ext.t3Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.t3B_rejects [propext]
section ConcreteT3
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_movHigh_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movsx_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteT3
-- Stage T3: `mov r, imm` at widths 8 and 16 (`NarrowMovRI`).
#check_std_axioms KrakenRefinement.Model.NarrowMov.dispatch_movoi8
#check_std_axioms KrakenRefinement.Model.NarrowMov.dispatch_movoiN
#check_std_axioms KrakenRefinement.Model.NarrowMov.movoi_facts
#check_std_axioms KrakenRefinement.Model.NarrowMov.nmovoi_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.movRI_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.enc_mov_ri
#check_std_axioms KrakenRefinement.Sim.NarrowMov.riOp_facts
#check_std_axioms KrakenRefinement.Sim.NarrowMov.decode_oi
#check_std_axioms KrakenRefinement.Sim.NarrowMov.imm_read
#check_std_axioms KrakenRefinement.Sim.NarrowMov.imm_val
#check_std_axioms KrakenRefinement.Sim.NarrowMov.ri_size
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_movRI
#check_std_axioms KrakenRefinement.Ext.movImmHigh_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movImm_witness
section ConcreteT3b
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_movImm_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteT3b
-- Stage T3: `movzx`/`movsx r16, byte [m]`, any operand at address size 64.
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movzx8M16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movsx8M16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.zx_mem16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.sx_mem16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.movx66_mp
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movx8M16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movzx8M16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.instrSim_movsx8M16
-- Stage T3: `cmovcc r16, word [m]`, any operand at address size 64.
#check_std_axioms KrakenRefinement.Model.NarrowMov.ncmov16m_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.cmov16M_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.cmov66_mp
#check_std_axioms KrakenRefinement.Sim.NarrowMov.ld_val16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_cmov16M
-- Stage T3: `bt r16, r16` and `bt r16, imm8`.
#check_std_axioms KrakenRefinement.Model.Bt.bt16_a3_exec_run
#check_std_axioms KrakenRefinement.Model.Bt.bt16_ba_exec_run
#check_std_axioms KrakenRefinement.Sim.Bt.btRR16_instrEffect
#check_std_axioms KrakenRefinement.Sim.Bt.btRI16_instrEffect
#check_std_axioms KrakenRefinement.Sim.Bt.dispatch16_bt_a3
#check_std_axioms KrakenRefinement.Sim.Bt.dispatch16_bt_ba
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRR16
#check_std_axioms KrakenRefinement.Sim.Bt.instrSim_btRI16
-- Stage T3: `lea r16, m`.
#check_std_axioms KrakenRefinement.Model.NarrowMov.lea16_mask
#check_std_axioms KrakenRefinement.Model.NarrowMov.lea16_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.lea16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_lea16
-- Stage T3: `setcc byte [m]`.
#check_std_axioms KrakenRefinement.Model.NarrowMov.setcc_mem_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.setccM_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.setcc_mp
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_setccM
-- Stage T3: `push r16` and `pop r16`.
#check_std_axioms KrakenRefinement.Model.NarrowMov.add_ofInt_neg2
#check_std_axioms KrakenRefinement.Model.NarrowMov.select_operand_size_push66
#check_std_axioms KrakenRefinement.Model.NarrowMov.push16_exec_run
#check_std_axioms KrakenRefinement.Model.NarrowMov.pop16_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.push16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.enc_push16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.decode_push
#check_std_axioms KrakenRefinement.Sim.NarrowMov.push16_decode
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_push16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.pop16_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.enc_pop16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.decode_pop
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_pop16
-- Stage T3: `mov byte [m], r8` from any byte register.
#check_std_axioms KrakenRefinement.Model.NarrowMov.mov_store8r_exec_run
#check_std_axioms KrakenRefinement.Sim.NarrowMov.movStore8R_instrEffect
#check_std_axioms KrakenRefinement.Sim.NarrowMov.instrSim_movStore8R
-- Stage T3: helper lemmas used by the checked theorems above, and the `cmovne r10w, dx` run.
#check_std_axioms KrakenRefinement.Ext.t3_wf
#check_std_axioms KrakenRefinement.Ext.t3Image_check
#check_std_axioms KrakenRefinement.Ext.t3Host_progIn
#check_std_axioms KrakenRefinement.Ext.t3_start_R
#check_std_axioms KrakenRefinement.Sim.NarrowMov.cmov_66
#check_std_axioms KrakenRefinement.Sim.NarrowMov.cmov16_op
#check_std_axioms KrakenRefinement.Sim.NarrowMov.sw_sw
#check_std_axioms KrakenRefinement.Sim.NarrowMov.load_val
#check_std_axioms KrakenRefinement.Sim.NarrowMov.bytesv_W16
#check_std_axioms KrakenRefinement.Sim.NarrowMov.setWidth8_64_8
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.zx_reg64
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.zx_reg16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.sx_reg16
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.dispatch_B6_run
#check_std_axioms KrakenRefinement.Sim.NarrowMovx.dispatch_BE_run
#check_std_axioms KrakenRefinement.Ext.cmovNe_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_cmov_witness
section ConcreteT3c
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_cmov_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteT3c
/-! Round 3, stage T4: `S_t4Mul` (mul/imul with a memory operand at widths 8 and 16). -/
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_nmulM8
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_nmulM16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_imulRM16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_imulRMI16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_t4Mul
#check_std_axioms KrakenRefinement.Sim.T4.Classify.t4MulB_sound
#check_std_axioms KrakenRefinement.Model.T4.nmul8m_exec_run
#check_std_axioms KrakenRefinement.Model.T4.nimul8m_exec_run
#check_std_axioms KrakenRefinement.Model.T4.nmul16m_exec_run
#check_std_axioms KrakenRefinement.Model.T4.nimul16m_exec_run
#check_std_axioms KrakenRefinement.Model.T4.nimul_rm16m_exec_run
#check_std_axioms KrakenRefinement.Model.T4.nimul_rmi16m_exec_run
#check_std_axioms KrakenRefinement.Ext.t4Mul_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_t4Mul
#check_std_axioms KrakenRefinement.Ext.t4MulProg_classified
#check_std_axioms KrakenRefinement.Ext.t4MulB_rejects
#check_std_axioms KrakenRefinement.Ext.t4Mul_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.t4MulImage_check
#check_std_axioms KrakenRefinement.Ext.t4Mul_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_t4Mul_witness
/-! Round 3, stage T4 pass 2: `S_t4Shxd16` (shld/shrd r16, r16, imm8/cl, every count). -/
#check_std_axioms KrakenRefinement.Model.T4.shld16_spec_zero
#check_std_axioms KrakenRefinement.Model.T4.shld16_spec_one
#check_std_axioms KrakenRefinement.Model.T4.shld16_spec_mid
#check_std_axioms KrakenRefinement.Model.T4.shld16_spec_big
#check_std_axioms KrakenRefinement.Model.T4.shrd16_spec_zero
#check_std_axioms KrakenRefinement.Model.T4.shrd16_spec_one
#check_std_axioms KrakenRefinement.Model.T4.shrd16_spec_mid
#check_std_axioms KrakenRefinement.Model.T4.shrd16_spec_big
#check_std_axioms KrakenRefinement.Model.T4.shxd16_ib_exec_run
#check_std_axioms KrakenRefinement.Model.T4.shxd16_cl_exec_run
#check_std_axioms KrakenRefinement.Sim.T4.shxd16_sim
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_shxdI16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_shxdCL16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_t4Shxd16
#check_std_axioms KrakenRefinement.Sim.T4.Classify.t4Shxd16B_sound
#check_std_axioms KrakenRefinement.Ext.t4Shxd16_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_t4Shxd16
#check_std_axioms KrakenRefinement.Ext.t4Shxd16Prog_classified
#check_std_axioms KrakenRefinement.Ext.t4Shxd16B_rejects
#check_std_axioms KrakenRefinement.Ext.t4Shxd16_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.t4Shxd16Image_check
#check_std_axioms KrakenRefinement.Ext.t4Shxd16_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_t4Shxd16_witness
/-! Round 3, stage T4 pass 3: `S_t4Shxd16M` (shld/shrd word [m], r16, imm8/cl, every count). -/
#check_std_axioms KrakenRefinement.Model.T4.rmw_shxd16_ib_run
#check_std_axioms KrakenRefinement.Model.T4.rmw_shxd16_cl_run
#check_std_axioms KrakenRefinement.Sim.T4.shxd16_mem_all
#check_std_axioms KrakenRefinement.Sim.T4.xagree16
#check_std_axioms KrakenRefinement.Sim.T4.shxd_66_mem
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_shxdM16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_shxdMI16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_shxdMCL16
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_t4Shxd16M
#check_std_axioms KrakenRefinement.Sim.T4.Classify.t4Shxd16MB_sound
#check_std_axioms KrakenRefinement.Ext.t4Shxd16M_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_t4Shxd16M
#check_std_axioms KrakenRefinement.Ext.t4Shxd16MProg_classified
#check_std_axioms KrakenRefinement.Ext.t4Shxd16MB_rejects
#check_std_axioms KrakenRefinement.Ext.t4Shxd16M_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.t4Shxd16MImage_check
#check_std_axioms KrakenRefinement.Ext.t4Shxd16M_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_t4Shxd16M_witness
/-! Round 3, stage T4 pass 3: `S_t4BtcM` (btc [m], imm8 at 16/32/64 bits), in `S_A`. -/
#check_std_axioms KrakenRefinement.Model.T4.rmw_btc_ba_run
#check_std_axioms KrakenRefinement.Model.T4.btc_val
#check_std_axioms KrakenRefinement.Sim.T4.btcm_all
#check_std_axioms KrakenRefinement.Sim.T4.forms_btcm
#check_std_axioms KrakenRefinement.Sim.T4.btc_ba_dec
#check_std_axioms KrakenRefinement.Sim.T4.rmw_finish_res
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_btcMI
#check_std_axioms KrakenRefinement.Sim.T4.instrSim_t4BtcM
#check_std_axioms KrakenRefinement.Sim.T4.Classify.t4BtcMB_sound
#check_std_axioms KrakenRefinement.Ext.t4BtcM_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_t4BtcM
#check_std_axioms KrakenRefinement.Ext.t4BtcM_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.btc_mem_reg_not_extX
#check_std_axioms KrakenRefinement.Ext.btc_mem_aw_not_extX
#check_std_axioms KrakenRefinement.Ext.btc_mem_nobase_not_extX
#check_std_axioms KrakenRefinement.Ext.t4BtcMProg_classified
#check_std_axioms KrakenRefinement.Ext.t4BtcMB_rejects
#check_std_axioms KrakenRefinement.Ext.t4BtcMImage_check
#check_std_axioms KrakenRefinement.Ext.t4BtcM_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_t4BtcM_witness
-- Stage T5 (round 3): read-modify-write forms at any address-size-64 operand (`S_rmwAny`)
#check_std_axioms KrakenRefinement.Sim.Rmw.kAny_ctx
#check_std_axioms KrakenRefinement.Sim.Rmw.mem_decode_any
#check_std_axioms KrakenRefinement.Sim.Rmw.ff_gshape
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMRAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopRMAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMIAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMRAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copRMAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMIAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_uopMAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMNAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_shxdMAny
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwAny
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwAnyB_sound
#check_std_axioms KrakenRefinement.Ext.rmwAny_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_rmwAny
#check_std_axioms KrakenRefinement.Ext.rmwAnyProg_progIn
#check_std_axioms KrakenRefinement.Ext.rmwAny_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.rmwAnyW_wf
#check_std_axioms KrakenRefinement.Ext.rmwAnyWImage_check
#check_std_axioms KrakenRefinement.Ext.rmwAnyW_encodable
#check_std_axioms KrakenRefinement.Ext.rmwAnyWHost_progIn
#check_std_axioms KrakenRefinement.Ext.rmwAnyW_end
#check_std_axioms KrakenRefinement.Ext.rmwAnyWMem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.rmwAnyW_headline
#check_std_axioms KrakenRefinement.Ext.w_step_0
#check_std_axioms KrakenRefinement.Ext.w_step_1
#check_std_axioms KrakenRefinement.Ext.w_step_2
#check_std_axioms KrakenRefinement.Ext.w_step_3
#check_std_axioms KrakenRefinement.Ext.w_step_4
#check_std_axioms KrakenRefinement.Ext.w_step_5
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_0
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_1
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_2
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_3
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_4
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny_witness_5
#check_axioms_le KrakenRefinement.Ext.rmwAnyProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.rmwAnyProg_encodes
#check_axioms_le KrakenRefinement.Ext.rmwAnyB_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.rmwAnyWProg_classified [propext]
section ConcreteRmwAny
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rmwAny_witness_5 (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwAny
-- Stage T5 pass 2 (round 3): read-modify-write forms at address size 32 (`S_rmwAny32`)
#check_std_axioms KrakenRefinement.Sim.Rmw.kAny32_ctx
#check_std_axioms KrakenRefinement.Sim.Rmw.mem_decode_any32
#check_std_axioms KrakenRefinement.Sim.Rmw.ff_gshape32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMRAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopRMAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_bopMIAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMRAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copRMAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_copMIAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_uopMAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMNAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_shxdMAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwAny32
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwAny32B_sound
#check_std_axioms KrakenRefinement.Ext.rmwAny32_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_rmwAny32
#check_std_axioms KrakenRefinement.Ext.rmwAny32Prog_progIn
#check_std_axioms KrakenRefinement.Ext.rmwAny32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.rmwAny32W_wf
#check_std_axioms KrakenRefinement.Ext.rmwAny32WImage_check
#check_std_axioms KrakenRefinement.Ext.rmwAny32W_encodable
#check_std_axioms KrakenRefinement.Ext.rmwAny32WHost_progIn
#check_std_axioms KrakenRefinement.Ext.rmwAny32W_end
#check_std_axioms KrakenRefinement.Ext.rmwAny32WMem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.rmwAny32W_headline
#check_std_axioms KrakenRefinement.Ext.w32_step_0
#check_std_axioms KrakenRefinement.Ext.w32_step_1
#check_std_axioms KrakenRefinement.Ext.w32_step_2
#check_std_axioms KrakenRefinement.Ext.w32_step_3
#check_std_axioms KrakenRefinement.Ext.w32_step_4
#check_std_axioms KrakenRefinement.Ext.w32_step_5
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_0
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_1
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_2
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_3
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_4
#check_std_axioms KrakenRefinement.Ext.headline_ext_rmwAny32_witness_5
#check_std_axioms KrakenRefinement.Ext.rmwAny32Prog_encodes
#check_axioms_le KrakenRefinement.Ext.rmwAny32Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.rmwAny32B_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.rmwAny32WProg_classified [propext]
#check_std_axioms KrakenRefinement.Ext.rmwAny32_rip_unencodable
section ConcreteRmwAny32
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rmwAny32_witness_0 (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwAny32
-- Stage T5 pass 3 (round 3): bit counts with a memory source at address size 32 (`S_bitCountAny32`)
#check_std_axioms KrakenRefinement.Model.BitCount.pre67_F3_run
#check_std_axioms KrakenRefinement.Model.BitCount.pre67_F3_rex_run
#check_std_axioms KrakenRefinement.Model.BitCount.pre67_66_F3_run
#check_std_axioms KrakenRefinement.Model.BitCount.pre67_66_F3_rex_run
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m64_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m64_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m64_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m64_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m64_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m32_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m32_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m32_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m32_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m32_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.tzcnt_m16_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.lzcnt_m16_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.popcnt_m16_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr_m16_exec_run_67
#check_std_axioms KrakenRefinement.Model.BitCount.bsr0_m16_exec_run_67
#check_std_axioms KrakenRefinement.Sim.BitCount.scan_pre67
#check_std_axioms KrakenRefinement.Sim.BitCount.decode_mem67
#check_std_axioms KrakenRefinement.Sim.BitCount.operand_mem_bytes67
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_tzcntRM64Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_lzcntRM64Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_popcntRM64Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_bsrRM64Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_tzcntRM32Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_lzcntRM32Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_popcntRM32Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_bsrRM32Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_tzcntRM16Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_lzcntRM16Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_popcntRM16Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_bsrRM16Any32
#check_std_axioms KrakenRefinement.Sim.BitCount32.instrSim_bitCountAny32
#check_std_axioms KrakenRefinement.Sim.BitCount32.Classify.bitCountAny32B_sound
#check_std_axioms KrakenRefinement.Ext.bitCountAny32_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_bitCountAny32
#check_std_axioms KrakenRefinement.Ext.bitCountAny32Prog_progIn
#check_std_axioms KrakenRefinement.Ext.bitCountAny32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.bc32_wf
#check_std_axioms KrakenRefinement.Ext.bc32Image_check
#check_std_axioms KrakenRefinement.Ext.bc32_encodable
#check_std_axioms KrakenRefinement.Ext.bc32Host_progIn
#check_std_axioms KrakenRefinement.Ext.bc32_end
#check_std_axioms KrakenRefinement.Ext.bc32_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.startBC32_R
#check_std_axioms KrakenRefinement.Ext.bc32_step_0
#check_std_axioms KrakenRefinement.Ext.bc32_step_1
#check_std_axioms KrakenRefinement.Ext.bc32_step_2
#check_std_axioms KrakenRefinement.Ext.bc32_step_3
#check_std_axioms KrakenRefinement.Ext.bc32_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_bitCountAny32_witness
#check_std_axioms KrakenRefinement.Ext.bitCountAny32Prog_encodes
#check_axioms_le KrakenRefinement.Ext.bitCountAny32Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.bitCountAny32B_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.bc32Prog_classified [propext]
#check_std_axioms KrakenRefinement.Ext.bitCountAny32_rip_unencodable
section ConcreteBitCountAny32
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_bitCountAny32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteBitCountAny32

-- Round 3 integration: helper lemmas split out for the heartbeat limit
#check_std_axioms KrakenRefinement.Ext.not_extX_bitcount_out
#check_std_axioms KrakenRefinement.Ext.not_extX_xchg_out
#check_std_axioms KrakenRefinement.Ext.notVex_xmss3a20
-- Stage U2 (hand-written SDM semantics): the statements over `xstepM` and their relation to
-- the existing ones
#check_std_axioms KrakenRefinement.Manual.xstepM_of_not_intercepted
#check_std_axioms KrakenRefinement.Manual.runNM_of_runN
#check_std_axioms KrakenRefinement.refinementForM_of_refinementFor
#check_std_axioms KrakenRefinement.instrSimM_of_instrSim
#check_std_axioms KrakenRefinement.refinementM_of_stepSimM
#check_std_axioms KrakenRefinement.stepSimM_of_instrSimM
#check_std_axioms KrakenRefinement.instrSimM_or
#check_std_axioms KrakenRefinement.headline_extX_M
#check_std_axioms KrakenRefinement.Ext.extX_not_u2Op
#check_std_axioms KrakenRefinement.Ext.not_extX_u2_ops
-- Stage U2: Kraken's data operations equal the SDM transcription, for every input
#check_std_axioms KrakenRefinement.Manual.shuffleBytes_eq_pshufb128
#check_std_axioms KrakenRefinement.Manual.alignBytes_eq_palignr128
#check_std_axioms KrakenRefinement.Manual.blendWords_eq_pblendw128
#check_std_axioms KrakenRefinement.Manual.rounds2_eq
#check_std_axioms KrakenRefinement.Manual.msg1_eq
#check_std_axioms KrakenRefinement.Manual.msg2_eq
#check_std_axioms KrakenRefinement.Manual.prord_eq
#check_std_axioms KrakenRefinement.Manual.psrld_eq
#check_std_axioms KrakenRefinement.Manual.ternaryLogic_eq_pternlogd
-- Stage U2 pass 2: the first `S_D` batch over `xstepM`, `headline_extM`, its witness
#check_std_axioms KrakenRefinement.Manual.instrSimM_vexPsrldRI
#check_std_axioms KrakenRefinement.Manual.instrSimM_D
#check_std_axioms KrakenRefinement.Manual.dB_sound
#check_std_axioms KrakenRefinement.Manual.D_not_extX
#check_std_axioms KrakenRefinement.instrSimM_extM
#check_std_axioms KrakenRefinement.headline_extM
#check_std_axioms KrakenRefinement.headline_extX_M_of_extM
#check_std_axioms KrakenRefinement.Manual.extMB_cases
#check_std_axioms KrakenRefinement.Manual.d_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_d_witness
#check_std_axioms KrakenRefinement.Manual.instrSimM_vexMovqRR
#check_std_axioms KrakenRefinement.Manual.instrSimM_vexMovGpr
#check_std_axioms KrakenRefinement.Manual.three_byte_no_modrm
-- Stage U2 pass 3: the legacy SSE batches over `xstepM`, their witness
#check_std_axioms KrakenRefinement.Manual.decodeM_legacy
#check_std_axioms KrakenRefinement.Manual.instrSimM_legacyRow
#check_std_axioms KrakenRefinement.Manual.instrSimM_sseShufRR
#check_std_axioms KrakenRefinement.Manual.instrSimM_shaRR
#check_std_axioms KrakenRefinement.Manual.sseShufRRB_sound
#check_std_axioms KrakenRefinement.Manual.shaRRB_sound
#check_std_axioms KrakenRefinement.Manual.extMB_cases_legacy
#check_std_axioms KrakenRefinement.Manual.l_post
#check_std_axioms KrakenRefinement.Manual.l_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_l_witness
-- Stage U2 pass 3: the model fails on every EVEX instruction
#check_std_axioms KrakenRefinement.Manual.evex_0f_err
#check_std_axioms KrakenRefinement.Manual.evex_0f38_err
#check_std_axioms KrakenRefinement.Manual.evex_0f3a_err
#check_std_axioms KrakenRefinement.Manual.evex_decode_err
#check_std_axioms KrakenRefinement.Manual.xstep_none_evex
-- Stage U2 pass 3: the EVEX batches over `xstepM`, their witness
#check_std_axioms KrakenRefinement.Manual.decodeM_evexRR
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexRow
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexMovRR
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexProrRI
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexPsrldZ
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexTernRRI
#check_std_axioms KrakenRefinement.Manual.evexMovRRB_sound
#check_std_axioms KrakenRefinement.Manual.evexProrRIB_sound
#check_std_axioms KrakenRefinement.Manual.evexPsrldZB_sound
#check_std_axioms KrakenRefinement.Manual.evexTernRRIB_sound
#check_std_axioms KrakenRefinement.Manual.e_post
#check_std_axioms KrakenRefinement.Manual.e_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_e_witness
-- Round 4 stage S: `osxsave_gap` became false (CR4.OSXSAVE = 1, XCR0 = 0x2E7; I-131 closed)
-- Round 4 stage U1: the model translates the three-byte maps; `dispatch_three_byte_error` and
-- `xstep_none_legacy` became false (issue I-140) and are replaced by these
#check_std_axioms KrakenRefinement.Manual.first_three_byte_error
#check_std_axioms KrakenRefinement.Manual.second_three_byte_error
#check_std_axioms KrakenRefinement.Manual.two_byte_three_byte
#check_std_axioms KrakenRefinement.Manual.three_byte_error
#check_std_axioms KrakenRefinement.Manual.xstep_none_legacy3
/-! Round 4, stage F: a Kraken step through `headline_ext` for the 17 `S_t3` disjuncts
`T3Witness` does not step (`Ext/T3StepWitness.lean`). -/
#check_std_axioms KrakenRefinement.Ext.t3_end
#check_std_axioms KrakenRefinement.Ext.t3Mem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.t3m_start_R
#check_std_axioms KrakenRefinement.Ext.t3RipProg_progIn
#check_std_axioms KrakenRefinement.Ext.t3Rip_wf
#check_std_axioms KrakenRefinement.Ext.t3RipImage_check
#check_std_axioms KrakenRefinement.Ext.t3Rip_end
#check_std_axioms KrakenRefinement.Ext.t3Rip_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.t3Rip_encodable
#check_std_axioms KrakenRefinement.Ext.t3RipHost_progIn
#check_std_axioms KrakenRefinement.Ext.t3Rip_start_R
#check_std_axioms KrakenRefinement.Ext.movzx8R64_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movzx8R64_witness
#check_std_axioms KrakenRefinement.Ext.movzx16R64_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movzx16R64_witness
#check_std_axioms KrakenRefinement.Ext.movzx8R16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movzx8R16_witness
#check_std_axioms KrakenRefinement.Ext.movRR16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movRR16_witness
#check_std_axioms KrakenRefinement.Ext.movLoad16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movLoad16_witness
#check_std_axioms KrakenRefinement.Ext.movLoad8_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movLoad8_witness
#check_std_axioms KrakenRefinement.Ext.movRI16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movRI16_witness
#check_std_axioms KrakenRefinement.Ext.movsx8M16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movsx8M16_witness
#check_std_axioms KrakenRefinement.Ext.cmov16M_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_cmov16M_witness
#check_std_axioms KrakenRefinement.Ext.btRR16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_btRR16_witness
#check_std_axioms KrakenRefinement.Ext.btRI16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_btRI16_witness
#check_std_axioms KrakenRefinement.Ext.lea16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_lea16_witness
#check_std_axioms KrakenRefinement.Ext.setccM_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_setccM_witness
#check_std_axioms KrakenRefinement.Ext.push16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_push16_witness
#check_std_axioms KrakenRefinement.Ext.pop16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_pop16_witness
#check_std_axioms KrakenRefinement.Ext.movStore8_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movStore8_witness
#check_std_axioms KrakenRefinement.Ext.movzxRip_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_movzxRip_witness
section ConcreteF
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_movzx8R64_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movzx16R64_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movzx8R16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movRR16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movLoad16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movLoad8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movRI16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movsx8M16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_cmov16M_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_btRR16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_btRI16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_lea16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_setccM_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_push16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_pop16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movStore8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_movzxRip_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteF
/-! Round 4, stage F: the CPU features each proved set needs (`Features/`). -/
#check_std_axioms KrakenRefinement.Features.subset_of_all
#check_std_axioms KrakenRefinement.Features.feat_unary2
#check_std_axioms KrakenRefinement.Features.feat_shift2
#check_std_axioms KrakenRefinement.Features.feat_extMisc
#check_std_axioms KrakenRefinement.Features.feat_aluCarry
#check_std_axioms KrakenRefinement.Features.feat_reg32
#check_std_axioms KrakenRefinement.Features.feat_narrow
#check_std_axioms KrakenRefinement.Features.feat_narrowRI
#check_std_axioms KrakenRefinement.Features.feat_bt
#check_std_axioms KrakenRefinement.Features.feat_memSrc
#check_std_axioms KrakenRefinement.Features.feat_memIx
#check_std_axioms KrakenRefinement.Features.feat_bts
#check_std_axioms KrakenRefinement.Features.feat_bts16
#check_std_axioms KrakenRefinement.Features.feat_narrowShift
#check_std_axioms KrakenRefinement.Features.feat_narrowCarry
#check_std_axioms KrakenRefinement.Features.feat_narrowMul
#check_std_axioms KrakenRefinement.Features.feat_narrowImul
#check_std_axioms KrakenRefinement.Features.feat_bitCount
#check_std_axioms KrakenRefinement.Features.feat_rmwAlu
#check_std_axioms KrakenRefinement.Features.feat_rmwCarry
#check_std_axioms KrakenRefinement.Features.feat_rmwUnary
#check_std_axioms KrakenRefinement.Features.feat_rmwShift
#check_std_axioms KrakenRefinement.Features.feat_rmwShiftN
#check_std_axioms KrakenRefinement.Features.feat_rmwShxd
#check_std_axioms KrakenRefinement.Features.feat_addrAny
#check_std_axioms KrakenRefinement.Features.feat_xchg
#check_std_axioms KrakenRefinement.Features.feat_t3
#check_std_axioms KrakenRefinement.Features.feat_t4Mul
#check_std_axioms KrakenRefinement.Features.feat_t4Shxd16
#check_std_axioms KrakenRefinement.Features.feat_t4Shxd16M
#check_std_axioms KrakenRefinement.Features.feat_t4BtcM
#check_std_axioms KrakenRefinement.Features.feat_rmwAny
#check_std_axioms KrakenRefinement.Features.feat_rmwAny32
#check_std_axioms KrakenRefinement.Features.feat_bitCountAny32
#check_std_axioms KrakenRefinement.Features.feat_rot816
#check_std_axioms KrakenRefinement.Features.feat_addr32
#check_std_axioms KrakenRefinement.Features.feat_string
#check_std_axioms KrakenRefinement.Features.feat_sse
#check_std_axioms KrakenRefinement.Features.feat_vex
#check_std_axioms KrakenRefinement.Features.feat_vexPadd
#check_std_axioms KrakenRefinement.Features.feat_mulx
#check_std_axioms KrakenRefinement.Features.feat_vexMem
#check_std_axioms KrakenRefinement.Features.feat_mulxMem
#check_std_axioms KrakenRefinement.Features.feat_vpadddMem
#check_std_axioms KrakenRefinement.Features.feat_bmi2
#check_std_axioms KrakenRefinement.Features.feat_addrAnyX
#check_std_axioms KrakenRefinement.Features.feat_vexA
#check_std_axioms KrakenRefinement.Features.feat_addrAny32X
#check_std_axioms KrakenRefinement.Features.feat_vexPsrldRI
#check_std_axioms KrakenRefinement.Features.feat_vexMovqRR
#check_std_axioms KrakenRefinement.Features.feat_vexMovGpr
#check_std_axioms KrakenRefinement.Features.feat_sseShufRR
#check_std_axioms KrakenRefinement.Features.feat_shaRR
#check_std_axioms KrakenRefinement.Features.feat_evexMovRR
#check_std_axioms KrakenRefinement.Features.feat_evexProrRI
#check_std_axioms KrakenRefinement.Features.feat_evexPsrldZ
#check_std_axioms KrakenRefinement.Features.feat_evexTernRRI
#check_std_axioms KrakenRefinement.Features.feat_xmss3a20
#check_std_axioms KrakenRefinement.Features.features_xmss
#check_std_axioms KrakenRefinement.Features.features_xmss3a20
#check_std_axioms KrakenRefinement.Features.features_A
#check_std_axioms KrakenRefinement.Features.features_B
#check_std_axioms KrakenRefinement.Features.features_sse
#check_std_axioms KrakenRefinement.Features.features_C
#check_std_axioms KrakenRefinement.Features.features_D
#check_std_axioms KrakenRefinement.Features.features_ext
#check_std_axioms KrakenRefinement.Features.features_extX
#check_std_axioms KrakenRefinement.Features.features_extM
#check_std_axioms KrakenRefinement.Features.features_ext_attained
#check_std_axioms KrakenRefinement.Features.features_extX_attained
#check_std_axioms KrakenRefinement.Features.features_extM_attained

/-! Round 4, stage F: bounds under `usesHighVex i = false` (registers 16-31). -/
#check_std_axioms KrakenRefinement.Features.features_of_at
#check_std_axioms KrakenRefinement.Features.features_low_of_at
#check_std_axioms KrakenRefinement.Features.feat_vex_low
#check_std_axioms KrakenRefinement.Features.feat_vexPadd_low
#check_std_axioms KrakenRefinement.Features.feat_vexMem_low
#check_std_axioms KrakenRefinement.Features.feat_vpadddMem_low
#check_std_axioms KrakenRefinement.Features.feat_addrAnyX_low
#check_std_axioms KrakenRefinement.Features.feat_vexA_low
#check_std_axioms KrakenRefinement.Features.feat_addrAny32X_low
#check_std_axioms KrakenRefinement.Features.feat_vexPsrldRI_low
#check_std_axioms KrakenRefinement.Features.feat_vexMovqRR_low
#check_std_axioms KrakenRefinement.Features.feat_vexMovGpr_low
#check_std_axioms KrakenRefinement.Features.features_C_low
#check_std_axioms KrakenRefinement.Features.features_extX_low
#check_std_axioms KrakenRefinement.Features.features_extX_low_attained
#check_std_axioms KrakenRefinement.Features.vpaddd_xmm16_extX
#check_std_axioms KrakenRefinement.Features.features_extM_low_attained

/-! Round 4, stage F: `Enc.encX` encodes no instruction with `usesHighVex`. -/
#check_std_axioms KrakenRefinement.Features.avxOpHighVex_of_avxForms
#check_std_axioms KrakenRefinement.Features.usesHighVex_of_encodeX
#check_std_axioms KrakenRefinement.Features.usesHighVex_of_encodable
#check_std_axioms KrakenRefinement.Features.vmovdqa32_zmm31_extM_low

/-! Round 4, stage S: the pinned state has CR4.OSXSAVE = 1 and XCR0 = 0x2E7; the manual
semantics checks both (issue I-131 closed); the old and new pin agree on the model's checks. -/
#check_std_axioms KrakenRefinement.Manual.faultM_user
#check_std_axioms KrakenRefinement.Manual.faultM_user_ctrs
#check_std_axioms KrakenRefinement.Manual.pinned_xsave_enabled
#check_std_axioms KrakenRefinement.Manual.faultM_osxsave0
#check_std_axioms KrakenRefinement.Manual.faultM_xcr0
#check_std_axioms KrakenRefinement.Manual.faultM_old_pin
#check_std_axioms KrakenRefinement.Manual.vmovdqu32_xsave_faults
#check_std_axioms KrakenRefinement.Manual.execM_osxsave0
#check_std_axioms KrakenRefinement.Manual.xstepM_osxsave0
#check_std_axioms KrakenRefinement.Model.Sse.chk_exc_legacy_run_of_ctrs
#check_std_axioms KrakenRefinement.Model.XsavePin.ctrs_pin_diff
#check_std_axioms KrakenRefinement.Model.XsavePin.chk_exc_fn_pin_agree
#check_std_axioms KrakenRefinement.Model.XsavePin.alignment_checking_enabled_p_pin_agree
#check_std_axioms KrakenRefinement.Model.XsavePin.chk_exc_legacy_run_r3
#check_std_axioms KrakenRefinement.Manual.OldPin.FetchPins.of_userMode
#check_std_axioms KrakenRefinement.Manual.OldPin.FetchPins.withCtrs
#check_std_axioms KrakenRefinement.Manual.OldPin.xstepM_evex_pin
#check_std_axioms KrakenRefinement.Manual.OldPin.headline_extM_e_old_pin
-- Round 4, stage P1: `push imm`, `push [m]`, `pop [m]` at widths 64 and 16 (`S_p1`)
#check_std_axioms KrakenRefinement.Model.PushPop.insert_rip_self
#check_std_axioms KrakenRefinement.Model.PushPop.userMode64_gprSet
#check_std_axioms KrakenRefinement.Model.PushPop.dispatch_8F_0
#check_std_axioms KrakenRefinement.Model.PushPop.popm64_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.popm16_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.dispatch_push_i
#check_std_axioms KrakenRefinement.Model.PushPop.pushi_op_facts
#check_std_axioms KrakenRefinement.Model.PushPop.rime_size2_run
#check_std_axioms KrakenRefinement.Model.PushPop.pushi64_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.pushi16_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.dispatch_FF_6
#check_std_axioms KrakenRefinement.Model.PushPop.pushm64_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.pushm16_exec_run
#check_std_axioms KrakenRefinement.Sim.PushPop.sim_rsp_storeN_rip
#check_std_axioms KrakenRefinement.Sim.PushPop.loghead_bits128_64
#check_std_axioms KrakenRefinement.Sim.PushPop.loghead_bits128_16
#check_std_axioms KrakenRefinement.Sim.PushPop.pushi64_val
#check_std_axioms KrakenRefinement.Sim.PushPop.pushi16_val
#check_std_axioms KrakenRefinement.Sim.PushPop.setWidth16_ofInt64
#check_std_axioms KrakenRefinement.Sim.PushPop.signExtend_setWidth16
#check_std_axioms KrakenRefinement.Sim.PushPop.signExtend_byte16
#check_std_axioms KrakenRefinement.Sim.PushPop.forms_pushi64
#check_std_axioms KrakenRefinement.Sim.PushPop.forms_pushi16
#check_std_axioms KrakenRefinement.Sim.PushPop.enc_pushi64
#check_std_axioms KrakenRefinement.Sim.PushPop.enc_pushi16
#check_std_axioms KrakenRefinement.Sim.PushPop.pushI64_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.pushI16_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.decode_pushi
#check_std_axioms KrakenRefinement.Sim.PushPop.inS_8_32
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushI64
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushI16
#check_std_axioms KrakenRefinement.Sim.PushPop.pushM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.pushM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushM64Any
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushM16Any
#check_std_axioms KrakenRefinement.Sim.PushPop.popM64Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.popM16Any_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.gprGet?_gprSet_agree
#check_std_axioms KrakenRefinement.Sim.PushPop.opAtG_same
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_popM64Any
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_popM16Any
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_p1
#check_std_axioms KrakenRefinement.Sim.PushPop.Classify.p1B_sound
#check_std_axioms KrakenRefinement.Ext.p1_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_p1
#check_std_axioms KrakenRefinement.Ext.p1Prog_progIn
#check_std_axioms KrakenRefinement.Ext.notVex_p1
#check_std_axioms KrakenRefinement.Ext.p1_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.p1WProg_progIn
#check_std_axioms KrakenRefinement.Ext.p1_wf
#check_std_axioms KrakenRefinement.Ext.p1Image_check
#check_std_axioms KrakenRefinement.Ext.p1_end
#check_std_axioms KrakenRefinement.Ext.p1Mem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.p1_encodable
#check_std_axioms KrakenRefinement.Ext.p1Host_progIn
#check_std_axioms KrakenRefinement.Ext.p1_start_R
#check_std_axioms KrakenRefinement.Ext.pushI64_first_step
#check_std_axioms KrakenRefinement.Ext.pushI16_first_step
#check_std_axioms KrakenRefinement.Ext.pushM64_first_step
#check_std_axioms KrakenRefinement.Ext.pushM16_first_step
#check_std_axioms KrakenRefinement.Ext.popM64_first_step
#check_std_axioms KrakenRefinement.Ext.popM16_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushI64_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushI16_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushM64_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushM16_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_popM64_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_popM16_witness
#check_std_axioms KrakenRefinement.Features.feat_p1
#check_axioms_le KrakenRefinement.Ext.p1Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.p1B_rejects [propext]
section ConcreteP1
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_pushI64_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_pushI16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_pushM64_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_pushM16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_popM64_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_popM16_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteP1

-- Round 4, stage P1 (pass 2): `push [m]`, `pop [m]` at widths 64 and 16, address size 32
-- (`S_p1a32`)
#check_std_axioms KrakenRefinement.Model.PushPop.pushm64_67_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.pushm16_67_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.popm64_67_exec_run
#check_std_axioms KrakenRefinement.Model.PushPop.popm16_67_exec_run
#check_std_axioms KrakenRefinement.Sim.PushPop.pushM64A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.pushM16A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.popM64A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.popM16A32_instrEffect
#check_std_axioms KrakenRefinement.Sim.PushPop.ea32_same
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushM64A32
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_pushM16A32
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_popM64A32
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_popM16A32
#check_std_axioms KrakenRefinement.Sim.PushPop.instrSim_p1a32
#check_std_axioms KrakenRefinement.Sim.PushPop.Classify.p1a32B_sound
#check_std_axioms KrakenRefinement.Ext.p1a32_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_p1a32
#check_std_axioms KrakenRefinement.Ext.p1a32Prog_progIn
#check_std_axioms KrakenRefinement.Ext.notVex_p1a32
#check_std_axioms KrakenRefinement.Ext.p1a32_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.p1a32WProg_progIn
#check_std_axioms KrakenRefinement.Ext.p1a32_wf
#check_std_axioms KrakenRefinement.Ext.p1a32Image_check
#check_std_axioms KrakenRefinement.Ext.p1a32_end
#check_std_axioms KrakenRefinement.Ext.p1a32Mem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.p1a32_encodable
#check_std_axioms KrakenRefinement.Ext.p1a32Host_progIn
#check_std_axioms KrakenRefinement.Ext.p1a32_start_R
#check_std_axioms KrakenRefinement.Ext.pushM64A32_first_step
#check_std_axioms KrakenRefinement.Ext.pushM16A32_first_step
#check_std_axioms KrakenRefinement.Ext.popM64A32_first_step
#check_std_axioms KrakenRefinement.Ext.popM16A32_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushM64A32_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_pushM16A32_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_popM64A32_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_popM16A32_witness
#check_std_axioms KrakenRefinement.Features.feat_p1a32
#check_axioms_le KrakenRefinement.Ext.p1a32Prog_classified [propext]
#check_axioms_le KrakenRefinement.Ext.p1a32B_rejects [propext]
section ConcreteP1A32
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_pushM64A32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_pushM16A32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_popM64A32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_popM16A32_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteP1A32
/-! Round 4, stage P2: `S_p2BtcMR` (btc [m], r at 16/32/64 bits, address size 64), in `S_A`. -/
#check_std_axioms KrakenRefinement.Model.P2.floor2_eight
#check_std_axioms KrakenRefinement.Model.P2.btc_byte_val
#check_std_axioms KrakenRefinement.Model.P2.rmw_btc_bb_run
#check_std_axioms KrakenRefinement.Model.P2.wbByte_flip
#check_std_axioms KrakenRefinement.Model.P2.wrN_one_btc
#check_std_axioms KrakenRefinement.Sim.P2.btcmr_all
#check_std_axioms KrakenRefinement.Sim.P2.btcBit_lt
#check_std_axioms KrakenRefinement.Sim.P2.btc_byte_addr
#check_std_axioms KrakenRefinement.Sim.P2.btc_byte_bit
#check_std_axioms KrakenRefinement.Sim.P2.btc_byte_range
#check_std_axioms KrakenRefinement.Sim.P2.forms_btcmr
#check_std_axioms KrakenRefinement.Sim.P2.btc_bb_dec
#check_std_axioms KrakenRefinement.Sim.P2.instrSim_btcMR
#check_std_axioms KrakenRefinement.Sim.P2.instrSim_p2BtcMR
#check_std_axioms KrakenRefinement.Sim.P2.Classify.p2BtcMRB_sound
#check_std_axioms KrakenRefinement.Ext.p2BtcMR_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_p2BtcMR
#check_std_axioms KrakenRefinement.Ext.p2BtcMR_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.notVex_p2BtcMR
#check_std_axioms KrakenRefinement.Features.feat_p2BtcMR
#check_std_axioms KrakenRefinement.Ext.p2BtcMRProg_classified
#check_std_axioms KrakenRefinement.Ext.p2BtcMRB_rejects
#check_std_axioms KrakenRefinement.Ext.p2BtcMRImage_check
#check_std_axioms KrakenRefinement.Ext.p2BtcMR_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_p2BtcMR_witness
-- Round 4 stage P5: `adcx`/`adox` (`S_adx`, ADX feature)
#check_std_axioms KrakenRefinement.Model.Adx.dispatch_adcx
#check_std_axioms KrakenRefinement.Model.Adx.dispatch_adox
#check_std_axioms KrakenRefinement.Model.Adx.dispatch_adcx_run
#check_std_axioms KrakenRefinement.Model.Adx.dispatch_adox_run
#check_std_axioms KrakenRefinement.Model.Adx.adx_decode_facts
#check_std_axioms KrakenRefinement.Model.Adx.threebyte_F6_run
#check_std_axioms KrakenRefinement.Model.Adx.decode_adx
#check_std_axioms KrakenRefinement.Model.Adx.gpr_adcx_adox_spec_8_run
#check_std_axioms KrakenRefinement.Model.Adx.gpr_adcx_adox_spec_4_run
#check_std_axioms KrakenRefinement.Model.Adx.adx64_exec_run
#check_std_axioms KrakenRefinement.Model.Adx.adx32_exec_run
#check_std_axioms KrakenRefinement.Sim.Adx.adcx64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adcx32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adcxM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adcxM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adox64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adox32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adoxM64_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.adoxM32_instrEffect
#check_std_axioms KrakenRefinement.Sim.Adx.rflagsMerge_cf
#check_std_axioms KrakenRefinement.Sim.Adx.rflagsMerge_of
#check_std_axioms KrakenRefinement.Sim.Adx.adx_carry
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adcxRR64
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adcxRR32
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adoxRR64
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adoxRR32
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adcxRM64Any
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adcxRM32Any
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adoxRM64Any
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adoxRM32Any
#check_std_axioms KrakenRefinement.Sim.Adx.instrSim_adx
#check_std_axioms KrakenRefinement.Sim.Adx.Classify.adxB_sound
#check_std_axioms KrakenRefinement.Ext.adx_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_adx
#check_std_axioms KrakenRefinement.Ext.adxProg_progIn
#check_std_axioms KrakenRefinement.Ext.adxProg_encodes
#check_std_axioms KrakenRefinement.Ext.adx_narrow_unencodable
#check_std_axioms KrakenRefinement.Ext.adx_aw32_encodable
#check_std_axioms KrakenRefinement.Ext.adx_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.A_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.extX_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.not_extX_upstream_ops
#check_std_axioms KrakenRefinement.Ext.notVex_adx
#check_std_axioms KrakenRefinement.Ext.ext_not_vex
#check_std_axioms KrakenRefinement.Features.feat_adx
#check_std_axioms KrakenRefinement.Features.features_A
#check_std_axioms KrakenRefinement.Features.features_ext
#check_std_axioms KrakenRefinement.Features.features_extX
#check_std_axioms KrakenRefinement.Features.features_extX_low
#check_std_axioms KrakenRefinement.Features.features_extM
#check_std_axioms KrakenRefinement.Features.adcx_ext_adx
#check_std_axioms KrakenRefinement.Features.features_ext_adx_attained
#check_std_axioms KrakenRefinement.Features.features_extX_low_adx_attained
#check_std_axioms KrakenRefinement.Features.features_extX_adx_attained
#check_std_axioms KrakenRefinement.Features.features_extM_adx_attained
#check_std_axioms KrakenRefinement.Features.features_extM_low_adx_attained
#check_std_axioms KrakenRefinement.Ext.adx_wf
#check_std_axioms KrakenRefinement.Ext.adxImage_check
#check_std_axioms KrakenRefinement.Ext.adx_encodable
#check_std_axioms KrakenRefinement.Ext.adxHost_progIn
#check_std_axioms KrakenRefinement.Ext.adx_end
#check_std_axioms KrakenRefinement.Ext.adx_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.startAdx_R
#check_std_axioms KrakenRefinement.Ext.adx_step_0
#check_std_axioms KrakenRefinement.Ext.adx_step_1
#check_std_axioms KrakenRefinement.Ext.adx_step_2
#check_std_axioms KrakenRefinement.Ext.adx_step_3
#check_std_axioms KrakenRefinement.Ext.adx_run
#check_std_axioms KrakenRefinement.Ext.headline_ext_adx_witness
#check_std_axioms KrakenRefinement.headline_ext
#check_std_axioms KrakenRefinement.headline_extX
#check_std_axioms KrakenRefinement.headline_extM
#check_std_axioms KrakenRefinement.instrSim_A
#check_axioms_le KrakenRefinement.Ext.adxProg_classified [propext]
#check_axioms_le KrakenRefinement.Ext.adxB_rejects [propext]
#check_axioms_le KrakenRefinement.Ext.adxWProg_classified [propext]
section ConcreteAdx
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_adx_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteAdx
-- Round 4 stage P4: the I-6 and I-7 translator fixes; rotates at every count (`S_rot816X`,
-- `S_rmwShiftNAll`) and the VEX.256 stores (`S_vexStoreY`)
#check_std_axioms KrakenRefinement.Model.Rot816.rol_bits8_all
#check_std_axioms KrakenRefinement.Model.Rot816.ror_bits8_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcl_bits8_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcr_bits8_all
#check_std_axioms KrakenRefinement.Model.Rot816.rol_bits16_all
#check_std_axioms KrakenRefinement.Model.Rot816.ror_bits16_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcl_bits16_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcr_bits16_all
#check_std_axioms KrakenRefinement.Model.Rot816.rol8_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.ror8_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcl8_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcr8_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.rol16_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.ror16_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcl16_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Rot816.rcr16_spec_ge2_all
#check_std_axioms KrakenRefinement.Model.Vex.memKey_add_inj32
#check_std_axioms KrakenRefinement.Model.Vex.getElem?_wrN32_self
#check_std_axioms KrakenRefinement.Model.Vex.wml256_run
#check_std_axioms KrakenRefinement.Model.Vex.wme_size32_run
#check_std_axioms KrakenRefinement.Model.Vex.vmov_b_mem_run_y
#check_std_axioms KrakenRefinement.Model.Vex.vmova_b_mem_run_y
#check_std_axioms KrakenRefinement.Model.Vex.vmov_b_mem_run_y67
#check_std_axioms KrakenRefinement.Model.Vex.vmova_b_mem_run_y67
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeN_eq_B
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rol8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_ror8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rcl8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rcr8
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rol16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_ror16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rcl16
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeB_rcr16
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMNAnyB
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_sopMNAny32B
#check_std_axioms KrakenRefinement.Sim.Rmw.sagreeNB_all
#check_std_axioms KrakenRefinement.Sim.Rmw.interpMasked_le31
#check_std_axioms KrakenRefinement.Sim.Rmw.sopWN_cases
#check_std_axioms KrakenRefinement.Sim.Rmw.instrSim_rmwShiftNAll
#check_std_axioms KrakenRefinement.Sim.Rmw.Classify.rmwShiftNAllB_sound
#check_std_axioms KrakenRefinement.Sim.Rot816.rol8_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.ror8_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.rcl8_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.rcr8_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.rol16_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.ror16_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.rcl16_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816.rcr16_sim_all
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rot816X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rolI8X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rolCL8
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rorI8X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rorCL8
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rclI8X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rclCL8
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rcrI8X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rcrCL8
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rolI16X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rolCL16
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rorI16X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rorCL16
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rclI16X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rclCL16
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rcrI16X
#check_std_axioms KrakenRefinement.Sim.Rot816X.instrSim_rcrCL16
#check_std_axioms KrakenRefinement.Sim.Rot816X.Classify.rot816XB_sound
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexStoreY
#check_std_axioms KrakenRefinement.Sim.Sse.storeAvx_all256
#check_std_axioms KrakenRefinement.Sim.Sse.sub_toNat_lt32_of_eq
#check_std_axioms KrakenRefinement.Sim.Sse.MemAgree.store32
#check_std_axioms KrakenRefinement.Sim.Sse.R.of_store32
#check_std_axioms KrakenRefinement.Sim.Sse.sim_store32_rip
#check_std_axioms KrakenRefinement.Sim.VexStoreY.ymmVal_zmmVec
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexStoreRowYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexAStoreRowYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovupsStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovdquStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovapsStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovdqaStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexMovStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexMovAStoreYAny
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexStoreRowY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexAStoreRowY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovupsStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovdquStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovapsStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vmovdqaStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexMovStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.instrSim_vexMovAStoreY32
#check_std_axioms KrakenRefinement.Sim.VexStoreY.Classify.vexStoreYB_sound
#check_std_axioms KrakenRefinement.Ext.rot816X_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_rot816X
#check_std_axioms KrakenRefinement.Ext.rot816XProg_classified
#check_std_axioms KrakenRefinement.Ext.rot816XProg_encodes
#check_std_axioms KrakenRefinement.Ext.rot816XProg_progIn
#check_std_axioms KrakenRefinement.Ext.rot816XB_rejects
#check_std_axioms KrakenRefinement.Ext.rot816X_wf
#check_std_axioms KrakenRefinement.Ext.rot816XImage_check
#check_std_axioms KrakenRefinement.Ext.rot816X_encodable
#check_std_axioms KrakenRefinement.Ext.rot816XHost_progIn
#check_std_axioms KrakenRefinement.Ext.rot816X_start_R
#check_std_axioms KrakenRefinement.Ext.rolcl8_first_step
#check_std_axioms KrakenRefinement.Ext.ror8x_first_step
#check_std_axioms KrakenRefinement.Ext.headline_ext_rolcl8_witness
#check_std_axioms KrakenRefinement.Ext.headline_ext_ror8x_witness
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAll_le_ext
#check_std_axioms KrakenRefinement.Ext.progIn_ext_of_rmwShiftNAll
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllProg_classified
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllProg_encodes
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllProg_progIn
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllB_rejects
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAll_wf
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllImage_check
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAll_encodable
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllHost_progIn
#check_std_axioms KrakenRefinement.Ext.rolClMem_first_step
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAll_end
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAllMem_codeDisjoint
#check_std_axioms KrakenRefinement.Ext.startRolClM_R
#check_std_axioms KrakenRefinement.Ext.headline_ext_rolClMem_witness
#check_std_axioms KrakenRefinement.Ext.vexStoreY_le_extX
#check_std_axioms KrakenRefinement.Ext.progIn_extX_of_vexStoreY
#check_std_axioms KrakenRefinement.Ext.vexStoreYProg_classified
#check_std_axioms KrakenRefinement.Ext.vexStoreYProg_progIn
#check_std_axioms KrakenRefinement.Ext.vexStoreYProg_encodes
#check_std_axioms KrakenRefinement.Ext.vexStoreYB_rejects
#check_std_axioms KrakenRefinement.Ext.vsyProg_classified
#check_std_axioms KrakenRefinement.Ext.vsyProg_progIn
#check_std_axioms KrakenRefinement.Ext.vsy_wf
#check_std_axioms KrakenRefinement.Ext.vsyImage_checkX
#check_std_axioms KrakenRefinement.Ext.vsy_end
#check_std_axioms KrakenRefinement.Ext.vsy_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.vsy_encodableX
#check_std_axioms KrakenRefinement.Ext.vsyHost_progIn
#check_std_axioms KrakenRefinement.Ext.startVSY_R
#check_std_axioms KrakenRefinement.Ext.vsy_first_step
#check_std_axioms KrakenRefinement.Ext.headline_extX_vexStoreY_witness
#check_std_axioms KrakenRefinement.Ext.rmwShiftNAll_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.rot816X_not_upstreamOp
#check_std_axioms KrakenRefinement.Ext.vexStoreY_not_upstreamOp
#check_std_axioms KrakenRefinement.Features.feat_rmwShiftNAll
#check_std_axioms KrakenRefinement.Features.feat_rot816X
#check_std_axioms KrakenRefinement.Features.feat_vexStoreY
#check_std_axioms KrakenRefinement.Features.feat_vexStoreY_low
#check_std_axioms KrakenRefinement.Ext.notVex_rmwShiftNAll
#check_std_axioms KrakenRefinement.Ext.notVex_rot816X
section ConcreteRot816X
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rolcl8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
example := KrakenRefinement.Ext.headline_ext_ror8x_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRot816X
section ConcreteRmwShiftNAll
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_ext_rolClMem_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteRmwShiftNAll
section ConcreteVexStoreY
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vexStoreY_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVexStoreY
#check_std_axioms KrakenRefinement.Ext.vsaProg_classified
#check_std_axioms KrakenRefinement.Ext.vsaProg_progIn
#check_std_axioms KrakenRefinement.Ext.vsa_wf
#check_std_axioms KrakenRefinement.Ext.vsaImage_checkX
#check_std_axioms KrakenRefinement.Ext.vsa_end
#check_std_axioms KrakenRefinement.Ext.vsa_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.vsa_encodableX
#check_std_axioms KrakenRefinement.Ext.vsaHost_progIn
#check_std_axioms KrakenRefinement.Ext.startVSA_R
#check_std_axioms KrakenRefinement.Ext.vsa_first_step
#check_std_axioms KrakenRefinement.Ext.headline_extX_vexStoreYA_witness
section ConcreteVexStoreYA
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vexStoreYA_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVexStoreYA
#check_std_axioms KrakenRefinement.Ext.vsdProg_classified
#check_std_axioms KrakenRefinement.Ext.vsdProg_progIn
#check_std_axioms KrakenRefinement.Ext.vsd_wf
#check_std_axioms KrakenRefinement.Ext.vsdImage_checkX
#check_std_axioms KrakenRefinement.Ext.vsd_end
#check_std_axioms KrakenRefinement.Ext.vsd_codeDisjointX
#check_std_axioms KrakenRefinement.Ext.vsd_encodableX
#check_std_axioms KrakenRefinement.Ext.vsdHost_progIn
#check_std_axioms KrakenRefinement.Ext.startVSD_R
#check_std_axioms KrakenRefinement.Ext.vsd_first_step
#check_std_axioms KrakenRefinement.Ext.headline_extX_vexStoreYD_witness
section ConcreteVexStoreYD
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Ext.headline_extX_vexStoreYD_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteVexStoreYD
-- Stage P3: the address-size-64 memory forms of the hand-written instructions over `xstepM`
#check_std_axioms KrakenRefinement.Manual.execMemM_run_leg
#check_std_axioms KrakenRefinement.Manual.execMemM_run_toXmm
#check_std_axioms KrakenRefinement.Manual.execMemM_run_fromXmm
#check_std_axioms KrakenRefinement.Manual.xstepM_manualMem
#check_std_axioms KrakenRefinement.Manual.intercept_mem
#check_std_axioms KrakenRefinement.Manual.decode_legMem
#check_std_axioms KrakenRefinement.Manual.decode_vexMem
#check_std_axioms KrakenRefinement.Manual.instrSimM_legMemRow
#check_std_axioms KrakenRefinement.Manual.instrSimM_pshufbM
#check_std_axioms KrakenRefinement.Manual.instrSimM_palignrM
#check_std_axioms KrakenRefinement.Manual.instrSimM_pblendwM
#check_std_axioms KrakenRefinement.Manual.instrSimM_sha256rnds2M
#check_std_axioms KrakenRefinement.Manual.instrSimM_sha256msg1M
#check_std_axioms KrakenRefinement.Manual.instrSimM_sha256msg2M
#check_std_axioms KrakenRefinement.Manual.instrSimM_vmovIn32M
#check_std_axioms KrakenRefinement.Manual.instrSimM_vmovIn64M
#check_std_axioms KrakenRefinement.Manual.instrSimM_vmovOut32M
#check_std_axioms KrakenRefinement.Manual.instrSimM_vmovOut64M
#check_std_axioms KrakenRefinement.Manual.instrSimM_sseShufM
#check_std_axioms KrakenRefinement.Manual.instrSimM_shaM
#check_std_axioms KrakenRefinement.Manual.instrSimM_vexMovMem
#check_std_axioms KrakenRefinement.Manual.sseShufMB_sound
#check_std_axioms KrakenRefinement.Manual.shaMB_sound
#check_std_axioms KrakenRefinement.Manual.vexMovMemB_sound
#check_std_axioms KrakenRefinement.Manual.instrSimM_D
#check_std_axioms KrakenRefinement.Manual.dB_sound
#check_std_axioms KrakenRefinement.Manual.D_not_extX
#check_std_axioms KrakenRefinement.Manual.xstepM_of_not_intercepted
#check_std_axioms KrakenRefinement.Manual.extMB_cases
#check_std_axioms KrakenRefinement.Manual.extMB_cases_legacy
#check_std_axioms KrakenRefinement.Features.feat_sseShufM
#check_std_axioms KrakenRefinement.Features.feat_shaM
#check_std_axioms KrakenRefinement.Features.feat_vexMovMem
#check_std_axioms KrakenRefinement.Features.feat_vexMovMem_low
#check_std_axioms KrakenRefinement.Features.features_D
#check_std_axioms KrakenRefinement.Features.features_extM
#check_std_axioms KrakenRefinement.Manual.mProg_classified
#check_std_axioms KrakenRefinement.Manual.mImage_checkX
#check_std_axioms KrakenRefinement.Manual.m_post
#check_std_axioms KrakenRefinement.Manual.startM_R
#check_std_axioms KrakenRefinement.Manual.m_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_m_witness
#check_std_axioms KrakenRefinement.headline_extM
section ConcreteP3
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Manual.headline_extM_m_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteP3
-- Stage P3, pass 2: the EVEX vmovdqu32/vmovdqa32 memory forms over `xstepM`
#check_std_axioms KrakenRefinement.Manual.decode_evexMem
#check_std_axioms KrakenRefinement.Manual.evexMem_intercept
#check_std_axioms KrakenRefinement.Manual.enc_evexMemL
#check_std_axioms KrakenRefinement.Manual.load_bytes_runW
#check_std_axioms KrakenRefinement.Manual.store_bytes_runW
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexLoad
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexStore
#check_std_axioms KrakenRefinement.Manual.sim_storeN64_ripM
#check_std_axioms KrakenRefinement.Manual.loadAvxW_all
#check_std_axioms KrakenRefinement.Manual.storeAvxW_all
#check_std_axioms KrakenRefinement.Manual.encX_evexLoad
#check_std_axioms KrakenRefinement.Manual.encX_evexStore
#check_std_axioms KrakenRefinement.Manual.evexLoad_instrEffect
#check_std_axioms KrakenRefinement.Manual.evexStore_instrEffect
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexLoadM
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexStoreM
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexMovMem
#check_std_axioms KrakenRefinement.Manual.evexMovMemB_sound
#check_std_axioms KrakenRefinement.Manual.instrSimM_D
#check_std_axioms KrakenRefinement.Manual.dB_sound
#check_std_axioms KrakenRefinement.Manual.D_not_extX
#check_std_axioms KrakenRefinement.Features.feat_evexMovMem
#check_std_axioms KrakenRefinement.Features.features_D
#check_std_axioms KrakenRefinement.Features.features_extM
#check_std_axioms KrakenRefinement.Manual.extMB_cases_evexMem
#check_std_axioms KrakenRefinement.Manual.emProg_classified
#check_std_axioms KrakenRefinement.Manual.emImage_checkX
#check_std_axioms KrakenRefinement.Manual.em_post
#check_std_axioms KrakenRefinement.Manual.startEM_R
#check_std_axioms KrakenRefinement.Manual.em_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_em_witness
section ConcreteP3EM
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Manual.headline_extM_em_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteP3EM
-- Stage P3, pass 3: the EVEX vprord/vpsrld/vpternlogd memory forms over `xstepM`
#check_std_axioms KrakenRefinement.Manual.enc_evexMemLI
#check_std_axioms KrakenRefinement.Manual.evexMemHeadV_eq
#check_std_axioms KrakenRefinement.Manual.evP0_memI
#check_std_axioms KrakenRefinement.Manual.evP2_KL
#check_std_axioms KrakenRefinement.Manual.decode_evexMemI
#check_std_axioms KrakenRefinement.Manual.evexMemI_intercept
#check_std_axioms KrakenRefinement.Manual.encX_evexArith
#check_std_axioms KrakenRefinement.Manual.arithForm
#check_std_axioms KrakenRefinement.Manual.evexArith_instrEffect
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexArith
#check_std_axioms KrakenRefinement.Manual.arith_bridge
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexArithM
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexArithMem
#check_std_axioms KrakenRefinement.Manual.evexArithMemB_sound
#check_std_axioms KrakenRefinement.Manual.instrSimM_D
#check_std_axioms KrakenRefinement.Manual.dB_sound
#check_std_axioms KrakenRefinement.Manual.D_not_extX
#check_std_axioms KrakenRefinement.Features.feat_evexArithMem
#check_std_axioms KrakenRefinement.Features.features_D
#check_std_axioms KrakenRefinement.Features.features_extM
#check_std_axioms KrakenRefinement.Manual.extMB_cases
#check_std_axioms KrakenRefinement.Manual.extMB_cases_evexMem
#check_std_axioms KrakenRefinement.Manual.imProg_classified
#check_std_axioms KrakenRefinement.Manual.imImage_checkX
#check_std_axioms KrakenRefinement.Manual.im_post
#check_std_axioms KrakenRefinement.Manual.startIM_R
#check_std_axioms KrakenRefinement.Manual.im_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_im_witness
section ConcreteP3IM
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Manual.headline_extM_im_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteP3IM

-- EVEX compressed displacement (disp8*N, ModRM.mod = 01)
#check_std_axioms KrakenRefinement.Enc.disp8N
#check_std_axioms KrakenRefinement.Manual.memModN_bd
#check_std_axioms KrakenRefinement.Manual.memModN_bi
#check_std_axioms KrakenRefinement.Manual.memModN_eq_long
#check_std_axioms KrakenRefinement.Manual.mem_disp8N
#check_std_axioms KrakenRefinement.Manual.ff_shapeN
#check_std_axioms KrakenRefinement.Manual.ofInt8_signExtend64
#check_std_axioms KrakenRefinement.Manual.int64_ofInt_toInt8
#check_std_axioms KrakenRefinement.Manual.krAddrAny_disp8N
#check_std_axioms KrakenRefinement.Manual.nshape_split
#check_std_axioms KrakenRefinement.Manual.sibB_length
#check_std_axioms KrakenRefinement.Manual.rmB_lt
#check_std_axioms KrakenRefinement.Manual.ofNat3_eq_four
#check_std_axioms KrakenRefinement.Manual.evexEA_run_ne
#check_std_axioms KrakenRefinement.Manual.evexEA_run_one
#check_std_axioms KrakenRefinement.Manual.evexEA_disp8N
#check_std_axioms KrakenRefinement.Manual.enc_evexMemN
#check_std_axioms KrakenRefinement.Manual.enc_evexMemNI
#check_std_axioms KrakenRefinement.Manual.decode_evexMem
#check_std_axioms KrakenRefinement.Manual.decode_evexMemI
#check_std_axioms KrakenRefinement.Manual.evexMem_intercept
#check_std_axioms KrakenRefinement.Manual.evexMemI_intercept
#check_std_axioms KrakenRefinement.Manual.evexLL_bytes
#check_std_axioms KrakenRefinement.Manual.encX_evexLoad
#check_std_axioms KrakenRefinement.Manual.encX_evexStore
#check_std_axioms KrakenRefinement.Manual.encX_evexArith
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexLoad
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexStore
#check_std_axioms KrakenRefinement.Manual.execMemM_run_evexArith
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexMovMem
#check_std_axioms KrakenRefinement.Manual.instrSimM_evexArithMem
#check_std_axioms KrakenRefinement.Manual.instrSimM_D
#check_std_axioms KrakenRefinement.headline_extM
#check_std_axioms KrakenRefinement.Manual.emImage_checkX
#check_std_axioms KrakenRefinement.Manual.em_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_em_witness
#check_std_axioms KrakenRefinement.Manual.imImage_checkX
#check_std_axioms KrakenRefinement.Manual.im_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_im_witness
#check_std_axioms KrakenRefinement.Manual.d8Prog_classified
#check_std_axioms KrakenRefinement.Manual.d8_mod01
#check_std_axioms KrakenRefinement.Manual.d8_wf
#check_std_axioms KrakenRefinement.Manual.d8Image_checkX
#check_std_axioms KrakenRefinement.Manual.d8_post
#check_std_axioms KrakenRefinement.Manual.d8_encodableX
#check_std_axioms KrakenRefinement.Manual.d8_codeDisjoint
#check_std_axioms KrakenRefinement.Manual.startD8_R
#check_std_axioms KrakenRefinement.Manual.d8_steps
#check_std_axioms KrakenRefinement.Manual.headline_extM_d8_witness
section ConcreteD8N
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := KrakenRefinement.Manual.headline_extM_d8_witness (⟨()⟩ : Nonempty SailChoice.src.α)
end ConcreteD8N
