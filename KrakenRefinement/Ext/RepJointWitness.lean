import KrakenRefinement.Ext.Lift.Headline
import KrakenRefinement.Ext.RepWitness
import KrakenRefinement.Ext.Unary2
import KrakenRefinement.Ext.ExtMisc
import KrakenRefinement.Sim.Forms.Ret

/-!
# Stage E6 (`String`): the §2.3 (6) joint witness of the step1 route (EXTEND-ABC §2.6)

`jointProg` is `push %rbx; mul %rbx; rep movsb; pop %rbx; jmp *%rax` (EL's `witnessProg`,
`jointProg_eq`), laid out at 0x401000. It needs `mul` (E2), `rep movsb` (E6) and `jmp r64` (E4) in
`S_ext`, and it is outside the old stack discipline (`stackCheck_witness_false`).
`headline_ext_step1X_joint` gives every premise of `headline_ext_step1X` on it at once, from
`startJoint` (rax = 0x401000, rbx = 1, rcx = 2, rsi = 0x600000, rdi = 0x600002, rsp = 0x600018,
the 32 bytes `jointMem` at 0x600000), and applies it: the run `joint_run` under Kraken's plain
`step1` goes through all five instructions (`rep movsb` with count 2) and jumps back to 0x401000
with rsp restored and `11 22` copied to 0x600002.

`mulRetProg` (`mul %rbx; ret`) gives the same for `headline_ext_retX`, from `startJoint` with the
return address 0x401000 in the 8 bytes at rsp (`headline_ext_retX_joint`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Lift
open KrakenRefinement.Ext.Lift KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- `push %rbx; mul %rbx; rep movsb; pop %rbx; jmp *%rax`. -/
def jointProg : Program :=
  [.instr (.regular .W64 .W64 (.push (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 (.mul (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W8 (.movs true)),
   .instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 (.jmp (.reg (.low .rax .W64))))]

/-- It is EL's `witnessProg`. -/
theorem jointProg_eq : jointProg = witnessProg := rfl

/-- `mul %rbx; ret`. -/
def mulRetProg : Program :=
  [.instr (.regular .W64 .W64 (.mul (.reg (.low .rbx .W64)))), .instr (.regular .W64 .W64 .ret)]

/-- The classifiers of the batches `jointProg` and `mulRetProg` draw on. -/
def jointB (i : Instr) : Bool :=
  Programs3a20.xmss3a20B i || Unary2.Classify.unary2B i || ExtMisc.Classify.extMiscB i ||
    Rep.Classify.stringB i

theorem jointB_sound {i : Instr} (h : jointB i = true) : S_ext i := by
  simp only [jointB, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact xmss3a20_le_ext _ (Programs3a20.xmss3a20B_sound h)
  · exact unary2_le_ext _ (Unary2.Classify.unary2B_sound h)
  · exact extMisc_le_ext _ (ExtMisc.Classify.extMiscB_sound h)
  · exact string_le_ext _ (Rep.Classify.stringB_sound h)

theorem jointProg_classified : allInstrs jointB jointProg = true := by decide +kernel

theorem mulRetProg_classified : allInstrs jointB mulRetProg = true := by decide +kernel

theorem stackCheckX_mulRetProg : stackCheckX mulRetProg = true := by decide +kernel

/-- 32 bytes at 0x600000: `11 22` (the copy source), zeros, and at 0x600018 the return address
0x401000 (for `mulRetProg`). -/
def jointMem : DataMem :=
  ([0x11, 0x22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] : List UInt8).At
    (0x600000 : BitVec 64)

def jointData : MachineData :=
  { regs := { rax := 0x401000, rbx := 1, rcx := 2, rsi := 0x600000, rdi := 0x600002,
              rsp := 0x600018 },
    dmem := jointMem }

theorem jointMem_range {a : BitVec 64} (h : a ∈ jointMem) :
    0x600000 ≤ a.toNat ∧ a.toNat < 0x600020 := by
  have := range_of_mem_At (by decide) h
  simpa using this

theorem jointMem_domMargin : DomMargin jointMem := fun _ h => by
  have := jointMem_range h
  omega

theorem jointRsp_mem : rspOf jointData ∈ jointData.dmem :=
  (mem_At_iff _ _ _).mpr ⟨24, by decide, by decide⟩

/-- The post of `jointProg`'s run: back at 0x401000, rsp restored, `11 22` copied to 0x600002. -/
def jointPost (s : MachineState) : Prop :=
  s.pc.toBitVec = 0x401000 ∧ rspOf s.data = 0x600018 ∧
    Mem.loadBytes s.data.dmem 0x600002 2 = some [0x11, 0x22]

theorem jointPost_canon (s : MachineState) (h : jointPost s) : CanonSucc s :=
  ⟨by rw [h.1]; decide, by rw [h.2.1]; decide⟩

/-- `repString` at address size 64 is `repeatString` at the count in rcx. -/
theorem repString64_intro {step : MachineData → (MachineData → Effects) → Effects}
    {rs : List Reg64} {d : MachineData} {next : MachineData → Effects} {P : MachineState → Prop}
    (c : Nat) (hc : (d.regs.get64 .rcx).toNat = c)
    (h : (@MachineData.repeatString ⟨.W64⟩ step c d next).All P) :
    (@MachineData.repString ⟨.W64⟩ step rs d next).All P := by
  unfold MachineData.repString
  simp only [get_low64, hc, show (Width.W64 == Width.W32) = false from rfl, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  exact h

/-! ## `jointProg` -/

/-- `jointProg` at 0x401000, no GOT. -/
def jointImage : Image :=
  ⟨0x401000, jointProg, [[0x53], [0x48, 0xF7, 0xE3], [0xF3, 0xA4], [0x5B], [0xFF, 0xE0]], []⟩

theorem joint_noWrap : jointImage.NoWrap := by decide +kernel

theorem jointImage_check : jointImage.check = true := by decide +kernel

@[instance_reducible] def jointHost : Host := jointImage.host joint_noWrap

section
attribute [local instance] jointHost

theorem joint_encodable : Encodable Enc.enc (fun _ => {}) :=
  jointImage.encodable joint_noWrap jointImage_check

theorem jointHost_progIn : ProgIn S_ext Host.prog :=
  Programs3a20.progIn_mono (fun _ h => jointB_sound h) (progIn_of_all (fun _ h => h) jointProg_classified)

theorem jointHost_stackX : stackCheckX Host.prog = true ∧ stackCheck Host.prog = false :=
  ⟨stackCheckX_witness, stackCheck_witness_false⟩

private theorem joint_next (k : Nat) (hk : k < 4) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

theorem joint_end : jointImage.base + (jointImage.exeProg.map (·.size)).sum = 0x401009 := by
  decide +kernel

theorem joint_byteAddr_lt (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (codeBytes Enc.enc hints k).length) : (byteAddr k j).toNat < 0x401009 := by
  have htot :
      Host.exe.sizeBefore Host.exe.program.length = (jointImage.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = jointImage.exeProg from jointImage.apply_program]
  have hst : Host.exe.startAddr.toBitVec.toNat = jointImage.base := by
    show (Int64.ofNat jointImage.base).toBitVec.toNat = _
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := joint_end; omega)
  have hend := joint_end
  have := byteAddr_toNat_lt (enc_codeBytes_le hints) (by rw [htot, hst]; omega) hj
  rw [htot, hst] at this
  omega

theorem jointMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints jointMem :=
  fun _ _ hj hm => by
    have h1 := joint_byteAddr_lt hints hj
    have h2 := jointMem_range hm
    omega

/-- The start state: `jointData` at directive 0. -/
def startJoint : MachineState := ⟨jointData, Host.addrOf 0⟩

/-- Evaluates a load from the stores into `jointMem` to a literal (see `RepWitness.lean`). -/
local macro "mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [startJoint, jointData, jointMem, MachineData.stepString, MachineData.stringPtr,
    Mem.loadBytes,
    Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ, List.range_zero]
  decide +kernel))

theorem startJoint_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startJoint σ :=
  rTotal Enc.enc (fun _ => {}) _ hne joint_encodable (jointImage.codeConsistent joint_noWrap _)
    (fun _ ha => canonical_of_lt (by have := jointMem_range ha; omega))
    (by simp only [startJoint, Image.host_addrOf]; decide +kernel) (jointMem_codeDisjoint _)

/-- Projects the record away (the flags `mul` leaves undetermined), then evaluates. -/
local macro "reg_eval" : tactic => `(tactic| (
  dsimp only [startJoint, jointData, MachineData.stepString, rspOf]
  decide +kernel))

/-- Kraken, plain `step1`: the five instructions, `rep movsb` with count 2, back to 0x401000. -/
theorem joint_run : Eventually (step1 Host.exe) jointPost startJoint := by
  -- push %rbx
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 0) rfl rfl, push_instrEffect]
  refine store_intro (bs := [0, 0, 0, 0, 0, 0, 0, 0]) (by mem_eval) ?_
  -- mul %rbx
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 1) rfl (joint_next 0 (by omega)), Unary2.mul64_instrEffect]
  intro sf zf af pf
  -- rep movsb
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 2) rfl (joint_next 1 (by omega)), Rep.movs_instrEffect]
  simp only [↓reduceIte]
  refine repString64_intro 2 (by reg_eval) ?_
  simp only [MachineData.repeatString, Rep.movsStep]
  refine load_intro (bs := [0x11]) (by mem_eval) ?_
  refine store_intro (bs := [0]) (by mem_eval) ?_
  refine load_intro (bs := [0x22]) (by mem_eval) ?_
  refine store_intro (bs := [0]) (by mem_eval) ?_
  -- pop %rbx
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 3) rfl (joint_next 2 (by omega)), pop_instrEffect]
  refine load_intro (bs := [1, 0, 0, 0, 0, 0, 0, 0]) (by mem_eval) ?_
  -- jmp *%rax
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 4) rfl (joint_next 3 (by omega)), ExtMisc.jmpReg_instrEffect]
  refine .done _ ⟨by reg_eval, by reg_eval, by mem_eval⟩

end

/-- §2.3 (6) on `jointProg`: every premise of `headline_ext_step1X` holds from `startJoint` (the
program is outside the old discipline), and `headline_ext_step1X` gives a model run of at least
one step to a state `R`-related to a Kraken state satisfying `jointPost`. -/
theorem headline_ext_step1X_joint [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := jointHost
    ProgIn S_ext Host.prog ∧ Encodable Enc.enc (fun _ => {}) ∧ StackDisciplineX Host.prog ∧
      stackCheck Host.prog = false ∧ (∀ s', jointPost s' → CanonSucc s') ∧
      DomMargin startJoint.data.dmem ∧ StackNear startJoint.data ∧
      Eventually (step1 Host.exe) jointPost startJoint ∧
      ∃ σ, R Enc.enc (fun _ => {}) startJoint σ ∧
        ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ jointPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := jointHost
  have hst : StackDisciplineX Host.prog := stackDisciplineX_witness
  obtain ⟨σ, hR⟩ := startJoint_R hne
  refine ⟨jointHost_progIn, joint_encodable, hst, stackCheck_witness_false, jointPost_canon,
    jointMem_domMargin, stackNear_of_mem jointRsp_mem, joint_run, σ, hR, ?_⟩
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext_step1X (hints := fun _ => {}) startJoint σ _ jointHost_progIn joint_encodable hst
      jointPost_canon jointMem_domMargin (stackNear_of_mem jointRsp_mem) hR joint_run
  refine ⟨n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startJoint σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.2.2 (by
    simp (disch := decide) only [startJoint, jointData, jointMem, Mem.loadBytes,
      Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ, List.range_zero]
    decide +kernel)

/-! ## `mulRetProg` -/

/-- `mulRetProg` at 0x401000, no GOT. -/
def mulRetImage : Image := ⟨0x401000, mulRetProg, [[0x48, 0xF7, 0xE3], [0xC3]], []⟩

theorem mulRet_noWrap : mulRetImage.NoWrap := by decide +kernel

theorem mulRetImage_check : mulRetImage.check = true := by decide +kernel

@[instance_reducible] def mulRetHost : Host := mulRetImage.host mulRet_noWrap

section
attribute [local instance] mulRetHost

theorem mulRet_encodable : Encodable Enc.enc (fun _ => {}) :=
  mulRetImage.encodable mulRet_noWrap mulRetImage_check

theorem mulRetHost_progIn : ProgIn S_ext Host.prog :=
  Programs3a20.progIn_mono (fun _ h => jointB_sound h) (progIn_of_all (fun _ h => h)
    mulRetProg_classified)

theorem mulRet_end : mulRetImage.base + (mulRetImage.exeProg.map (·.size)).sum = 0x401004 := by
  decide +kernel

theorem mulRet_byteAddr_lt (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (codeBytes Enc.enc hints k).length) : (byteAddr k j).toNat < 0x401004 := by
  have htot :
      Host.exe.sizeBefore Host.exe.program.length = (mulRetImage.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = mulRetImage.exeProg from mulRetImage.apply_program]
  have hst : Host.exe.startAddr.toBitVec.toNat = mulRetImage.base := by
    show (Int64.ofNat mulRetImage.base).toBitVec.toNat = _
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := mulRet_end; omega)
  have hend := mulRet_end
  have := byteAddr_toNat_lt (enc_codeBytes_le hints) (by rw [htot, hst]; omega) hj
  rw [htot, hst] at this
  omega

/-- The start state of `mulRetProg`: `jointData` (the return address 0x401000 at rsp). -/
def startMulRet : MachineState := ⟨jointData, Host.addrOf 0⟩

theorem startMulRet_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startMulRet σ :=
  rTotal Enc.enc (fun _ => {}) _ hne mulRet_encodable (mulRetImage.codeConsistent mulRet_noWrap _)
    (fun _ ha => canonical_of_lt (by have := jointMem_range ha; omega))
    (by simp only [startMulRet, Image.host_addrOf]; decide +kernel)
    (fun _ _ hj hm => by
      have h1 := mulRet_byteAddr_lt _ hj
      have h2 := jointMem_range hm
      omega)

/-- The post of `mulRetProg`'s run, in `headline_ext_retX`'s shape: returned to 0x401000, rsp 8
above, and rax = 0x401000 · 1. -/
def mulRetPost (st : MachineState) : Prop :=
  st.pc = 0x401000 ∧ rspOf st.data = rspOf startMulRet.data + 8#64 ∧
    st.data.regs.get64 .rax = 0x401000

/-- Kraken, plain `step1`: `mul %rbx`, then `ret` to the address at rsp. -/
theorem mulRet_run : Eventually (step1 Host.exe) mulRetPost startMulRet := by
  -- mul %rbx
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 0) rfl rfl, Unary2.mul64_instrEffect]
  intro sf zf af pf
  -- ret
  refine .step _ _ ?_ fun _ h => h
  rw [step1_eq_instrEffect (k := 1) rfl (by simp only [Image.host_addrOf]; decide +kernel),
    ret_instrEffect]
  refine load_intro (bs := [0x00, 0x10, 0x40, 0, 0, 0, 0, 0]) ?_ ?_
  · simp (disch := decide) only [startMulRet, jointData, jointMem, Mem.loadBytes,
      Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ, List.range_zero]
    decide +kernel
  · refine .done _ ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [startMulRet, jointData, rspOf]
      decide +kernel

end

/-- §2.3 (6) on `mulRetProg`: every premise of `headline_ext_retX` holds from `startMulRet`
(`r` = 0x401000, `Q` = rax is 0x401000), and `headline_ext_retX` gives a model run to a state
`R`-related to a Kraken state that returned to 0x401000 with rsp 8 above. -/
theorem headline_ext_retX_joint [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := mulRetHost
    ProgIn S_ext Host.prog ∧ Encodable Enc.enc (fun _ => {}) ∧ StackDisciplineX Host.prog ∧
      stackCheck Host.prog = false ∧ DomMargin startMulRet.data.dmem ∧
      rspOf startMulRet.data ∈ startMulRet.data.dmem ∧ Canonical (0x401000 : Int64).toBitVec ∧
      Eventually (step1 Host.exe) mulRetPost startMulRet ∧
      ∃ σ, R Enc.enc (fun _ => {}) startMulRet σ ∧
        ∃ n σ' s', runN n σ = some σ' ∧ mulRetPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := mulRetHost
  have hst : StackDisciplineX Host.prog := stackDisciplineX_of_check stackCheckX_mulRetProg
  have hcan : Canonical (0x401000 : Int64).toBitVec := by decide
  obtain ⟨σ, hR⟩ := startMulRet_R hne
  refine ⟨mulRetHost_progIn, mulRet_encodable, hst, by decide +kernel, jointMem_domMargin,
    jointRsp_mem, hcan, mulRet_run, σ, hR, ?_⟩
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext_retX (hints := fun _ => {}) (Q := fun d => d.regs.get64 .rax = 0x401000)
      mulRetHost_progIn mulRet_encodable hst jointMem_domMargin jointRsp_mem hcan hR mulRet_run
  exact ⟨n, σ', s', hrun, hpost, hR'⟩

end KrakenRefinement.Ext
