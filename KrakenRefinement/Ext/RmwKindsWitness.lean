import KrakenRefinement.Ext.RmwWitness
import KrakenRefinement.Ext.RmwShiftWitness
import KrakenRefinement.Ext.RmwUnaryWitness
import KrakenRefinement.Ext.RmwShiftNWitness

/-!
# Stage S4 (read-modify-write): one-step runs through the remaining memory-operand kinds

The witnesses `RmwWitness`, `RmwShiftWitness`, `RmwUnaryWitness` and `RmwShiftNWitness` run the
first directive of their program. This file runs, on the same laid-out programs and the same data
bytes `01 00 00 00` at 0x600000, one Kraken step of a directive of each kind those runs do not
reach, and applies `headline_ext` to each run:

* `add byte [rsi], 5` (`rmwAluProg` directive 14, `[m], imm`; stores 6): `addImmPost`;
* `add r8b, [rsi + 3]` (directive 7, `r, [m]`; r8b becomes 6): `addRmPost`;
* `test edx, [rsi]` (directive 13, written `test [rsi], edx` in `RmwWitness`; no store, ZF
  clear): `testPost`;
* `sar dword [rbx - 4], cl` (`rmwShiftProg` directive 2, shift by `cl`; stores 0, CF set):
  `sarClPost`;
* `not word [r13 + 0]` (`rmwUnaryProg` directive 6, the flag-free unary; stores `fe ff`):
  `notPost`;
* `shl word [rdi + rcx*4 + 8], 1` (`rmwShiftNProg` directive 1, the `D1` count-1 form; stores 2):
  `shl1Post`.

Each `*_first_step` is an `Eventually step1C` run of one step, so Kraken's step there is not
`False`; each `headline_ext_*_witness` gets a model run to a state `R`-related to the post.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

section
attribute [local instance] rmwAluHost

private theorem alu_canonical (k : Nat) (hk : k ≤ 22) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ => decide +kernel
  | _ + 23, h => exact absurd h (by omega)

/-- `R` holds for every Kraken state over `rmwMem4` at a directive of `rmwAluProg`. -/
theorem rmwAlu_R_at [SailChoice] (hne : Nonempty SailChoice.src.α) (s : MachineState)
    (hd : s.data.dmem = rmwMem4) (k : Nat) (hk : k ≤ 22) (hpc : s.pc = Host.addrOf k) :
    ∃ σ, R Enc.enc (fun _ => {}) s σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwAlu_encodable (rmwAluImage.codeConsistent rmwAlu_wf _)
    (fun a ha => by
      rw [hd] at ha
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (hpc ▸ alu_canonical k hk) (hd ▸ rmwMem4_codeDisjoint _)

private theorem alu_next (k : Nat) (hk : k < 22) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ => decide +kernel
  | _ + 22, h => exact absurd h (by omega)

/-! ## `add byte [rsi], 5` -/

/-- Kraken's start state at directive 14: rsi = 0x600000. -/
def startAddImm : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, dmem := rmwMem4 }, Host.addrOf 14⟩

/-- 6 stored at 0x600000, at directive 15. -/
def addImmPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [6, 0, 0, 0] ∧ s.pc = Host.addrOf 15

private theorem rmwAlu_prog_14 :
    Host.prog[14]? = some (.instr (.regular .W64 .W8
      (.add (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.imm (.int64 5)))) : Directive) := rfl

theorem addImm_first_step : Eventually step1C addImmPost startAddImm := by
  refine .step _ addImmPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwAlu_prog_14 rfl]
  have ha : kA 14 startAddImm.data.regs .rsi none (.int64 0) = 0x600000#64 := by decide +kernel
  have hl : Mem.loadBytes startAddImm.data.dmem (kA 14 startAddImm.data.regs .rsi none (.int64 0))
      Width.W8.bytes = some [1] := by
    rw [ha]; rep_mem_eval [startAddImm, rmwMem4]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, alu_next 14 (by omega)⟩, ?_, ?_⟩
  · show Mem.loadBytes (Mem.storeInt startAddImm.data.dmem
      (kA 14 startAddImm.data.regs .rsi none (.int64 0)) _ _) 0x600000 4 = _
    rw [ha]; rep_mem_eval [startAddImm, rmwMem4]
  · show Canonical (nxt 14).toBitVec
    rw [nxt, alu_next 14 (by omega)]
    exact alu_canonical 15 (by omega)
  · exact (by decide +kernel : Canonical (startAddImm.data.regs.get64 .rsp))

/-! ## `add r8b, [rsi + 3]` -/

/-- Kraken's start state at directive 7: rsi = 0x5ffffd (so `rsi + 3` = 0x600000), r8 = 5. -/
def startAddRm : MachineState :=
  ⟨{ regs := { rsi := 0x5ffffd, r8 := 5 }, dmem := rmwMem4 }, Host.addrOf 7⟩

/-- r8b = 6, at directive 8. -/
def addRmPost (s : MachineState) : Prop :=
  s.data.regs.get (.low .r8 .W8) = 6#8 ∧ s.pc = Host.addrOf 8

private theorem rmwAlu_prog_7 :
    Host.prog[7]? = some (.instr (.regular .W64 .W8
      (.add (.reg (.low .r8 .W8)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 3⟩))))
        : Directive) := rfl

theorem addRm_first_step : Eventually step1C addRmPost startAddRm := by
  refine .step _ addRmPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwAlu_prog_7 rfl]
  have ha : kA 7 startAddRm.data.regs .rsi none (.int64 3) = 0x600000#64 := by decide +kernel
  have hl : Mem.loadBytes startAddRm.data.dmem (kA 7 startAddRm.data.regs .rsi none (.int64 3))
      Width.W8.bytes = some [1] := by
    rw [ha]; rep_mem_eval [startAddRm, rmwMem4]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [MachineData.set, MachineData.setReg]
  refine ⟨⟨by decide +kernel, alu_next 7 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 7).toBitVec
    rw [nxt, alu_next 7 (by omega)]
    exact alu_canonical 8 (by omega)
  · exact (by decide +kernel : Canonical (startAddRm.data.regs.get64 .rsp))

/-! ## `test edx, [rsi]` -/

/-- Kraken's start state at directive 13: rsi = 0x600000, rdx = 1. -/
def startTest : MachineState :=
  ⟨{ regs := { rsi := 0x600000, rdx := 1 }, dmem := rmwMem4 }, Host.addrOf 13⟩

/-- ZF clear (1 & 1 ≠ 0), memory unchanged, at directive 14. -/
def testPost (s : MachineState) : Prop :=
  s.data.status.zf = false ∧ s.data.dmem = rmwMem4 ∧ s.pc = Host.addrOf 14

private theorem rmwAlu_prog_13 :
    Host.prog[13]? = some (.instr (.regular .W64 .W32
      (.test (.reg (.low .rdx .W32)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 0⟩))))
        : Directive) := rfl

theorem test_first_step : Eventually step1C testPost startTest := by
  refine .step _ testPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwAlu_prog_13 rfl]
  have ha : kA 13 startTest.data.regs .rsi none (.int64 0) = 0x600000#64 := by decide +kernel
  have hl : Mem.loadBytes startTest.data.dmem (kA 13 startTest.data.regs .rsi none (.int64 0))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [ha]; rep_mem_eval [startTest, rmwMem4]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  intro af
  refine ⟨⟨by revert af; decide +kernel, rfl, alu_next 13 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 13).toBitVec
    rw [nxt, alu_next 13 (by omega)]
    exact alu_canonical 14 (by omega)
  · exact (by decide +kernel : Canonical (startTest.data.regs.get64 .rsp))

/-- `headline_ext` on `rmwAluHost` from a state over `rmwMem4` at directive `k`. -/
theorem rmwAlu_headline [SailChoice] (hne : Nonempty SailChoice.src.α) (s : MachineState)
    (hd : s.data.dmem = rmwMem4) (k : Nat) (hk : k ≤ 22) (hpc : s.pc = Host.addrOf k)
    (P : MachineState → Prop) (h : Eventually step1C P s) :
    ∃ σ, R Enc.enc (fun _ => {}) s σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ P s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ := rmwAlu_R_at hne s hd k hk hpc
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) s σ _ rmwAluHost_progIn rmwAlu_encodable hR h
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

theorem headline_ext_addImm_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startAddImm σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ addImmPost s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAlu_headline hne _ rfl 14 (by omega) rfl _ addImm_first_step

theorem headline_ext_addRm_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startAddRm σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ addRmPost s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAlu_headline hne _ rfl 7 (by omega) rfl _ addRm_first_step

theorem headline_ext_test_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startTest σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ testPost s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAlu_headline hne _ rfl 13 (by omega) rfl _ test_first_step

end

/-! ## `sar dword [rbx - 4], cl` -/

section
attribute [local instance] rmwShiftHost

/-- Kraken's start state at directive 2 of `rmwShiftProg`: rbx = 0x600004, rcx = 1. -/
def startSarCl : MachineState :=
  ⟨{ regs := { rbx := 0x600004, rcx := 1 }, dmem := rmwMem4 }, Host.addrOf 2⟩

/-- 0 stored at 0x600000, CF = the bit shifted out (1), at directive 3. -/
def sarClPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0, 0, 0, 0] ∧ s.data.status.cf = true ∧
    s.pc = Host.addrOf 3

private theorem rmwShift_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W32
      (.sar (.mem ⟨some (.reg .rbx), none, .int64 (-4)⟩) .cl)) : Directive) := rfl

private theorem shift_next_2 :
    Host.addrOf 2 + Int64.ofNat (Host.layout.instrSize 2) = Host.addrOf 3 := by
  simp only [Image.host_addrOf]; decide +kernel

theorem sarCl_first_step : Eventually step1C sarClPost startSarCl := by
  refine .step _ sarClPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwShift_prog_2 rfl]
  have ha : kA 2 startSarCl.data.regs .rbx none (.int64 (-4)) = 0x600000#64 := by decide +kernel
  have hl : Mem.loadBytes startSarCl.data.dmem (kA 2 startSarCl.data.regs .rbx none (.int64 (-4)))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [ha]; rep_mem_eval [startSarCl, rmwMem4]
  have hc : ShiftCountExpr.cl.interpMasked startSarCl.data ⟨Host.addrOf 2, nxt 2⟩ .W32 = 1 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [hc, show ((1 : Nat) == 0) = false from rfl, show ((1 : Nat) == 1) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, Effects.All]
  intro af
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, by revert af; decide +kernel, shift_next_2⟩, ?_, ?_⟩
  · show Mem.loadBytes (Mem.storeInt startSarCl.data.dmem
      (kA 2 startSarCl.data.regs .rbx none (.int64 (-4))) _ _) 0x600000 4 = _
    rw [ha]; rep_mem_eval [startSarCl, rmwMem4]
  · show Canonical (nxt 2).toBitVec
    rw [nxt, shift_next_2]
    simp only [Image.host_addrOf]; decide +kernel
  · exact (by decide +kernel : Canonical (startSarCl.data.regs.get64 .rsp))

theorem headline_ext_sarCl_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startSarCl σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ sarClPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ : ∃ σ, R Enc.enc (fun _ => {}) startSarCl σ :=
    rTotal Enc.enc (fun _ => {}) _ hne rmwShift_encodable
      (rmwShiftImage.codeConsistent rmwShift_wf _)
      (fun a ha => by
        have h := range_of_mem_At (by decide) ha
        simp at h
        exact canonical_of_lt (by omega))
      (by simp only [startSarCl, Image.host_addrOf]; decide +kernel) (rmwShiftMem_codeDisjoint _)
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) startSarCl σ _ rmwShiftHost_progIn rmwShift_encodable hR
      sarCl_first_step
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

end

/-! ## `not word [r13 + 0]` -/

section
attribute [local instance] rmwUnaryHost

/-- Kraken's start state at directive 6 of `rmwUnaryProg`: r13 = 0x600000. -/
def startNotM : MachineState :=
  ⟨{ regs := { r13 := 0x600000 }, dmem := rmwMem4 }, Host.addrOf 6⟩

/-- `~~~1` = `fe ff` stored at 0x600000, at directive 7. -/
def notPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0xfe, 0xff, 0, 0] ∧ s.pc = Host.addrOf 7

private theorem rmwUnary_prog_6 :
    Host.prog[6]? = some (.instr (.regular .W64 .W16
      (UOp.not.mk (.mem ⟨some (.reg .r13), none, .int64 0⟩))) : Directive) := rfl

private theorem unary_next_6 :
    Host.addrOf 6 + Int64.ofNat (Host.layout.instrSize 6) = Host.addrOf 7 := by
  simp only [Image.host_addrOf]; decide +kernel

theorem notMem_first_step : Eventually step1C notPost startNotM := by
  refine .step _ notPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwUnary_prog_6 rfl]
  have ha : kA 6 startNotM.data.regs .r13 none (.int64 0) = 0x600000#64 := by decide +kernel
  have hl : Mem.loadBytes startNotM.data.dmem (kA 6 startNotM.data.regs .r13 none (.int64 0))
      Width.W16.bytes = some [1, 0] := by
    rw [ha]; rep_mem_eval [startNotM, rmwMem4]
  refine uop_mem_intro 6 .not .r13 none (.int64 0) _ _ hl ?_
  simp only [memNextU]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, unary_next_6⟩, ?_, ?_⟩
  · show Mem.loadBytes (Mem.storeInt startNotM.data.dmem
      (kA 6 startNotM.data.regs .r13 none (.int64 0)) _ _) 0x600000 4 = _
    rw [ha]; rep_mem_eval [startNotM, rmwMem4]
  · show Canonical (nxt 6).toBitVec
    rw [nxt, unary_next_6]
    simp only [Image.host_addrOf]; decide +kernel
  · exact (by decide +kernel : Canonical (startNotM.data.regs.get64 .rsp))

theorem headline_ext_notMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startNotM σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ notPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ : ∃ σ, R Enc.enc (fun _ => {}) startNotM σ :=
    rTotal Enc.enc (fun _ => {}) _ hne rmwUnary_encodable
      (rmwUnaryImage.codeConsistent rmwUnary_wf _)
      (fun a ha => by
        have h := range_of_mem_At (by decide) ha
        simp at h
        exact canonical_of_lt (by omega))
      (by simp only [startNotM, Image.host_addrOf]; decide +kernel) (rmwUnaryMem_codeDisjoint _)
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) startNotM σ _ rmwUnaryHost_progIn rmwUnary_encodable hR
      notMem_first_step
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

end

/-! ## `shl word [rdi + rcx*4 + 8], 1` -/

section
attribute [local instance] rmwShiftNHost

/-- Kraken's start state at directive 1 of `rmwShiftNProg`: rdi = 0x5ffff8, rcx = 0. -/
def startShl1 : MachineState :=
  ⟨{ regs := { rdi := 0x5ffff8 }, dmem := rmwMem4 }, Host.addrOf 1⟩

/-- 2 stored at 0x600000, at directive 2. -/
def shl1Post (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [2, 0, 0, 0] ∧ s.pc = Host.addrOf 2

private theorem rmwShiftN_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W16
      (.shl (.mem ⟨some (.reg .rdi), some ⟨.rcx, .W32⟩, .int64 8⟩) (.imm8 (.int64 1))))
        : Directive) := rfl

private theorem shiftN_next_1 :
    Host.addrOf 1 + Int64.ofNat (Host.layout.instrSize 1) = Host.addrOf 2 := by
  simp only [Image.host_addrOf]; decide +kernel

theorem shl1Mem_first_step : Eventually step1C shl1Post startShl1 := by
  refine .step _ shl1Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwShiftN_prog_1 rfl]
  have ha : kA 1 startShl1.data.regs .rdi (some ⟨.rcx, .W32⟩) (.int64 8) = 0x600000#64 := by
    decide +kernel
  have hl : Mem.loadBytes startShl1.data.dmem
      (kA 1 startShl1.data.regs .rdi (some ⟨.rcx, .W32⟩) (.int64 8)) Width.W16.bytes =
      some [1, 0] := by
    rw [ha]; rep_mem_eval [startShl1, rmwMem4]
  have hc : (ShiftCountExpr.imm8 (.int64 1)).interpMasked startShl1.data
      ⟨Host.addrOf 1, nxt 1⟩ .W16 = 1 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [hc, show ((1 : Nat) == 0) = false from rfl, show ((1 : Nat) == 1) = true from rfl,
    show 1 < Width.W16.bits by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intro af
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, shiftN_next_1⟩, ?_, ?_⟩
  · show Mem.loadBytes (Mem.storeInt startShl1.data.dmem
      (kA 1 startShl1.data.regs .rdi (some ⟨.rcx, .W32⟩) (.int64 8)) _ _) 0x600000 4 = _
    rw [ha]; rep_mem_eval [startShl1, rmwMem4]
  · show Canonical (nxt 1).toBitVec
    rw [nxt, shiftN_next_1]
    simp only [Image.host_addrOf]; decide +kernel
  · exact (by decide +kernel : Canonical (startShl1.data.regs.get64 .rsp))

theorem headline_ext_shl1Mem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startShl1 σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ shl1Post s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ : ∃ σ, R Enc.enc (fun _ => {}) startShl1 σ :=
    rTotal Enc.enc (fun _ => {}) _ hne rmwShiftN_encodable
      (rmwShiftNImage.codeConsistent rmwShiftN_wf _)
      (fun a ha => by
        have h := range_of_mem_At (by decide) ha
        simp at h
        exact canonical_of_lt (by omega))
      (by simp only [startShl1, Image.host_addrOf]; decide +kernel) (rmwShiftNMem_codeDisjoint _)
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) startShl1 σ _ rmwShiftNHost_progIn rmwShiftN_encodable hR
      shl1Mem_first_step
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

end

end KrakenRefinement.Ext
