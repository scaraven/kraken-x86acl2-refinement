import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwAny
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage T5 (`RmwAny`): non-vacuity of `headline_ext` through the read-modify-write forms at the
new operands

`rmwAnyWHost` lays out `rmwAnyWProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwAnyWImage_check`, by kernel evaluation; the same bytes as GNU `as`), one
directive of each of the six families of `S_rmwAny`, each at an operand S4/S4b did not cover:

```
0x401000  01 05 fa ef 1f 00           add dword [rip + 0x1feffa], eax   (rip-relative)
0x401006  83 14 25 00 00 60 00 05     adc dword [0x600000], 5           (absolute)
0x40100e  f7 1c cd 10 00 00 00        neg dword [rcx*8 + 0x10]          (index only)
0x401015  c1 25 e4 ef 1f 00 03        shl dword [rip + 0x1fefe4], 3     (rip-relative, imm8 after)
0x40101c  42 c0 04 ad f8 ff ff ff 03  rol byte [r13*4 - 8], 3           (index only, REX.X)
0x401025  0f a4 05 d3 ef 1f 00 04     shld dword [rip + 0x1fefd3], eax, 4 (rip-relative, imm8)
```

Every operand addresses 0x600000; the rip-relative ones count from the end of their instruction,
after the immediate byte where there is one (0x401006, 0x40101c, 0x40102d). From `wStart r k`
(directive `k`, the registers `r`, the four data bytes `01 00 00 00` of `rmwMem4` at 0x600000,
the flags clear) `w_step_k` is one Kraken step of directive `k` that stores its result there and
reaches directive `k + 1` (`wPost`): 1 + 5 = 6, 1 + 5 + CF = 6, -1, 1 << 3 = 8, `rol 1, 3` = 8,
`shld 1, 0, 4` = 0x10, for every choice of the undefined flags. Every premise of `headline_ext`
holds (`rmwAnyWHost_progIn` from the classifier, `rmwAnyW_encodable`, `R` by `rTotal`), and
`headline_ext_rmwAny_witness_k` applies it to each run.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- One directive of each family of `S_rmwAny`, each at an operand S4 did not cover. -/
def rmwAnyWProg : Program :=
  [.instr (.regular .W64 .W32 (.add (.mem ⟨some .rip, none, .int64 0x1FEFFA⟩)
     (.reg (.low .rax .W32)))),
   .instr (.regular .W64 .W32 (.adc (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 5)))),
   .instr (.regular .W64 .W32 (.neg (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W64 .W32 (.shl (.mem ⟨some .rip, none, .int64 0x1FEFE4⟩)
     (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W8 (.rol (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩)
     (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.shld (.mem ⟨some .rip, none, .int64 0x1FEFD3⟩) (.low .rax .W32)
     (.imm8 (.int64 4))))]

theorem rmwAnyWProg_classified : allInstrs Sim.Rmw.Classify.rmwAnyB rmwAnyWProg = true := by
  decide +kernel

/-- The bytes of each directive of `rmwAnyWProg` under the default hint (GNU `as` output). -/
def rmwAnyWBytes : List (List Nat) :=
  [[0x01, 0x05, 0xFA, 0xEF, 0x1F, 0x00], [0x83, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00, 0x05],
   [0xF7, 0x1C, 0xCD, 0x10, 0x00, 0x00, 0x00], [0xC1, 0x25, 0xE4, 0xEF, 0x1F, 0x00, 0x03],
   [0x42, 0xC0, 0x04, 0xAD, 0xF8, 0xFF, 0xFF, 0xFF, 0x03],
   [0x0F, 0xA4, 0x05, 0xD3, 0xEF, 0x1F, 0x00, 0x04]]

/-- `rmwAnyWProg` at 0x401000, no GOT. -/
def rmwAnyWImage : Image := ⟨0x401000, rmwAnyWProg, rmwAnyWBytes, []⟩

theorem rmwAnyW_wf : rmwAnyWImage.WF := by decide +kernel

theorem rmwAnyWImage_check : rmwAnyWImage.check = true := by decide +kernel

/-- The `Host` of `rmwAnyWProg`. -/
@[instance_reducible] def rmwAnyWHost : Host := rmwAnyWImage.host rmwAnyW_wf

section
attribute [local instance] rmwAnyWHost

theorem rmwAnyW_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwAnyWImage.encodable rmwAnyW_wf rmwAnyWImage_check

theorem rmwAnyWHost_progIn : ProgIn S_ext Host.prog :=
  progIn_ext_of_rmwAny rmwAnyWProg_classified

private theorem w_next (k : Nat) (hk : k < 6) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel
  | _ + 6, h => exact absurd h (by omega)

private theorem w_canonical (k : Nat) (hk : k ≤ 6) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel
  | _ + 7, h => exact absurd h (by omega)

/-- Kraken's start state at directive `k`: the registers `r`, `01 00 00 00` at 0x600000, the
flags clear. -/
def wStart (r : Reg64s) (k : Nat) : MachineState :=
  ⟨{ regs := r, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf k⟩

/-- The four bytes `v` at 0x600000, at directive `k`. -/
def wPost (k : Nat) (v : List UInt8) (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some v ∧ s.pc = Host.addrOf k

private theorem w_load4 {A : BitVec 64} (hA : A = 0x600000#64) :
    Mem.loadBytes rmwMem4 A Width.W32.bytes = some [1, 0, 0, 0] := by
  subst hA; rep_mem_eval [rmwMem4]

private theorem w_load1 {A : BitVec 64} (hA : A = 0x600000#64) :
    Mem.loadBytes rmwMem4 A Width.W8.bytes = some [1] := by
  subst hA; rep_mem_eval [rmwMem4]

private theorem w_store {A : BitVec 64} (hA : A = 0x600000#64) {n : Nat} {v : Int}
    {bs : List UInt8} (h : Mem.loadBytes (Mem.storeInt rmwMem4 0x600000#64 n v) 0x600000 4 = some
        bs) :
    Mem.loadBytes (Mem.storeInt rmwMem4 A n v) 0x600000 4 = some bs := hA ▸ h

private theorem w_prog_0 : Host.prog[0]? = some (.instr (.regular .W64 .W32
    (.add (.mem ⟨some .rip, none, .int64 0x1FEFFA⟩) (.reg (.low .rax .W32)))) : Directive) := rfl

/-- `add dword [rip + 0x1feffa], eax` (rip-relative, 0x600000) with eax = 5 stores 6. -/
theorem w_step_0 : Eventually step1C (wPost 1 [6, 0, 0, 0]) (wStart { rax := 5 } 0) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_0 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro (w_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w_load4 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 0 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 0).toBitVec
    rw [nxt, w_next 0 (by omega)]
    exact w_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical ((wStart { rax := 5 } 0).data.regs.get64 .rsp))

private theorem w_prog_1 : Host.prog[1]? = some (.instr (.regular .W64 .W32
    (.adc (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 5)))) : Directive) := rfl

/-- `adc dword [0x600000], 5` (absolute) with CF clear stores 6. -/
theorem w_step_1 : Eventually step1C (wPost 2 [6, 0, 0, 0]) (wStart {} 1) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_1 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro (w_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w_load4 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 1 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 1).toBitVec
    rw [nxt, w_next 1 (by omega)]
    exact w_canonical 2 (by omega)
  · exact (by decide +kernel : Canonical ((wStart {} 1).data.regs.get64 .rsp))

private theorem w_prog_2 : Host.prog[2]? = some (.instr (.regular .W64 .W32
    (.neg (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))) : Directive) := rfl

/-- `neg dword [rcx*8 + 0x10]` (index only, 0x600000) stores -1. -/
theorem w_step_2 : Eventually step1C (wPost 3 [0xFF, 0xFF, 0xFF, 0xFF]) (wStart { rcx := 0xBFFFE }
    2) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_2 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w_load4 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 2 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 2).toBitVec
    rw [nxt, w_next 2 (by omega)]
    exact w_canonical 3 (by omega)
  · exact (by decide +kernel : Canonical ((wStart { rcx := 0xBFFFE } 2).data.regs.get64 .rsp))

private theorem w_prog_3 : Host.prog[3]? = some (.instr (.regular .W64 .W32
    (.shl (.mem ⟨some .rip, none, .int64 0x1FEFE4⟩) (.imm8 (.int64 3)))) : Directive) := rfl

/-- `shl dword [rip + 0x1fefe4], 3` (rip-relative with an immediate after the displacement,
0x600000) stores 8. -/
theorem w_step_3 : Eventually step1C (wPost 4 [8, 0, 0, 0]) (wStart {} 3) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_3 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 3)).interpMasked (wStart {} 3).data
      ⟨Host.addrOf 3, nxt 3⟩ .W32 = 3 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w_load4 (by decide +kernel)) ?_
  simp only [hc, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show 3 < Width.W32.bits by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w_load4 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 3 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 3).toBitVec
    rw [nxt, w_next 3 (by omega)]
    exact w_canonical 4 (by omega)
  · exact (by decide +kernel : Canonical ((wStart {} 3).data.regs.get64 .rsp))

private theorem w_prog_4 : Host.prog[4]? = some (.instr (.regular .W64 .W8
    (.rol (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩) (.imm8 (.int64 3)))) : Directive) := rfl

/-- `rol byte [r13*4 - 8], 3` (index only, 0x600000) stores 8. -/
theorem w_step_4 : Eventually step1C (wPost 5 [8, 0, 0, 0]) (wStart { r13 := 0x180002 } 4) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_4 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 3)).interpMasked (wStart { r13 := 0x180002 } 4).data
      ⟨Host.addrOf 4, nxt 4⟩ .W8 = 3 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w_load1 (by decide +kernel)) ?_
  simp only [hc, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w_load1 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 4 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 4).toBitVec
    rw [nxt, w_next 4 (by omega)]
    exact w_canonical 5 (by omega)
  · exact (by decide +kernel : Canonical ((wStart { r13 := 0x180002 } 4).data.regs.get64 .rsp))

private theorem w_prog_5 : Host.prog[5]? = some (.instr (.regular .W64 .W32
    (.shld (.mem ⟨some .rip, none, .int64 0x1FEFD3⟩) (.low .rax .W32) (.imm8 (.int64 4)))) :
        Directive) := rfl

/-- `shld dword [rip + 0x1fefd3], eax, 4` (rip-relative with an immediate, 0x600000) with eax = 0
stores 0x10. -/
theorem w_step_5 : Eventually step1C (wPost 6 [0x10, 0, 0, 0]) (wStart {} 5) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w_prog_5 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked (wStart {} 5).data
      ⟨Host.addrOf 5, nxt 5⟩ .W32 = 4 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro (w_load4 (by decide +kernel)) ?_
  simp only [hc, show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
    show ¬ (4 > Width.W32.bits) by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w_load4 (by decide +kernel)) ?_
  refine ⟨⟨w_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w_next 5 (by omega)⟩, ?_, ?_⟩
  · show Canonical (nxt 5).toBitVec
    rw [nxt, w_next 5 (by omega)]
    exact w_canonical 6 (by omega)
  · exact (by decide +kernel : Canonical ((wStart {} 5).data.regs.get64 .rsp))

theorem rmwAnyW_end : rmwAnyWImage.base + (rmwAnyWImage.exeProg.map (·.size)).sum = 0x40102d := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwAnyWMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwAnyW_wf rmwAnyW_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `headline_ext` on `rmwAnyWHost` from `wStart r k` (`k ≤ 5`): a model run from a state
`R`-related to it, to a state `R`-related to a Kraken state satisfying `P`. -/
theorem rmwAnyW_headline [SailChoice] (hne : Nonempty SailChoice.src.α) (r : Reg64s) (k : Nat)
    (hk : k ≤ 5) (P : MachineState → Prop) (h : Eventually step1C P (wStart r k)) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart r k) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ P s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ : ∃ σ, R Enc.enc (fun _ => {}) (wStart r k) σ :=
    rTotal Enc.enc (fun _ => {}) _ hne rmwAnyW_encodable
      (rmwAnyWImage.codeConsistent rmwAnyW_wf _)
      (fun a ha => by
        have h := range_of_mem_At (by decide) ha
        simp at h
        exact canonical_of_lt (by omega))
      (w_canonical k (by omega)) (rmwAnyWMem_codeDisjoint _)
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) _ σ _ rmwAnyWHost_progIn rmwAnyW_encodable hR h
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

theorem headline_ext_rmwAny_witness_0 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart { rax := 5 } 0) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 1 [6, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAnyW_headline hne _ 0 (by omega) _ w_step_0

theorem headline_ext_rmwAny_witness_1 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart {} 1) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 2 [6, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAnyW_headline hne _ 1 (by omega) _ w_step_1

theorem headline_ext_rmwAny_witness_2 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart { rcx := 0xBFFFE } 2) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 3 [0xFF, 0xFF, 0xFF, 0xFF] s' ∧ R Enc.enc (fun _ => {})
          s' σ' :=
  rmwAnyW_headline hne _ 2 (by omega) _ w_step_2

theorem headline_ext_rmwAny_witness_3 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart {} 3) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 4 [8, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAnyW_headline hne _ 3 (by omega) _ w_step_3

theorem headline_ext_rmwAny_witness_4 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart { r13 := 0x180002 } 4) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 5 [8, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAnyW_headline hne _ 4 (by omega) _ w_step_4

theorem headline_ext_rmwAny_witness_5 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (wStart {} 5) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ wPost 6 [0x10, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAnyW_headline hne _ 5 (by omega) _ w_step_5

end

end KrakenRefinement.Ext
