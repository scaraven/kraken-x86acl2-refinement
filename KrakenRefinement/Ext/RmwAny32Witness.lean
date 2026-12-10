import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwAny32
import KrakenRefinement.Ext.RmwAnyWitness

/-!
# Stage T5 pass 2 (`RmwAny32`): non-vacuity of `headline_ext` through the read-modify-write
forms at address size 32

`rmwAny32WHost` lays out `rmwAny32WProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwAny32WImage_check`, by kernel evaluation; the same bytes as GNU `as`), one
directive of each of the six families of `S_rmwAny32`:

```
0x401000  67 01 43 f0                    add dword [ebx - 0x10], eax     (base, upper half dropped)
0x401004  67 83 14 25 00 00 60 00 05     adc dword [0x600000], 5         (absolute)
0x40100d  67 f7 1c cd 10 00 00 00        neg dword [ecx*8 + 0x10]        (index only, wraps)
0x401015  67 c1 64 7e 04 03              shl dword [esi + edi*2 + 4], 3  (base and index)
0x40101b  67 42 c0 04 ad f8 ff ff ff 03  rol byte [r13d*4 - 8], 3        (index only, REX.X)
0x401025  67 0f a4 03 04                 shld dword [ebx], eax, 4        (base only)
```

Every operand addresses 0x600000 after the truncation to 32 bits. From `w32Start r k` (directive
`k`, the registers `r`, the four data bytes `01 00 00 00` of `rmwMem4` at 0x600000, the flags
clear) `w32_step_k` is one Kraken step of directive `k` that stores its result there and reaches
directive `k + 1` (`w32Post`): 1 + 5 = 6, 1 + 5 + CF = 6, -1, 1 << 3 = 8, `rol 1, 3` = 8,
`shld 1, 0, 4` = 0x10, for every choice of the undefined flags. Every premise of `headline_ext`
holds (`rmwAny32WHost_progIn` from the classifier, `rmwAny32W_encodable`, `R` by `rTotal`), and
`headline_ext_rmwAny32_witness_k` applies it to each run.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- One directive of each family of `S_rmwAny32`. -/
def rmwAny32WProg : Program :=
  [.instr (.regular .W32 .W32 (.add (.mem ⟨some (.reg .rbx), none, .int64 (-0x10)⟩)
     (.reg (.low .rax .W32)))),
   .instr (.regular .W32 .W32 (.adc (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 5)))),
   .instr (.regular .W32 .W32 (.neg (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W32 .W32 (.shl (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W16⟩, .int64 4⟩)
     (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W8 (.rol (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩)
     (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W32 (.shld (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.low .rax .W32)
     (.imm8 (.int64 4))))]

theorem rmwAny32WProg_classified : allInstrs Sim.Rmw.Classify.rmwAny32B rmwAny32WProg = true := by
  decide +kernel

/-- The bytes of each directive of `rmwAny32WProg` under the default hint (GNU `as` output). -/
def rmwAny32WBytes : List (List Nat) :=
  [[0x67, 0x01, 0x43, 0xF0], [0x67, 0x83, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00, 0x05],
   [0x67, 0xF7, 0x1C, 0xCD, 0x10, 0x00, 0x00, 0x00], [0x67, 0xC1, 0x64, 0x7E, 0x04, 0x03],
   [0x67, 0x42, 0xC0, 0x04, 0xAD, 0xF8, 0xFF, 0xFF, 0xFF, 0x03],
   [0x67, 0x0F, 0xA4, 0x03, 0x04]]

/-- `rmwAny32WProg` at 0x401000, no GOT. -/
def rmwAny32WImage : Image := ⟨0x401000, rmwAny32WProg, rmwAny32WBytes, []⟩

theorem rmwAny32W_wf : rmwAny32WImage.WF := by decide +kernel

theorem rmwAny32WImage_check : rmwAny32WImage.check = true := by decide +kernel

/-- The `Host` of `rmwAny32WProg`. -/
@[instance_reducible] def rmwAny32WHost : Host := rmwAny32WImage.host rmwAny32W_wf

section
attribute [local instance] rmwAny32WHost

theorem rmwAny32W_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwAny32WImage.encodable rmwAny32W_wf rmwAny32WImage_check

theorem rmwAny32WHost_progIn : ProgIn S_ext Host.prog :=
  progIn_ext_of_rmwAny32 rmwAny32WProg_classified

private theorem w32_next (k : Nat) (hk : k < 6) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel
  | _ + 6, h => exact absurd h (by omega)

private theorem w32_canonical (k : Nat) (hk : k ≤ 6) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel
  | _ + 7, h => exact absurd h (by omega)

/-- Kraken's start state at directive `k`: the registers `r`, `01 00 00 00` at 0x600000, the
flags clear. -/
def w32Start (r : Reg64s) (k : Nat) : MachineState :=
  ⟨{ regs := r, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf k⟩

/-- The four bytes `v` at 0x600000, at directive `k`. -/
def w32Post (k : Nat) (v : List UInt8) (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some v ∧ s.pc = Host.addrOf k

private theorem w32_load4 {A : BitVec 64} (hA : A = 0x600000#64) :
    Mem.loadBytes rmwMem4 A Width.W32.bytes = some [1, 0, 0, 0] := by
  subst hA; rep_mem_eval [rmwMem4]

private theorem w32_load1 {A : BitVec 64} (hA : A = 0x600000#64) :
    Mem.loadBytes rmwMem4 A Width.W8.bytes = some [1] := by
  subst hA; rep_mem_eval [rmwMem4]

private theorem w32_store {A : BitVec 64} (hA : A = 0x600000#64) {n : Nat} {v : Int}
    {bs : List UInt8} (h : Mem.loadBytes (Mem.storeInt rmwMem4 0x600000#64 n v) 0x600000 4 = some
        bs) :
    Mem.loadBytes (Mem.storeInt rmwMem4 A n v) 0x600000 4 = some bs := hA ▸ h

private theorem w32_prog_0 : Host.prog[0]? = some (.instr (.regular .W32 .W32
    (.add (.mem ⟨some (.reg .rbx), none, .int64 (-0x10)⟩) (.reg (.low .rax
        .W32)))) : Directive) := rfl

/-- `add dword [ebx - 0x10], eax` with rbx = 0xffffffff00600010 (the upper half dropped: the
32-bit sum is 0x600000) and eax = 5 stores 6. -/
theorem w32_step_0 : Eventually step1C (w32Post 1 [6, 0, 0, 0]) (w32Start { rax := 5, rbx :=
    0xFFFFFFFF00600010 } 0) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_0 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro (w32_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w32_load4 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 0 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 0).toBitVec
    rw [nxt, w32_next 0 (by omega)]
    exact w32_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start { rax := 5, rbx := 0xFFFFFFFF00600010 }
      0).data.regs.get64 .rsp))

private theorem w32_prog_1 : Host.prog[1]? = some (.instr (.regular .W32 .W32
    (.adc (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 5)))) : Directive) := rfl

/-- `adc dword [0x600000], 5` (absolute, address size 32) with CF clear stores 6. -/
theorem w32_step_1 : Eventually step1C (w32Post 2 [6, 0, 0, 0]) (w32Start {} 1) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_1 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro (w32_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w32_load4 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 1 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 1).toBitVec
    rw [nxt, w32_next 1 (by omega)]
    exact w32_canonical 2 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start {} 1).data.regs.get64 .rsp))

private theorem w32_prog_2 : Host.prog[2]? = some (.instr (.regular .W32 .W32
    (.neg (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))) : Directive) := rfl

/-- `neg dword [ecx*8 + 0x10]` (index only) with rcx = 0x1000bfffe (the 64-bit sum is
0x800600000, the 32-bit one 0x600000) stores -1. -/
theorem w32_step_2 : Eventually step1C (w32Post 3 [0xFF, 0xFF, 0xFF, 0xFF]) (w32Start { rcx :=
    0x1000BFFFE }
    2) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_2 rfl]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w32_load4 (by decide +kernel)) ?_
  simp only [MachineData.set]
  refine storeW_intro (w32_load4 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 2 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 2).toBitVec
    rw [nxt, w32_next 2 (by omega)]
    exact w32_canonical 3 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start { rcx := 0x1000BFFFE } 2).data.regs.get64 .rsp))

private theorem w32_prog_3 : Host.prog[3]? = some (.instr (.regular .W32 .W32
    (.shl (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W16⟩, .int64 4⟩) (.imm8 (.int64
        3)))) : Directive) := rfl

/-- `shl dword [esi + edi*2 + 4], 3` (base and index, 0x600000) stores 8. -/
theorem w32_step_3 : Eventually step1C (w32Post 4 [8, 0, 0, 0]) (w32Start { rsi := 0x5FFFF0, rdi :=
    6 } 3) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_3 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 3)).interpMasked (w32Start { rsi := 0x5FFFF0, rdi := 6 }
      3).data
      ⟨Host.addrOf 3, nxt 3⟩ .W32 = 3 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w32_load4 (by decide +kernel)) ?_
  simp only [hc, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show 3 < Width.W32.bits by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w32_load4 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 3 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 3).toBitVec
    rw [nxt, w32_next 3 (by omega)]
    exact w32_canonical 4 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start { rsi := 0x5FFFF0, rdi := 6 }
      3).data.regs.get64 .rsp))

private theorem w32_prog_4 : Host.prog[4]? = some (.instr (.regular .W32 .W8
    (.rol (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩) (.imm8 (.int64 3)))) : Directive) := rfl

/-- `rol byte [r13d*4 - 8], 3` (index only, REX.X, 0x600000) stores 8. -/
theorem w32_step_4 : Eventually step1C (w32Post 5 [8, 0, 0, 0]) (w32Start { r13 := 0x180002 }
    4) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_4 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 3)).interpMasked (w32Start { r13 := 0x180002 } 4).data
      ⟨Host.addrOf 4, nxt 4⟩ .W8 = 3 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro (w32_load1 (by decide +kernel)) ?_
  simp only [hc, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w32_load1 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 4 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 4).toBitVec
    rw [nxt, w32_next 4 (by omega)]
    exact w32_canonical 5 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start { r13 := 0x180002 } 4).data.regs.get64 .rsp))

private theorem w32_prog_5 : Host.prog[5]? = some (.instr (.regular .W32 .W32
    (.shld (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.low .rax .W32) (.imm8 (.int64 4)))) :
        Directive) := rfl

/-- `shld dword [ebx], eax, 4` (base only, mod 00, 0x600000) with eax = 0 stores 0x10. -/
theorem w32_step_5 : Eventually step1C (w32Post 6 [0x10, 0, 0, 0]) (w32Start { rbx := 0x600000 }
    5) := by
  refine .step _ _ ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect w32_prog_5 rfl]
  have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked (w32Start { rbx := 0x600000 } 5).data
      ⟨Host.addrOf 5, nxt 5⟩ .W32 = 4 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro (w32_load4 (by decide +kernel)) ?_
  simp only [hc, show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
    show ¬ (4 > Width.W32.bits) by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intros
  simp only [MachineData.set]
  refine storeW_intro (w32_load4 (by decide +kernel)) ?_
  refine ⟨⟨w32_store (by decide +kernel) (by rep_mem_eval [rmwMem4]), w32_next 5 (by omega)⟩, ?_,
      ?_⟩
  · show Canonical (nxt 5).toBitVec
    rw [nxt, w32_next 5 (by omega)]
    exact w32_canonical 6 (by omega)
  · exact (by decide +kernel : Canonical ((w32Start { rbx := 0x600000 } 5).data.regs.get64 .rsp))

theorem rmwAny32W_end : rmwAny32WImage.base + (rmwAny32WImage.exeProg.map
    (·.size)).sum = 0x40102a := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwAny32WMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwAny32W_wf rmwAny32W_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `headline_ext` on `rmwAny32WHost` from `w32Start r k` (`k ≤ 5`): a model run from a state
`R`-related to it, to a state `R`-related to a Kraken state satisfying `P`. -/
theorem rmwAny32W_headline [SailChoice] (hne : Nonempty SailChoice.src.α) (r : Reg64s) (k : Nat)
    (hk : k ≤ 5) (P : MachineState → Prop) (h : Eventually step1C P (w32Start r k)) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start r k) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ P s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨σ, hR⟩ : ∃ σ, R Enc.enc (fun _ => {}) (w32Start r k) σ :=
    rTotal Enc.enc (fun _ => {}) _ hne rmwAny32W_encodable
      (rmwAny32WImage.codeConsistent rmwAny32W_wf _)
      (fun a ha => by
        have h := range_of_mem_At (by decide) ha
        simp at h
        exact canonical_of_lt (by omega))
      (w32_canonical k (by omega)) (rmwAny32WMem_codeDisjoint _)
  obtain ⟨n, σ', s', hrun, hpost, hR', -⟩ :=
    headline_ext (hints := fun _ => {}) _ σ _ rmwAny32WHost_progIn rmwAny32W_encodable hR h
  exact ⟨σ, hR, n, σ', s', hrun, hpost, hR'⟩

theorem headline_ext_rmwAny32_witness_0 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start { rax := 5, rbx := 0xFFFFFFFF00600010 } 0) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 1 [6, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAny32W_headline hne _ 0 (by omega) _ w32_step_0

theorem headline_ext_rmwAny32_witness_1 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start {} 1) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 2 [6, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAny32W_headline hne _ 1 (by omega) _ w32_step_1

theorem headline_ext_rmwAny32_witness_2 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start { rcx := 0x1000BFFFE } 2) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 3 [0xFF, 0xFF, 0xFF, 0xFF] s' ∧ R Enc.enc (fun _ =>
          {})
          s' σ' :=
  rmwAny32W_headline hne _ 2 (by omega) _ w32_step_2

theorem headline_ext_rmwAny32_witness_3 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start { rsi := 0x5FFFF0, rdi := 6 } 3) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 4 [8, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAny32W_headline hne _ 3 (by omega) _ w32_step_3

theorem headline_ext_rmwAny32_witness_4 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start { r13 := 0x180002 } 4) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 5 [8, 0, 0, 0] s' ∧ R Enc.enc (fun _ => {}) s' σ' :=
  rmwAny32W_headline hne _ 4 (by omega) _ w32_step_4

theorem headline_ext_rmwAny32_witness_5 [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) (w32Start { rbx := 0x600000 } 5) σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧ w32Post 6 [0x10, 0, 0, 0] s' ∧ R Enc.enc (fun _ =>
          {}) s' σ' :=
  rmwAny32W_headline hne _ 5 (by omega) _ w32_step_5

end

end KrakenRefinement.Ext
