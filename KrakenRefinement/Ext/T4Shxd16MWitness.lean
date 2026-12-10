import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T4Shxd16M
import KrakenRefinement.Ext.RepWitness

/-!
# Stage T4 (round 3, `S_t4Shxd16M`): non-vacuity of `headline_ext` through every cell

`t4Shxd16MHost` lays out `t4Shxd16MProg` (`Ext/T4Shxd16M.lean`) at 0x401000 with the bytes the
encoder emits under the default hint (`t4Shxd16MImage_check`, by kernel evaluation; GNU `as --64`
emits the same 25 bytes for these four lines):

```
0x401000  66 0f a4 0e 04        shld word [rsi], cx, 4
0x401005  66 0f a5 56 02        shld word [rsi + 2], dx, cl
0x40100a  66 42 0f ad 5c 46 02  shrd word [rsi + r8*2 + 2], bx, cl
0x401011  66 44 0f ac 56 06 14  shrd word [rsi + 6], r10w, 20
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`t4Shxd16MProg_progIn`), `Encodable`,
`R` for the start state (`rTotal`, with the eight data bytes `34 12 78 56 bc 9a f0 de` at
0x600000), and a Kraken run through all four directives whose steps are not `False`:
`t4Shxd16M_run` from `startT4xm` (cx = 0xA021, so cl = 0x21 and the masked count is 1; dx =
0xBEEF, bx = 0xCAFE, rsi = 0x600000, r8 = 1, r10w = 0x7777) stores 0x234A at 0x600000, 0xACF1 at
0x600002, 0x4D5E at 0x600004, and then (count 20 > 16) some word at 0x600006, for every choice of
the undefined flags and of the undefined word. The values were computed independently (Python,
from the SDM definitions). `headline_ext_t4Shxd16M_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.T4

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `t4Shxd16MProg` under the default hint. -/
def t4Shxd16MBytes : List (List Nat) :=
  [[0x66, 0x0F, 0xA4, 0x0E, 0x04], [0x66, 0x0F, 0xA5, 0x56, 0x02],
   [0x66, 0x42, 0x0F, 0xAD, 0x5C, 0x46, 0x02], [0x66, 0x44, 0x0F, 0xAC, 0x56, 0x06, 0x14]]

/-- `t4Shxd16MProg` at 0x401000, no GOT. -/
def t4Shxd16MImage : Image := ⟨0x401000, t4Shxd16MProg, t4Shxd16MBytes, []⟩

theorem t4Shxd16M_wf : t4Shxd16MImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem t4Shxd16MImage_check : t4Shxd16MImage.check = true := by decide +kernel

/-- The `Host` of `t4Shxd16MProg`. -/
@[instance_reducible] def t4Shxd16MHost : Host := t4Shxd16MImage.host t4Shxd16M_wf

/-- The data memory of `startT4xm`: `34 12 78 56 bc 9a f0 de` at 0x600000. -/
def t4xmMem0 : DataMem :=
  ([0x34, 0x12, 0x78, 0x56, 0xBC, 0x9A, 0xF0, 0xDE] : List UInt8).At (0x600000 : BitVec 64)

/-- After directive 0: 0x234A at 0x600000. -/
def t4xmMem1 : DataMem := Mem.storeInt t4xmMem0 0x600000 2 (0x234A#16).toInt

/-- After directive 1: 0xACF1 at 0x600002. -/
def t4xmMem2 : DataMem := Mem.storeInt t4xmMem1 0x600002 2 (0xACF1#16).toInt

/-- After directive 2: 0x4D5E at 0x600004. -/
def t4xmMem3 : DataMem := Mem.storeInt t4xmMem2 0x600004 2 (0x4D5E#16).toInt

/-- The data memory before directive `k` (`k ≤ 3`). -/
def t4xmMem : Nat → DataMem
  | 0 => t4xmMem0
  | 1 => t4xmMem1
  | 2 => t4xmMem2
  | _ => t4xmMem3

/-- The registers of the run (no directive writes a register). -/
def t4xmRegs : Reg64s :=
  { rcx := 0xCCCCCCCCCCCCA021, rdx := 0xDDDDDDDDDDDDBEEF, rbx := 0xBBBBBBBBBBBBCAFE,
    rsi := 0x600000, r8 := 1, r10 := 0xAAAAAAAAAAAA7777 }

section
attribute [local instance] t4Shxd16MHost

theorem t4Shxd16M_encodable : Encodable Enc.enc (fun _ => {}) :=
  t4Shxd16MImage.encodable t4Shxd16M_wf t4Shxd16MImage_check

theorem t4Shxd16MHost_progIn : ProgIn S_ext Host.prog := t4Shxd16MProg_progIn

private theorem t4xm_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.shld (.mem (mRsi 0)) (.low .rcx .W16)
      (.imm8 (.int64 4)))) : Directive) := rfl

private theorem t4xm_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W16 (.shld (.mem (mRsi 2)) (.low .rdx .W16)
      .cl)) : Directive) := rfl

private theorem t4xm_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W16 (.shrd (.mem (mRsiR8 .W16 2))
      (.low .rbx .W16) .cl)) : Directive) := rfl

private theorem t4xm_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W16 (.shrd (.mem (mRsi 6)) (.low .r10 .W16)
      (.imm8 (.int64 20)))) : Directive) := rfl

private theorem t4xm_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem t4xm_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startT4xm : MachineState := ⟨{ regs := t4xmRegs, dmem := t4xmMem0 }, Host.addrOf 0⟩

/-- Before directive `k` (`k ≤ 3`): the registers `t4xmRegs`, the data memory `t4xmMem k`. -/
def t4xmAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = t4xmRegs ∧ s.data.dmem = t4xmMem k ∧ s.pc = Host.addrOf k

/-- After directive 3 (count 20, word undefined): `t4xmMem3` with some word stored at
0x600006, the registers unchanged, at directive 4. -/
def t4xmPost (s : MachineState) : Prop :=
  s.data.regs = t4xmRegs ∧ (∃ x : Int, s.data.dmem = Mem.storeInt t4xmMem3 0x600006 2 x) ∧
    s.pc = Host.addrOf 4

/-- Kernel evaluation of a load from the run's data memories (as `rep_mem_eval`). -/
local macro "mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [t4xmMem, t4xmMem0, t4xmMem1, t4xmMem2, t4xmMem3,
    Mem.loadBytes, Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide +kernel))

private theorem t4xm_addr0 : kA 0 t4xmRegs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel
private theorem t4xm_addr1 : kA 1 t4xmRegs .rsi none (.int64 2) = 0x600002#64 := by
  decide +kernel
private theorem t4xm_addr2 :
    kA 2 t4xmRegs .rsi (some ⟨.r8, .W16⟩) (.int64 2) = 0x600004#64 := by
  decide +kernel
private theorem t4xm_addr3 : kA 3 t4xmRegs .rsi none (.int64 6) = 0x600006#64 := by
  decide +kernel

/-- The successor's `pc` and `rsp` are canonical. -/
private theorem t4xm_canon (k : Nat) (hk : k ≤ 3) (s : MachineState)
    (hr : s.data.regs = t4xmRegs) :
    Canonical (nxt k).toBitVec ∧ Canonical (rspOf s.data) := by
  refine ⟨?_, ?_⟩
  · rw [nxt, t4xm_next k hk]; exact t4xm_canonical (k + 1) (by omega)
  · rw [rspOf, hr]; decide +kernel

/-- Directive 0, `shld word [rsi], cx, 4`. -/
theorem t4xm_step_0 : ∀ s, t4xmAt 0 s → step1C s (t4xmAt 1) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 0 s.data.regs .rsi none (.int64 0)) Width.W16.bytes =
      some [0x34, 0x12] := by rw [hr, hm, t4xm_addr0]; mem_eval
  have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked s.data ⟨Host.addrOf 0, nxt 0⟩ .W16 =
      4 := by
    rw [interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp]; decide +kernel
  unfold step1C
  rw [step1_eq_instrEffect t4xm_prog_0 hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro hl ?_
  simp only [hc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Effects.All,
    show ¬ (4 > Width.W16.bits) by decide]
  intro af of
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ?_, t4xm_next 0 (by omega)⟩, t4xm_canon 0 (by omega) s hr⟩
  show Mem.storeInt s.data.dmem (kA 0 s.data.regs .rsi none (.int64 0)) Width.W16.bytes _ =
    t4xmMem1
  rw [hr, hm, t4xm_addr0]
  exact congrArg (Mem.storeInt t4xmMem0 0x600000 2) (by decide +kernel)

/-- Directive 1, `shld word [rsi + 2], dx, cl` (masked count 1). -/
theorem t4xm_step_1 : ∀ s, t4xmAt 1 s → step1C s (t4xmAt 2) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 1 s.data.regs .rsi none (.int64 2)) Width.W16.bytes =
      some [0x78, 0x56] := by rw [hr, hm, t4xm_addr1]; mem_eval
  have hc : ShiftCountExpr.cl.interpMasked s.data ⟨Host.addrOf 1, nxt 1⟩ .W16 = 1 := by
    rw [interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp, hr]; rfl
  unfold step1C
  rw [step1_eq_instrEffect t4xm_prog_1 hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro hl ?_
  simp only [hc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Effects.All,
    show ¬ (1 > Width.W16.bits) by decide]
  intro af
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ?_, t4xm_next 1 (by omega)⟩, t4xm_canon 1 (by omega) s hr⟩
  show Mem.storeInt s.data.dmem (kA 1 s.data.regs .rsi none (.int64 2)) Width.W16.bytes _ =
    t4xmMem2
  rw [hr, hm, t4xm_addr1]
  exact congrArg (Mem.storeInt t4xmMem1 0x600002 2) (by decide +kernel)

/-- Directive 2, `shrd word [rsi + r8*2 + 2], bx, cl` (masked count 1). -/
theorem t4xm_step_2 : ∀ s, t4xmAt 2 s → step1C s (t4xmAt 3) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 2 s.data.regs .rsi (some ⟨.r8, .W16⟩) (.int64 2))
      Width.W16.bytes = some [0xBC, 0x9A] := by rw [hr, hm, t4xm_addr2]; mem_eval
  have hc : ShiftCountExpr.cl.interpMasked s.data ⟨Host.addrOf 2, nxt 2⟩ .W16 = 1 := by
    rw [interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp, hr]; rfl
  unfold step1C
  rw [step1_eq_instrEffect t4xm_prog_2 hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro hl ?_
  simp only [hc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Effects.All,
    show ¬ (1 > Width.W16.bits) by decide]
  intro af
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ?_, t4xm_next 2 (by omega)⟩, t4xm_canon 2 (by omega) s hr⟩
  show Mem.storeInt s.data.dmem (kA 2 s.data.regs .rsi (some ⟨.r8, .W16⟩) (.int64 2))
    Width.W16.bytes _ = t4xmMem3
  rw [hr, hm, t4xm_addr2]
  exact congrArg (Mem.storeInt t4xmMem2 0x600004 2) (by decide +kernel)

/-- Directive 3, `shrd word [rsi + 6], r10w, 20`: count above 16, every status and word. -/
theorem t4xm_step_3 : ∀ s, t4xmAt 3 s → step1C s t4xmPost := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 3 s.data.regs .rsi none (.int64 6)) Width.W16.bytes =
      some [0xF0, 0xDE] := by rw [hr, hm, t4xm_addr3]; mem_eval
  have hc : (ShiftCountExpr.imm8 (.int64 20)).interpMasked s.data ⟨Host.addrOf 3, nxt 3⟩ .W16 =
      20 := by
    rw [interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp]; decide +kernel
  unfold step1C
  rw [step1_eq_instrEffect t4xm_prog_3 hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp, Reg.interp]
  refine loadW_intro hl ?_
  simp only [hc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    show (20 > Width.W16.bits) by decide, Effects.All]
  intro st v
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ⟨v.toInt, ?_⟩, t4xm_next 3 (by omega)⟩, t4xm_canon 3 (by omega) s hr⟩
  show Mem.storeInt s.data.dmem (kA 3 s.data.regs .rsi none (.int64 6)) Width.W16.bytes _ = _
  rw [hr, hm, t4xm_addr3]
  rfl

/-- Kraken: from `startT4xm`, the four directives reach `t4xmPost`. -/
theorem t4Shxd16M_run : Eventually step1C t4xmPost startT4xm :=
  .step _ _ (t4xm_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (t4xm_step_1 s h) fun s h =>
  .step _ _ (t4xm_step_2 s h) fun s h =>
  .step _ _ (t4xm_step_3 s h) fun _ h =>
  .done _ h

theorem t4Shxd16M_end :
    t4Shxd16MImage.base + (t4Shxd16MImage.exeProg.map (·.size)).sum = 0x401018 := by
  decide +kernel

/-- No code byte is in `t4xmMem0` (0x600000-0x600007). -/
theorem t4xmMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints t4xmMem0 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt t4Shxd16M_wf t4Shxd16M_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startT4xm`. -/
theorem startT4xm_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startT4xm σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t4Shxd16M_encodable
    (t4Shxd16MImage.codeConsistent t4Shxd16M_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (t4xm_canonical 0 (by omega)) (t4xmMem_codeDisjoint _)

end

/-- `headline_ext` on `t4Shxd16MHost` from `startT4xm`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 4 whose memory is `t4xmMem3` (the three defined
results stored) with some word at 0x600006. -/
theorem headline_ext_t4Shxd16M_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t4Shxd16MHost
    ∃ σ, R Enc.enc (fun _ => {}) startT4xm σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t4xmPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t4Shxd16MHost
  obtain ⟨σ, hR⟩ := startT4xm_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT4xm σ _ t4Shxd16MHost_progIn t4Shxd16M_encodable
      hR t4Shxd16M_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT4xm σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.2.2 (by decide +kernel)

end KrakenRefinement.Ext
