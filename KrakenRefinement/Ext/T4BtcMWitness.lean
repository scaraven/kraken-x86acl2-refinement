import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T4BtcM
import KrakenRefinement.Ext.RepWitness

/-!
# Stage T4 (round 3, `S_t4BtcM`): non-vacuity of `headline_ext` through every cell

`t4BtcMHost` lays out `t4BtcMProg` (`Ext/T4BtcM.lean`) at 0x401000 with the bytes the encoder
emits under the default hint (`t4BtcMImage_check`, by kernel evaluation; GNU `as --64` emits the
same 16 bytes for these three lines):

```
0x401000  66 0f ba 3e 03     btc word [rsi], 3
0x401005  0f ba 7e 04 21     btc dword [rsi + 4], 33
0x40100a  4a 0f ba 3c c6 ff  btc qword [rsi + r8*8], 255
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`t4BtcMProg_progIn`),
`Encodable`, `R` for the start state (`rTotal`, with the sixteen data bytes
`34 12 00 00 ef cd ab 89 ef cd ab 89 67 45 23 01` at 0x600000), and a Kraken run through all three
directives whose steps are not `False`: `t4BtcM_run` from `startT4bm` (rsi = 0x600000, r8 = 1)
stores 0x123C at 0x600000 (bit 3), 0x89ABCDED at 0x600004 (bit 33 mod 32 = 1) and
0x8123456789ABCDEF at 0x600008 (bit 255 mod 64 = 63), for every choice of the undefined flags.
The values were computed independently (Python, from the SDM definition).
`headline_ext_t4BtcM_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.T4

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `t4BtcMProg` under the default hint. -/
def t4BtcMBytes : List (List Nat) :=
  [[0x66, 0x0F, 0xBA, 0x3E, 0x03], [0x0F, 0xBA, 0x7E, 0x04, 0x21],
   [0x4A, 0x0F, 0xBA, 0x3C, 0xC6, 0xFF]]

/-- `t4BtcMProg` at 0x401000, no GOT. -/
def t4BtcMImage : Image := ⟨0x401000, t4BtcMProg, t4BtcMBytes, []⟩

theorem t4BtcM_wf : t4BtcMImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem t4BtcMImage_check : t4BtcMImage.check = true := by decide +kernel

/-- The `Host` of `t4BtcMProg`. -/
@[instance_reducible] def t4BtcMHost : Host := t4BtcMImage.host t4BtcM_wf

/-- The data memory of `startT4bm`. -/
def t4bmMem0 : DataMem :=
  ([0x34, 0x12, 0x00, 0x00, 0xEF, 0xCD, 0xAB, 0x89, 0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23,
    0x01] : List UInt8).At (0x600000 : BitVec 64)

/-- After directive 0: 0x123C at 0x600000. -/
def t4bmMem1 : DataMem := Mem.storeInt t4bmMem0 0x600000 2 (0x123C#16).toInt

/-- After directive 1: 0x89ABCDED at 0x600004. -/
def t4bmMem2 : DataMem := Mem.storeInt t4bmMem1 0x600004 4 (0x89ABCDED#32).toInt

/-- After directive 2: 0x8123456789ABCDEF at 0x600008. -/
def t4bmMem3 : DataMem := Mem.storeInt t4bmMem2 0x600008 8 (0x8123456789ABCDEF#64).toInt

/-- The data memory before directive `k` (`k ≤ 3`). -/
def t4bmMem : Nat → DataMem
  | 0 => t4bmMem0
  | 1 => t4bmMem1
  | 2 => t4bmMem2
  | _ => t4bmMem3

/-- The registers of the run (no directive writes a register). -/
def t4bmRegs : Reg64s := { rsi := 0x600000, r8 := 1 }

section
attribute [local instance] t4BtcMHost

theorem t4BtcM_encodable : Encodable Enc.enc (fun _ => {}) :=
  t4BtcMImage.encodable t4BtcM_wf t4BtcMImage_check

theorem t4BtcMHost_progIn : ProgIn S_ext Host.prog := t4BtcMProg_progIn

private theorem t4bm_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.btc (.mem (mRsi 0))
      (.imm (.int64 3)))) : Directive) := rfl

private theorem t4bm_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.btc (.mem (mRsi 4))
      (.imm (.int64 33)))) : Directive) := rfl

private theorem t4bm_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W64 (.btc (.mem (mRsiR8 .W64 0))
      (.imm (.int64 255)))) : Directive) := rfl

private theorem t4bm_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem t4bm_canonical (k : Nat) (hk : k ≤ 3) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startT4bm : MachineState := ⟨{ regs := t4bmRegs, dmem := t4bmMem0 }, Host.addrOf 0⟩

/-- Before directive `k` (`k ≤ 3`): the registers `t4bmRegs`, the data memory `t4bmMem k`. -/
def t4bmAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = t4bmRegs ∧ s.data.dmem = t4bmMem k ∧ s.pc = Host.addrOf k

/-- Kernel evaluation of a load from the run's data memories (as `rep_mem_eval`). -/
local macro "mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [t4bmMem, t4bmMem0, t4bmMem1, t4bmMem2, t4bmMem3,
    Mem.loadBytes, Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide +kernel))

private theorem t4bm_addr0 : kA 0 t4bmRegs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel
private theorem t4bm_addr1 : kA 1 t4bmRegs .rsi none (.int64 4) = 0x600004#64 := by
  decide +kernel
private theorem t4bm_addr2 :
    kA 2 t4bmRegs .rsi (some ⟨.r8, .W64⟩) (.int64 0) = 0x600008#64 := by
  decide +kernel

/-- The successor's `pc` and `rsp` are canonical. -/
private theorem t4bm_canon (k : Nat) (hk : k ≤ 2) (s : MachineState)
    (hr : s.data.regs = t4bmRegs) :
    Canonical (nxt k).toBitVec ∧ Canonical (rspOf s.data) := by
  refine ⟨?_, ?_⟩
  · rw [nxt, t4bm_next k hk]; exact t4bm_canonical (k + 1) (by omega)
  · rw [rspOf, hr]; decide +kernel

set_option hygiene false in
/-- One directive `btc [A], imm8` of the run: load, every status, store. -/
local macro "t4bm_step" prog:ident addr:ident k:num A:term : tactic => `(tactic| (
  unfold step1C
  rw [step1_eq_instrEffect $prog hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [Effects.All]
  intro st
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ?_, t4bm_next $k (by omega)⟩, t4bm_canon $k (by omega) s hr⟩
  show Mem.storeInt s.data.dmem $A _ _ = _
  rw [hr, hm, $addr:ident]
  exact congrArg (Mem.storeInt _ _ _) (by decide +kernel)))

/-- Directive 0, `btc word [rsi], 3`. -/
theorem t4bm_step_0 : ∀ s, t4bmAt 0 s → step1C s (t4bmAt 1) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 0 s.data.regs .rsi none (.int64 0)) Width.W16.bytes =
      some [0x34, 0x12] := by rw [hr, hm, t4bm_addr0]; mem_eval
  t4bm_step t4bm_prog_0 t4bm_addr0 0 (kA 0 s.data.regs .rsi none (.int64 0))

/-- Directive 1, `btc dword [rsi + 4], 33`. -/
theorem t4bm_step_1 : ∀ s, t4bmAt 1 s → step1C s (t4bmAt 2) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 1 s.data.regs .rsi none (.int64 4)) Width.W32.bytes =
      some [0xEF, 0xCD, 0xAB, 0x89] := by rw [hr, hm, t4bm_addr1]; mem_eval
  t4bm_step t4bm_prog_1 t4bm_addr1 1 (kA 1 s.data.regs .rsi none (.int64 4))

/-- Directive 2, `btc qword [rsi + r8*8], 255`. -/
theorem t4bm_step_2 : ∀ s, t4bmAt 2 s → step1C s (t4bmAt 3) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (kA 2 s.data.regs .rsi (some ⟨.r8, .W64⟩) (.int64 0))
      Width.W64.bytes = some [0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01] := by
    rw [hr, hm, t4bm_addr2]; mem_eval
  t4bm_step t4bm_prog_2 t4bm_addr2 2
    (kA 2 s.data.regs .rsi (some ⟨.r8, .W64⟩) (.int64 0))

/-- Kraken: from `startT4bm`, the three directives reach `t4bmAt 3`. -/
theorem t4BtcM_run : Eventually step1C (t4bmAt 3) startT4bm :=
  .step _ _ (t4bm_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (t4bm_step_1 s h) fun s h =>
  .step _ _ (t4bm_step_2 s h) fun _ h =>
  .done _ h

theorem t4BtcM_end :
    t4BtcMImage.base + (t4BtcMImage.exeProg.map (·.size)).sum = 0x401010 := by
  decide +kernel

/-- No code byte is in `t4bmMem0` (0x600000-0x60000f). -/
theorem t4bmMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints t4bmMem0 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt t4BtcM_wf t4BtcM_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startT4bm`. -/
theorem startT4bm_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startT4bm σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t4BtcM_encodable
    (t4BtcMImage.codeConsistent t4BtcM_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (t4bm_canonical 0 (by omega)) (t4bmMem_codeDisjoint _)

end

/-- `headline_ext` on `t4BtcMHost` from `startT4bm`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 3 whose memory is `t4bmMem3` (the three
complemented bits stored). -/
theorem headline_ext_t4BtcM_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t4BtcMHost
    ∃ σ, R Enc.enc (fun _ => {}) startT4bm σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t4bmAt 3 s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t4BtcMHost
  obtain ⟨σ, hR⟩ := startT4bm_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT4bm σ _ t4BtcMHost_progIn t4BtcM_encodable
      hR t4BtcM_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT4bm σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.2.2 (by decide +kernel)

end KrakenRefinement.Ext
