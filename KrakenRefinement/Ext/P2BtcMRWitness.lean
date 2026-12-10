import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.P2BtcMR
import KrakenRefinement.Ext.T4BtcMWitness

/-!
# Round 4 stage P2 (`S_p2BtcMR`): non-vacuity of `headline_ext` through every cell

`p2BtcMRHost` lays out `p2BtcMRProg` (`Ext/P2BtcMR.lean`) at 0x401000 with the bytes the encoder
emits under the default hint (`p2BtcMRImage_check`, by kernel evaluation; GNU `as --64` emits the
same 13 bytes for these three lines, `test/hw/r4-P2/wit/w.objdump`):

```
0x401000  66 0f bb 0e        btc word [rsi], cx
0x401004  0f bb 56 04        btc dword [rsi + 4], edx
0x401008  4a 0f bb 1c 46     btc qword [rsi + r8*2], rbx
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`p2BtcMRProg_progIn`),
`Encodable`, `R` for the start state (`rTotal`, with the sixteen data bytes `00 11 22 .. ff` at
0x600000), and a Kraken run through all three directives whose steps are not `False`:
`p2BtcMR_run` from `startP2` (rsi = 0x600004, rcx = 0x123456789abcffff, rdx = 0xdeadbeef00000021,
rbx = -52, r8 = 2). Each bit offset selects a word outside the operand's own bytes: cx = -1 the
word at 0x600002 (bit 15, stored 0xB322), edx = 33 the dword at 0x60000c (bit 1, 0xFFEEDDCE),
rbx = -52 the qword at 0x600000 (bit 12, 0x77665544B3220100, which overlaps the first store).
The values were computed independently (`test/hw/r4-P2/wit/w.py`, output `w.out`).
`headline_ext_p2BtcMR_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.T4 KrakenRefinement.Sim.P2

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `p2BtcMRProg` under the default hint. -/
def p2BtcMRBytes : List (List Nat) :=
  [[0x66, 0x0F, 0xBB, 0x0E], [0x0F, 0xBB, 0x56, 0x04], [0x4A, 0x0F, 0xBB, 0x1C, 0x46]]

/-- `p2BtcMRProg` at 0x401000, no GOT. -/
def p2BtcMRImage : Image := ⟨0x401000, p2BtcMRProg, p2BtcMRBytes, []⟩

theorem p2BtcMR_wf : p2BtcMRImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem p2BtcMRImage_check : p2BtcMRImage.check = true := by decide +kernel

/-- The `Host` of `p2BtcMRProg`. -/
@[instance_reducible] def p2BtcMRHost : Host := p2BtcMRImage.host p2BtcMR_wf

/-- The data memory of `startP2`: `00 11 22 .. ff` at 0x600000. -/
def p2Mem0 : DataMem :=
  ([0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE,
    0xFF] : List UInt8).At (0x600000 : BitVec 64)

/-- After directive 0: 0xB322 at 0x600002. -/
def p2Mem1 : DataMem := Mem.storeInt p2Mem0 0x600002 2 (0xB322#16).toInt

/-- After directive 1: 0xFFEEDDCE at 0x60000c. -/
def p2Mem2 : DataMem := Mem.storeInt p2Mem1 0x60000C 4 (0xFFEEDDCE#32).toInt

/-- After directive 2: 0x77665544B3220100 at 0x600000. -/
def p2Mem3 : DataMem := Mem.storeInt p2Mem2 0x600000 8 (0x77665544B3220100#64).toInt

/-- The data memory before directive `k` (`k ≤ 3`). -/
def p2Mem : Nat → DataMem
  | 0 => p2Mem0
  | 1 => p2Mem1
  | 2 => p2Mem2
  | _ => p2Mem3

/-- The registers of the run (no directive writes a register). -/
def p2Regs : Reg64s :=
  { rsi := 0x600004, rcx := 0x123456789ABCFFFF, rdx := 0xDEADBEEF00000021,
    rbx := 0xFFFFFFFFFFFFFFCC, r8 := 2 }

section
attribute [local instance] p2BtcMRHost

theorem p2BtcMR_encodable : Encodable Enc.enc (fun _ => {}) :=
  p2BtcMRImage.encodable p2BtcMR_wf p2BtcMRImage_check

theorem p2BtcMRHost_progIn : ProgIn S_ext Host.prog := p2BtcMRProg_progIn

private theorem p2_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.btc (.mem (mRsi 0))
      (.regOrMem (.reg (.low .rcx .W16))))) : Directive) := rfl

private theorem p2_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.btc (.mem (mRsi 4))
      (.regOrMem (.reg (.low .rdx .W32))))) : Directive) := rfl

private theorem p2_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W64 (.btc (.mem (mRsiR8 .W16 0))
      (.regOrMem (.reg (.low .rbx .W64))))) : Directive) := rfl

private theorem p2_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem p2_canonical (k : Nat) (hk : k ≤ 3) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startP2 : MachineState := ⟨{ regs := p2Regs, dmem := p2Mem0 }, Host.addrOf 0⟩

/-- Before directive `k` (`k ≤ 3`): the registers `p2Regs`, the data memory `p2Mem k`. -/
def p2At (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = p2Regs ∧ s.data.dmem = p2Mem k ∧ s.pc = Host.addrOf k

/-- Kernel evaluation of a load from the run's data memories (as `rep_mem_eval`). -/
local macro "mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [p2Mem, p2Mem0, p2Mem1, p2Mem2, p2Mem3,
    Mem.loadBytes, Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide +kernel))

private theorem p2_addr0 :
    btcWord (kA 0 p2Regs .rsi none (.int64 0)) (p2Regs.get (.low .rcx .W16)) = 0x600002#64 := by
  decide +kernel
private theorem p2_addr1 :
    btcWord (kA 1 p2Regs .rsi none (.int64 4)) (p2Regs.get (.low .rdx .W32)) = 0x60000C#64 := by
  decide +kernel
private theorem p2_addr2 :
    btcWord (kA 2 p2Regs .rsi (some ⟨.r8, .W16⟩) (.int64 0)) (p2Regs.get (.low .rbx .W64)) =
      0x600000#64 := by
  decide +kernel

/-- The successor's `pc` and `rsp` are canonical. -/
private theorem p2_canon (k : Nat) (hk : k ≤ 2) (s : MachineState)
    (hr : s.data.regs = p2Regs) :
    Canonical (nxt k).toBitVec ∧ Canonical (rspOf s.data) := by
  refine ⟨?_, ?_⟩
  · rw [nxt, p2_next k hk]; exact p2_canonical (k + 1) (by omega)
  · rw [rspOf, hr]; decide +kernel

set_option hygiene false in
/-- One directive `btc [A], r` of the run: load at the bit-string word, every status, store. -/
local macro "p2_step" prog:ident addr:ident k:num A:term : tactic => `(tactic| (
  unfold step1C
  rw [step1_eq_instrEffect $prog hp]
  apply instrEffect_op_intro
  simp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [Effects.All]
  intro st
  refine storeW_intro hl ?_
  refine ⟨⟨hr, ?_, p2_next $k (by omega)⟩, p2_canon $k (by omega) s hr⟩
  show Mem.storeInt s.data.dmem $A _ _ = _
  rw [hr, hm, $addr:ident]
  exact congrArg (Mem.storeInt _ _ _) (by decide +kernel)))

/-- Directive 0, `btc word [rsi], cx` (cx = -1: the word at 0x600002, bit 15). -/
theorem p2_step_0 : ∀ s, p2At 0 s → step1C s (p2At 1) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (btcWord (kA 0 s.data.regs .rsi none (.int64 0))
      (s.data.regs.get (.low .rcx .W16))) Width.W16.bytes = some [0x22, 0x33] := by
    rw [hr, hm, p2_addr0]; mem_eval
  p2_step p2_prog_0 p2_addr0 0
    (btcWord (kA 0 s.data.regs .rsi none (.int64 0)) (s.data.regs.get (.low .rcx .W16)))

/-- Directive 1, `btc dword [rsi + 4], edx` (edx = 33: the dword at 0x60000c, bit 1). -/
theorem p2_step_1 : ∀ s, p2At 1 s → step1C s (p2At 2) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (btcWord (kA 1 s.data.regs .rsi none (.int64 4))
      (s.data.regs.get (.low .rdx .W32))) Width.W32.bytes = some [0xCC, 0xDD, 0xEE, 0xFF] := by
    rw [hr, hm, p2_addr1]; mem_eval
  p2_step p2_prog_1 p2_addr1 1
    (btcWord (kA 1 s.data.regs .rsi none (.int64 4)) (s.data.regs.get (.low .rdx .W32)))

/-- Directive 2, `btc qword [rsi + r8*2], rbx` (rbx = -52: the qword at 0x600000, bit 12). -/
theorem p2_step_2 : ∀ s, p2At 2 s → step1C s (p2At 3) := by
  intro s ⟨hr, hm, hp⟩
  have hl : Mem.loadBytes s.data.dmem (btcWord (kA 2 s.data.regs .rsi (some ⟨.r8, .W16⟩)
      (.int64 0)) (s.data.regs.get (.low .rbx .W64))) Width.W64.bytes =
      some [0x00, 0x11, 0x22, 0xB3, 0x44, 0x55, 0x66, 0x77] := by
    rw [hr, hm, p2_addr2]; mem_eval
  p2_step p2_prog_2 p2_addr2 2
    (btcWord (kA 2 s.data.regs .rsi (some ⟨.r8, .W16⟩) (.int64 0))
      (s.data.regs.get (.low .rbx .W64)))

/-- Kraken: from `startP2`, the three directives reach `p2At 3`. -/
theorem p2BtcMR_run : Eventually step1C (p2At 3) startP2 :=
  .step _ _ (p2_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (p2_step_1 s h) fun s h =>
  .step _ _ (p2_step_2 s h) fun _ h =>
  .done _ h

theorem p2BtcMR_end :
    p2BtcMRImage.base + (p2BtcMRImage.exeProg.map (·.size)).sum = 0x40100D := by
  decide +kernel

/-- No code byte is in `p2Mem0` (0x600000-0x60000f). -/
theorem p2Mem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints p2Mem0 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt p2BtcMR_wf p2BtcMR_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startP2`. -/
theorem startP2_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startP2 σ :=
  rTotal Enc.enc (fun _ => {}) _ hne p2BtcMR_encodable
    (p2BtcMRImage.codeConsistent p2BtcMR_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (p2_canonical 0 (by omega)) (p2Mem_codeDisjoint _)

end

/-- `headline_ext` on `p2BtcMRHost` from `startP2`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 3 whose memory is `p2Mem3` (the three
complemented bits stored, each in a word other than the operand's own bytes). -/
theorem headline_ext_p2BtcMR_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p2BtcMRHost
    ∃ σ, R Enc.enc (fun _ => {}) startP2 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p2At 3 s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p2BtcMRHost
  obtain ⟨σ, hR⟩ := startP2_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP2 σ _ p2BtcMRHost_progIn p2BtcMR_encodable
      hR p2BtcMR_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP2 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.2.2 (by decide +kernel)

end KrakenRefinement.Ext
