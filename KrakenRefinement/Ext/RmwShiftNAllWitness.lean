import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwShiftNAll
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage P4 (round 4): non-vacuity of `headline_ext` through the narrow rotates on memory

`rmwShiftNAllHost` lays out `rmwShiftNAllProg` at 0x401000 with the bytes the encoder emits under
the default hint (`rmwShiftNAllImage_check`, by kernel evaluation):

```
0x401000  d2 06                       rol byte [rsi], cl
0x401002  66 c1 0f 11                 ror word [rdi], 17
0x401006  c0 13 3f                    rcl byte [rbx], 0x3f
0x401009  66 d3 5d 00                 rcr word [rbp+0], cl
0x40100d  c0 04 4d 10 00 00 00 09     rol byte [rcx*2+0x10], 9
0x401015  67 c0 16 0a                 rcl byte [esi], 10
0x401019  66 41 d3 84 d4 00 01 00 00  rol word [r12+rdx*8+0x100], cl
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwShiftNAllProg_progIn`),
`Encodable`, `R` for the start state (`startRolClM_R`, the four data bytes `01 00 00 00` at
0x600000), and a Kraken run whose step is not `False`, at a count above the rotation width (a
cell issue I-6 blocked): `rolClMem_first_step`, from `startRolClM` (rsi = 0x600000, rcx = 9),
one step of `rol byte [rsi], cl` loads 1 and stores 2 at 0x600000, at directive 1, for every
choice of the undefined OF. `headline_ext_rolClMem_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwShiftNAllProg` under the default hint. -/
def rmwShiftNAllBytes : List (List Nat) :=
  [[0xd2, 0x06], [0x66, 0xc1, 0x0f, 0x11], [0xc0, 0x13, 0x3f], [0x66, 0xd3, 0x5d, 0x00],
   [0xc0, 0x04, 0x4d, 0x10, 0x00, 0x00, 0x00, 0x09], [0x67, 0xc0, 0x16, 0x0a],
   [0x66, 0x41, 0xd3, 0x84, 0xd4, 0x00, 0x01, 0x00, 0x00]]

/-- `rmwShiftNAllProg` at 0x401000, no GOT. -/
def rmwShiftNAllImage : Image := ⟨0x401000, rmwShiftNAllProg, rmwShiftNAllBytes, []⟩

theorem rmwShiftNAll_wf : rmwShiftNAllImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwShiftNAllImage_check : rmwShiftNAllImage.check = true := by decide +kernel

/-- The `Host` of `rmwShiftNAllProg`. -/
@[instance_reducible] def rmwShiftNAllHost : Host := rmwShiftNAllImage.host rmwShiftNAll_wf

section
attribute [local instance] rmwShiftNAllHost

theorem rmwShiftNAll_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwShiftNAllImage.encodable rmwShiftNAll_wf rmwShiftNAllImage_check

theorem rmwShiftNAllHost_progIn : ProgIn S_ext Host.prog := rmwShiftNAllProg_progIn

private theorem rmwShiftNAll_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8
      (.rol (.mem ⟨some (.reg .rsi), none, .int64 0⟩) .cl)) : Directive) := rfl

private theorem rmwShiftNAll_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwShiftNAll_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `rol byte [rsi], cl` run (rcx = 9), at directive 0. -/
def startRolClM : MachineState :=
  ⟨{ regs := { rsi := 0x600000, rcx := 9 }, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 0⟩

/-- The post of the run: 2 stored at 0x600000, at directive 1. -/
def rolClPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0x02, 0x00, 0x00, 0x00] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startRolClM, rmwMem4])

private theorem rolCl_addr : kA 0 startRolClM.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `rol byte [rsi], cl` from `startRolClM` (count 9) stores 2 at 0x600000,
whatever the undefined OF. -/
theorem rolClMem_first_step : Eventually step1C rolClPost startRolClM := by
  refine .step _ rolClPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwShiftNAll_prog_0 rfl]
  have hl : Mem.loadBytes startRolClM.data.dmem
      (kA 0 startRolClM.data.regs .rsi none (.int64 0)) Width.W8.bytes = some [1] := by
    rw [rolCl_addr]; mem_eval
  have hc : (ShiftCountExpr.cl).interpMasked startRolClM.data
      ⟨Host.addrOf 0, nxt 0⟩ .W8 = 9 := by decide +kernel
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [hc, show ((9 : Nat) == 0) = false from rfl, show ((9 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Effects.All]
  intro of
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwShiftNAll_next_0⟩, ?_, ?_⟩
  · change Mem.loadBytes (Mem.storeInt startRolClM.data.dmem
      (kA 0 startRolClM.data.regs .rsi none (.int64 0)) Width.W8.bytes
      ((BitVec.ofInt Width.W8.bits (Int.ofBytes [1])).rotateLeft 9).toInt) 0x600000 4 =
      some [2, 0, 0, 0]
    rw [rolCl_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwShiftNAll_next_0]
    exact rmwShiftNAll_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startRolClM.data.regs.get64 .rsp))

theorem rmwShiftNAll_end :
    rmwShiftNAllImage.base + (rmwShiftNAllImage.exeProg.map (·.size)).sum = 0x401022 := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwShiftNAllMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwShiftNAll_wf rmwShiftNAll_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startRolClM`. -/
theorem startRolClM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startRolClM σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwShiftNAll_encodable
    (rmwShiftNAllImage.codeConsistent rmwShiftNAll_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwShiftNAll_canonical 0 (by omega)) (rmwShiftNAllMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwShiftNAllHost` from `startRolClM`: a model run of at least one step to
a state `R`-related to a Kraken state in which `rol byte [rsi], cl` (count 9) has stored 2 at
0x600000, at directive 1. -/
theorem headline_ext_rolClMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwShiftNAllHost
    ∃ σ, R Enc.enc (fun _ => {}) startRolClM σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ rolClPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwShiftNAllHost
  obtain ⟨σ, hR⟩ := startRolClM_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRolClM σ _ rmwShiftNAllHost_progIn
      rmwShiftNAll_encodable hR rolClMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRolClM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startRolClM, rmwMem4])

end KrakenRefinement.Ext
