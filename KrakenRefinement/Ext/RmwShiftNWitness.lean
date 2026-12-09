import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwShiftN
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage S4 (read-modify-write): non-vacuity of `headline_ext` through the narrow group-2 memory forms

`rmwShiftNHost` lays out `rmwShiftNProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwShiftNImage_check`, by kernel evaluation; the same bytes as GNU `as`):

```
0x401000  c0 06 04                       rol byte [rsi], 4
0x401003  66 d1 64 8f 08                 shl word [rdi+rcx*4+8], 1
0x401008  d2 7b fc                       sar byte [rbx-4], cl
0x40100b  66 41 c1 9c d4 00 01 00 00 11  rcr word [r12+rdx*8+0x100], 17
0x401015  d2 6c 24 08                    shr byte [rsp+8], cl
0x401019  66 d1 4d 00                    ror word [rbp+0], 1
0x40101d  41 c0 55 00 09                 rcl byte [r13+0], 9
0x401022  66 c1 7c 0b 7f 1f              sar word [rbx+rcx+0x7f], 31
0x401028  42 d2 24 46                    shl byte [rsi+r8*2], cl
0x40102c  c0 0f 08                       ror byte [rdi], 8
0x40102f  66 c1 00 10                    rol word [rax], 16
0x401033  66 c1 2e 14                    shr word [rsi], 20
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwShiftNProg_progIn`),
`Encodable` (`rmwShiftN_encodable`), `R` for the start state (`startRolM_R`, by `rTotal`, the four
data bytes `01 00 00 00` at 0x600000), and a Kraken run whose step is not `False`:
`rolMem_first_step`, from `startRolM` (rsi = 0x600000), one step of `rol byte [rsi], 4` loads 1
and stores 16 = `10` at 0x600000, at directive 1, for every choice of the undefined OF.
`headline_ext_rolMem_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwShiftNProg` under the default hint. -/
def rmwShiftNBytes : List (List Nat) :=
  [[0xc0, 0x06, 0x04], [0x66, 0xd1, 0x64, 0x8f, 0x08], [0xd2, 0x7b, 0xfc],
   [0x66, 0x41, 0xc1, 0x9c, 0xd4, 0x00, 0x01, 0x00, 0x00, 0x11], [0xd2, 0x6c, 0x24, 0x08],
   [0x66, 0xd1, 0x4d, 0x00], [0x41, 0xc0, 0x55, 0x00, 0x09], [0x66, 0xc1, 0x7c, 0x0b, 0x7f, 0x1f],
   [0x42, 0xd2, 0x24, 0x46], [0xc0, 0x0f, 0x08], [0x66, 0xc1, 0x00, 0x10], [0x66, 0xc1, 0x2e, 0x14]]

/-- `rmwShiftNProg` at 0x401000, no GOT. -/
def rmwShiftNImage : Image := ⟨0x401000, rmwShiftNProg, rmwShiftNBytes, []⟩

theorem rmwShiftN_wf : rmwShiftNImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwShiftNImage_check : rmwShiftNImage.check = true := by decide +kernel

/-- The `Host` of `rmwShiftNProg`. -/
@[instance_reducible] def rmwShiftNHost : Host := rmwShiftNImage.host rmwShiftN_wf

section
attribute [local instance] rmwShiftNHost

theorem rmwShiftN_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwShiftNImage.encodable rmwShiftN_wf rmwShiftNImage_check

theorem rmwShiftNHost_progIn : ProgIn S_ext Host.prog := rmwShiftNProg_progIn

private theorem rmwShiftN_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8
      (.rol (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.imm8 (.int64 4)))) : Directive) := rfl

private theorem rmwShiftN_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwShiftN_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `rol byte [rsi], 4` run, at directive 0. -/
def startRolM : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 0⟩

/-- The post of the run: 16 stored at 0x600000, at directive 1. -/
def rolPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0x10, 0x00, 0x00, 0x00] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startRolM, rmwMem4])

private theorem rol_addr : kA 0 startRolM.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `rol byte [rsi], 4` from `startRolM` stores 16 at 0x600000, whatever
the undefined OF. -/
theorem rolMem_first_step : Eventually step1C rolPost startRolM := by
  refine .step _ rolPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwShiftN_prog_0 rfl]
  have hl : Mem.loadBytes startRolM.data.dmem (kA 0 startRolM.data.regs .rsi none (.int64 0))
      Width.W8.bytes = some [1] := by
    rw [rol_addr]; mem_eval
  have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked startRolM.data
      ⟨Host.addrOf 0, nxt 0⟩ .W8 = 4 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [hc, show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Effects.All]
  intro of
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwShiftN_next_0⟩, ?_, ?_⟩
  · change Mem.loadBytes (Mem.storeInt startRolM.data.dmem
      (kA 0 startRolM.data.regs .rsi none (.int64 0)) Width.W8.bytes
      ((BitVec.ofInt Width.W8.bits (Int.ofBytes [1])).rotateLeft 4).toInt) 0x600000 4 =
      some [16, 0, 0, 0]
    rw [rol_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwShiftN_next_0]
    exact rmwShiftN_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startRolM.data.regs.get64 .rsp))

theorem rmwShiftN_end : rmwShiftNImage.base + (rmwShiftNImage.exeProg.map (·.size)).sum = 0x401037 := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwShiftNMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwShiftN_wf rmwShiftN_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startRolM`. -/
theorem startRolM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startRolM σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwShiftN_encodable (rmwShiftNImage.codeConsistent rmwShiftN_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwShiftN_canonical 0 (by omega)) (rmwShiftNMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwShiftNHost` from `startRolM`: a model run of at least one step to a state
`R`-related to a Kraken state in which `rol byte [rsi], 4` has stored 16 at 0x600000, at
directive 1. -/
theorem headline_ext_rolMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwShiftNHost
    ∃ σ, R Enc.enc (fun _ => {}) startRolM σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ rolPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwShiftNHost
  obtain ⟨σ, hR⟩ := startRolM_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRolM σ _ rmwShiftNHost_progIn rmwShiftN_encodable hR
      rolMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRolM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startRolM, rmwMem4])

end KrakenRefinement.Ext
