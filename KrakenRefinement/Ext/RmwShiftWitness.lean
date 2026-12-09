import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwShift
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage S4 (read-modify-write): non-vacuity of `headline_ext` through the group-2 memory forms

`rmwShiftHost` lays out `rmwShiftProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwShiftImage_check`, by kernel evaluation; the same bytes as GNU `as`):

```
0x401000  c1 26 04                    shl dword [rsi], 4
0x401003  48 d1 44 8f 08              rol qword [rdi+rcx*4+8], 1
0x401008  d3 7b fc                    sar dword [rbx-4], cl
0x40100b  49 c1 9c d4 00 01 00 00 03  rcr qword [r12+rdx*8+0x100], 3
0x401014  48 d3 6c 24 08              shr qword [rsp+8], cl
0x401019  d1 4d 00                    ror dword [rbp+0], 1
0x40101c  41 d3 55 00                 rcl dword [r13+0], cl
0x401020  48 c1 64 0b 7f 3f           shl qword [rbx+rcx+0x7f], 63
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwShiftProg_progIn`),
`Encodable` (`rmwShift_encodable`), `R` for the start state (`startShlM_R`, by `rTotal`, the four
data bytes `01 00 00 00` at 0x600000), and a Kraken run whose step is not `False`:
`shlMem_first_step`, from `startShlM` (rsi = 0x600000), one step of `shl dword [rsi], 4` loads 1
and stores 16 = `10 00 00 00` at 0x600000, at directive 1, for every choice of the undefined
flags. `headline_ext_shlMem_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwShiftProg` under the default hint. -/
def rmwShiftBytes : List (List Nat) :=
  [[0xc1, 0x26, 0x04], [0x48, 0xd1, 0x44, 0x8f, 0x08], [0xd3, 0x7b, 0xfc],
   [0x49, 0xc1, 0x9c, 0xd4, 0x00, 0x01, 0x00, 0x00, 0x03], [0x48, 0xd3, 0x6c, 0x24, 0x08],
   [0xd1, 0x4d, 0x00], [0x41, 0xd3, 0x55, 0x00], [0x48, 0xc1, 0x64, 0x0b, 0x7f, 0x3f]]

/-- `rmwShiftProg` at 0x401000, no GOT. -/
def rmwShiftImage : Image := ⟨0x401000, rmwShiftProg, rmwShiftBytes, []⟩

theorem rmwShift_wf : rmwShiftImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwShiftImage_check : rmwShiftImage.check = true := by decide +kernel

/-- The `Host` of `rmwShiftProg`. -/
@[instance_reducible] def rmwShiftHost : Host := rmwShiftImage.host rmwShift_wf

section
attribute [local instance] rmwShiftHost

theorem rmwShift_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwShiftImage.encodable rmwShift_wf rmwShiftImage_check

theorem rmwShiftHost_progIn : ProgIn S_ext Host.prog := rmwShiftProg_progIn

private theorem rmwShift_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W32
      (.shl (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.imm8 (.int64 4)))) : Directive) := rfl

private theorem rmwShift_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwShift_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `shl dword [rsi], 4` run, at directive 0. -/
def startShlM : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 0⟩

/-- The post of the run: 16 stored at 0x600000, at directive 1. -/
def shlPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0x10, 0x00, 0x00, 0x00] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startShlM, rmwMem4])

private theorem shl_addr : kA 0 startShlM.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `shl dword [rsi], 4` from `startShlM` stores 16 at 0x600000, whatever
the undefined flags. -/
theorem shlMem_first_step : Eventually step1C shlPost startShlM := by
  refine .step _ shlPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwShift_prog_0 rfl]
  have hl : Mem.loadBytes startShlM.data.dmem (kA 0 startShlM.data.regs .rsi none (.int64 0))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [shl_addr]; mem_eval
  have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked startShlM.data
      ⟨Host.addrOf 0, nxt 0⟩ .W32 = 4 := rfl
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  refine loadW_intro hl ?_
  simp only [hc, show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
    show 4 < Width.W32.bits by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
  intro af of
  simp only [MachineData.set]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwShift_next_0⟩, ?_, ?_⟩
  · change Mem.loadBytes (Mem.storeInt startShlM.data.dmem
      (kA 0 startShlM.data.regs .rsi none (.int64 0)) Width.W32.bytes
      (BitVec.ofInt Width.W32.bits (Int.ofBytes [1, 0, 0, 0]) <<< 4).toInt) 0x600000 4 =
      some [16, 0, 0, 0]
    rw [shl_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwShift_next_0]
    exact rmwShift_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startShlM.data.regs.get64 .rsp))

theorem rmwShift_end : rmwShiftImage.base + (rmwShiftImage.exeProg.map (·.size)).sum = 0x401026 := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwShiftMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwShift_wf rmwShift_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startShlM`. -/
theorem startShlM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startShlM σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwShift_encodable (rmwShiftImage.codeConsistent rmwShift_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwShift_canonical 0 (by omega)) (rmwShiftMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwShiftHost` from `startShlM`: a model run of at least one step to a state
`R`-related to a Kraken state in which `shl dword [rsi], 4` has stored 16 at 0x600000, at
directive 1. -/
theorem headline_ext_shlMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwShiftHost
    ∃ σ, R Enc.enc (fun _ => {}) startShlM σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ shlPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwShiftHost
  obtain ⟨σ, hR⟩ := startShlM_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startShlM σ _ rmwShiftHost_progIn rmwShift_encodable hR
      shlMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startShlM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startShlM, rmwMem4])

end KrakenRefinement.Ext
