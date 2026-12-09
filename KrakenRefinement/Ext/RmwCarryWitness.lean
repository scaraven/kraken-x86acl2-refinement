import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwCarry
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage S4 (read-modify-write): non-vacuity of `headline_ext` through `adc`/`sbb` memory forms

`rmwCarryHost` lays out `rmwCarryProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwCarryImage_check`, by kernel evaluation; the same bytes as GNU `as`):

```
0x401000  11 06                    adc [rsi],eax
0x401002  18 64 8f 08              sbb [rdi+rcx*4+8],ah
0x401006  66 44 13 4b fc           adc r9w,[rbx-4]
0x40100b  49 1b 84 d4 00 01 00 00  sbb rax,[r12+rdx*8+0x100]
0x401013  48 81 56 08 78 56 34 12  adc qword [rsi+8],0x12345678
0x40101b  66 83 1e f0              sbb word [rsi],0xfff0
0x40101f  80 54 24 08 05           adc byte [rsp+8],5
0x401024  83 5d 00 fe              sbb dword [rbp+0],-2
0x401028  41 12 75 00              adc sil,[r13+0]
0x40102c  44 19 54 0b 7f           sbb [rbx+rcx+0x7f],r10d
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwCarryProg_progIn`),
`Encodable` (`rmwCarry_encodable`), `R` for the start state (`startCarry_R`, by `rTotal`, the four
data bytes `01 00 00 00` at 0x600000), and a Kraken run whose step is not `False`:
`adcMem_first_step`, from `startCarry` (rax = 5, rsi = 0x600000, carry set), one step of
`adc [rsi], eax` loads 1 and stores 1 + 5 + 1 = 7 at 0x600000, at directive 1.
`headline_ext_adcMem_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwCarryProg` under the default hint. -/
def rmwCarryBytes : List (List Nat) :=
  [[0x11, 0x06], [0x18, 0x64, 0x8f, 0x08], [0x66, 0x44, 0x13, 0x4b, 0xfc],
   [0x49, 0x1b, 0x84, 0xd4, 0x00, 0x01, 0x00, 0x00], [0x48, 0x81, 0x56, 0x08, 0x78, 0x56, 0x34, 0x12],
   [0x66, 0x83, 0x1e, 0xf0], [0x80, 0x54, 0x24, 0x08, 0x05], [0x83, 0x5d, 0x00, 0xfe],
   [0x41, 0x12, 0x75, 0x00], [0x44, 0x19, 0x54, 0x0b, 0x7f]]

/-- `rmwCarryProg` at 0x401000, no GOT. -/
def rmwCarryImage : Image := ⟨0x401000, rmwCarryProg, rmwCarryBytes, []⟩

theorem rmwCarry_wf : rmwCarryImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwCarryImage_check : rmwCarryImage.check = true := by decide +kernel

/-- The `Host` of `rmwCarryProg`. -/
@[instance_reducible] def rmwCarryHost : Host := rmwCarryImage.host rmwCarry_wf

section
attribute [local instance] rmwCarryHost

theorem rmwCarry_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwCarryImage.encodable rmwCarry_wf rmwCarryImage_check

theorem rmwCarryHost_progIn : ProgIn S_ext Host.prog := rmwCarryProg_progIn

private theorem rmwCarry_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W32
      (COp.adc.mk (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.regOrMem (.reg (.low .rax .W32)))))
        : Directive) := rfl

private theorem rmwCarry_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwCarry_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `adc [rsi], eax` run (carry set), at directive 0. -/
def startCarry : MachineState :=
  ⟨{ regs := { rax := 5, rsi := 0x600000 }, dmem := rmwMem4,
     status := { cf := true, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 0⟩

/-- The post of the run: 7 stored at 0x600000, at directive 1. -/
def carryPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [7, 0, 0, 0] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startCarry, rmwMem4])

private theorem carry_addr : kA 0 startCarry.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `adc [rsi], eax` from `startCarry` stores 1 + 5 + 1 at 0x600000. -/
theorem adcMem_first_step : Eventually step1C carryPost startCarry := by
  refine .step _ carryPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwCarry_prog_0 rfl]
  have hl : Mem.loadBytes startCarry.data.dmem (kA 0 startCarry.data.regs .rsi none (.int64 0))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [carry_addr]; mem_eval
  refine cop_mr_intro 0 .adc .rsi none (.int64 0) (.low .rax .W32) _ _ hl ?_
  simp only [memNextC]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwCarry_next_0⟩, ?_, ?_⟩
  · rw [carry_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwCarry_next_0]
    exact rmwCarry_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startCarry.data.regs.get64 .rsp))

theorem rmwCarry_end : rmwCarryImage.base + (rmwCarryImage.exeProg.map (·.size)).sum = 0x401031 := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwCarryMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwCarry_wf rmwCarry_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startCarry`. -/
theorem startCarry_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startCarry σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwCarry_encodable (rmwCarryImage.codeConsistent rmwCarry_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwCarry_canonical 0 (by omega)) (rmwCarryMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwCarryHost` from `startCarry`: a model run of at least one step to a state
`R`-related to a Kraken state in which `adc [rsi], eax` has stored 7 at 0x600000, at
directive 1. -/
theorem headline_ext_adcMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwCarryHost
    ∃ σ, R Enc.enc (fun _ => {}) startCarry σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ carryPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwCarryHost
  obtain ⟨σ, hR⟩ := startCarry_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startCarry σ _ rmwCarryHost_progIn rmwCarry_encodable hR
      adcMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startCarry σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startCarry, rmwMem4])

end KrakenRefinement.Ext
