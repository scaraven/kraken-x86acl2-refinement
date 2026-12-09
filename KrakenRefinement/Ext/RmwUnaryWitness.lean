import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwUnary
import KrakenRefinement.Ext.RmwWitness

/-!
# Stage S4 (read-modify-write): non-vacuity of `headline_ext` through the unary memory forms

`rmwUnaryHost` lays out `rmwUnaryProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwUnaryImage_check`, by kernel evaluation; the same bytes as GNU `as`):

```
0x401000  f7 1e                    neg dword [rsi]
0x401002  fe 44 8f 08              inc byte [rdi+rcx*4+8]
0x401006  66 ff 4b fc              dec word [rbx-4]
0x40100a  49 f7 94 d4 00 01 00 00  not qword [r12+rdx*8+0x100]
0x401012  48 ff 44 24 08           inc qword [rsp+8]
0x401017  f6 5d 00                 neg byte [rbp+0]
0x40101a  66 41 f7 55 00           not word [r13+0]
0x40101f  ff 4c 0b 7f              dec dword [rbx+rcx+0x7f]
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwUnaryProg_progIn`),
`Encodable` (`rmwUnary_encodable`), `R` for the start state (`startNegM_R`, by `rTotal`, the four
data bytes `01 00 00 00` at 0x600000), and a Kraken run whose step is not `False`:
`negMem_first_step`, from `startNegM` (rsi = 0x600000), one step of `neg dword [rsi]` loads 1 and
stores -1 = `ff ff ff ff` at 0x600000, at directive 1. `headline_ext_negMem_witness` applies
`headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwUnaryProg` under the default hint. -/
def rmwUnaryBytes : List (List Nat) :=
  [[0xf7, 0x1e], [0xfe, 0x44, 0x8f, 0x08], [0x66, 0xff, 0x4b, 0xfc],
   [0x49, 0xf7, 0x94, 0xd4, 0x00, 0x01, 0x00, 0x00], [0x48, 0xff, 0x44, 0x24, 0x08],
   [0xf6, 0x5d, 0x00], [0x66, 0x41, 0xf7, 0x55, 0x00], [0xff, 0x4c, 0x0b, 0x7f]]

/-- `rmwUnaryProg` at 0x401000, no GOT. -/
def rmwUnaryImage : Image := ⟨0x401000, rmwUnaryProg, rmwUnaryBytes, []⟩

theorem rmwUnary_wf : rmwUnaryImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwUnaryImage_check : rmwUnaryImage.check = true := by decide +kernel

/-- The `Host` of `rmwUnaryProg`. -/
@[instance_reducible] def rmwUnaryHost : Host := rmwUnaryImage.host rmwUnary_wf

section
attribute [local instance] rmwUnaryHost

theorem rmwUnary_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwUnaryImage.encodable rmwUnary_wf rmwUnaryImage_check

theorem rmwUnaryHost_progIn : ProgIn S_ext Host.prog := rmwUnaryProg_progIn

private theorem rmwUnary_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W32
      (UOp.neg.mk (.mem ⟨some (.reg .rsi), none, .int64 0⟩))) : Directive) := rfl

private theorem rmwUnary_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwUnary_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `neg dword [rsi]` run, at directive 0. -/
def startNegM : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, dmem := rmwMem4,
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 0⟩

/-- The post of the run: -1 stored at 0x600000, at directive 1. -/
def negPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0xff, 0xff, 0xff, 0xff] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startNegM, rmwMem4])

private theorem neg_addr : kA 0 startNegM.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `neg dword [rsi]` from `startNegM` stores -1 at 0x600000. -/
theorem negMem_first_step : Eventually step1C negPost startNegM := by
  refine .step _ negPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwUnary_prog_0 rfl]
  have hl : Mem.loadBytes startNegM.data.dmem (kA 0 startNegM.data.regs .rsi none (.int64 0))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [neg_addr]; mem_eval
  refine uop_mem_intro 0 .neg .rsi none (.int64 0) _ _ hl ?_
  simp only [memNextU]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwUnary_next_0⟩, ?_, ?_⟩
  · rw [neg_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwUnary_next_0]
    exact rmwUnary_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startNegM.data.regs.get64 .rsp))

theorem rmwUnary_end : rmwUnaryImage.base + (rmwUnaryImage.exeProg.map (·.size)).sum = 0x401023 := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwUnaryMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwUnary_wf rmwUnary_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startNegM`. -/
theorem startNegM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startNegM σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwUnary_encodable (rmwUnaryImage.codeConsistent rmwUnary_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwUnary_canonical 0 (by omega)) (rmwUnaryMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwUnaryHost` from `startNegM`: a model run of at least one step to a state
`R`-related to a Kraken state in which `neg dword [rsi]` has stored -1 at 0x600000, at
directive 1. -/
theorem headline_ext_negMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwUnaryHost
    ∃ σ, R Enc.enc (fun _ => {}) startNegM σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ negPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwUnaryHost
  obtain ⟨σ, hR⟩ := startNegM_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startNegM σ _ rmwUnaryHost_progIn rmwUnary_encodable hR
      negMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startNegM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startNegM, rmwMem4])

end KrakenRefinement.Ext
