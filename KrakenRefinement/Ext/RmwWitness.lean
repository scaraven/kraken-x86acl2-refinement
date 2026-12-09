import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Ext.RepWitness

/-!
# Stage S4 (read-modify-write): non-vacuity of `headline_ext` through the ALU memory forms

`rmwAluHost` lays out `rmwAluProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwAluImage_check`, by kernel evaluation):

```
0x401000  01 06                    add [rsi],eax
0x401002  08 64 8f 08              or [rdi+rcx*4+8],ah
0x401006  66 44 21 4b fc           and [rbx-4],r9w
0x40100b  49 29 84 d4 00 01 00 00  sub [r12+rdx*8+0x100],rax
0x401013  31 4d 00                 xor [rbp+0],ecx
0x401016  40 38 74 24 08           cmp [rsp+8],sil
0x40101b  4d 85 7d 00              test [r13+0],r15
0x40101f  44 02 46 03              add r8b,[rsi+3]
0x401023  66 0b 04 5f              or ax,[rdi+rbx*2]
0x401027  44 23 56 40              and r10d,[rsi+0x40]
0x40102b  48 2b 06                 sub rax,[rsi]
0x40102e  32 1f                    xor bl,[rdi]
0x401030  4c 3b 5c 0b 7f           cmp r11,[rbx+rcx+0x7f]
0x401035  85 16                    test [rsi],edx
0x401037  80 06 05                 add byte [rsi],5
0x40103a  66 81 0f 34 12           or word [rdi],0x1234
0x40103f  83 23 fe                 and dword [rbx],-2
0x401042  48 81 6e 08 78 56 34 12  sub qword [rsi+8],0x12345678
0x40104a  66 83 36 f0              xor word [rsi],0xfff0
0x40104e  48 83 3c 24 ff           cmp qword [rsp],-1
0x401053  f7 06 00 00 00 80        test dword [rsi],0x80000000
0x401059  f6 06 01                 test byte [rsi],1
```

The 22 directives cover every (operation, kind) of the batch, so `rmwAluImage_check` also shows
that the encoder accepts each.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwAluProg_progIn`), `Encodable`
(`rmwAlu_encodable`), `R` for the start state (`startRmw_R`, by `rTotal`, with the four data
bytes `01 00 00 00` at 0x600000), and a Kraken run whose step is not `False`: `addMem_first_step`,
from `startRmw` (rax = 5, rsi = 0x600000), one step of `add [rsi], eax` loads 1 from 0x600000
and stores 6 there (`06 00 00 00`) at directive 1. `headline_ext_addMem_witness` applies
`headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwAluProg` under the default hint. -/
def rmwAluBytes : List (List Nat) :=
  [[1, 6], [8, 100, 143, 8], [102, 68, 33, 75, 252], [73, 41, 132, 212, 0, 1, 0, 0], [49, 77, 0],
   [64, 56, 116, 36, 8], [77, 133, 125, 0], [68, 2, 70, 3], [102, 11, 4, 95], [68, 35, 86, 64],
   [72, 43, 6], [50, 31], [76, 59, 92, 11, 127], [133, 22], [128, 6, 5],
   [102, 129, 15, 52, 18], [131, 35, 254], [72, 129, 110, 8, 120, 86, 52, 18], [102, 131, 54, 240],
   [72, 131, 60, 36, 255], [247, 6, 0, 0, 0, 128], [246, 6, 1]]

/-- `rmwAluProg` at 0x401000, no GOT. -/
def rmwAluImage : Image := ⟨0x401000, rmwAluProg, rmwAluBytes, []⟩

theorem rmwAlu_wf : rmwAluImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwAluImage_check : rmwAluImage.check = true := by decide +kernel

/-- The `Host` of `rmwAluProg`. -/
@[instance_reducible] def rmwAluHost : Host := rmwAluImage.host rmwAlu_wf

/-- The data memory of `startRmw`: `01 00 00 00` at 0x600000. -/
def rmwMem4 : DataMem := ([1, 0, 0, 0] : List UInt8).At (0x600000 : BitVec 64)

section
attribute [local instance] rmwAluHost

theorem rmwAlu_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwAluImage.encodable rmwAlu_wf rmwAluImage_check

theorem rmwAluHost_progIn : ProgIn S_ext Host.prog := rmwAluProg_progIn

private theorem rmwAlu_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W32
      (BOp.add.mk (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.regOrMem (.reg (.low .rax .W32)))))
        : Directive) := rfl

private theorem rmwAlu_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rmwAlu_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `add [rsi], eax` run, at directive 0. -/
def startRmw : MachineState :=
  ⟨{ regs := { rax := 5, rsi := 0x600000 }, dmem := rmwMem4 }, Host.addrOf 0⟩

/-- The post of the run: 6 stored at 0x600000, at directive 1. -/
def rmwPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [6, 0, 0, 0] ∧ s.pc = Host.addrOf 1

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startRmw, rmwMem4])

private theorem rmw_addr : kA 0 startRmw.data.regs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `add [rsi], eax` from `startRmw` stores 1 + 5 at 0x600000. -/
theorem addMem_first_step : Eventually step1C rmwPost startRmw := by
  refine .step _ rmwPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rmwAlu_prog_0 rfl]
  have hl : Mem.loadBytes startRmw.data.dmem (kA 0 startRmw.data.regs .rsi none (.int64 0))
      Width.W32.bytes = some [1, 0, 0, 0] := by
    rw [rmw_addr]; mem_eval
  refine bop_mr_intro 0 .add .rsi none (.int64 0) (.low .rax .W32) _ _ hl fun af => ?_
  simp only [memNext, BOp.writes, ↓reduceIte]
  refine storeW_intro hl ?_
  refine ⟨⟨?_, rmwAlu_next_0⟩, ?_, ?_⟩
  · rw [rmw_addr]; mem_eval
  · show Canonical (nxt 0).toBitVec
    rw [nxt, rmwAlu_next_0]
    exact rmwAlu_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startRmw.data.regs.get64 .rsp))

theorem rmwAlu_end : rmwAluImage.base + (rmwAluImage.exeProg.map (·.size)).sum = 0x40105c := by
  decide +kernel

/-- No code byte is in `rmwMem4` (0x600000-0x600003). -/
theorem rmwMem4_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints rmwMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwAlu_wf rmwAlu_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startRmw`. -/
theorem startRmw_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startRmw σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwAlu_encodable (rmwAluImage.codeConsistent rmwAlu_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwAlu_canonical 0 (by omega)) (rmwMem4_codeDisjoint _)

end

/-- `headline_ext` on `rmwAluHost` from `startRmw`: a model run of at least one step to a state
`R`-related to a Kraken state in which `add [rsi], eax` has stored 6 at 0x600000, at
directive 1. -/
theorem headline_ext_addMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwAluHost
    ∃ σ, R Enc.enc (fun _ => {}) startRmw σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ rmwPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwAluHost
  obtain ⟨σ, hR⟩ := startRmw_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRmw σ _ rmwAluHost_progIn rmwAlu_encodable hR
      addMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRmw σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startRmw, rmwMem4])

end KrakenRefinement.Ext
