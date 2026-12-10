import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Xchg
import KrakenRefinement.Ext.RepWitness

/-!
# Stage T1 (`Xchg`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`xchgHost` lays out `xchgProg` (one instruction of each `S_xchg` cell and each register
encoding) at 0x401000 with the bytes the encoder emits under the default hint
(`xchgImage_check`, by kernel evaluation; Intel syntax, as `objdump -M intel` prints them):

```
0x401000  86 c4                    xchg ah,al
0x401002  44 86 ce                 xchg sil,r9b
0x401005  66 91                    xchg cx,ax
0x401007  66 90                    xchg ax,ax
0x401009  66 44 87 d2              xchg dx,r10w
0x40100d  87 c0                    xchg eax,eax
0x40100f  93                       xchg ebx,eax
0x401010  87 fe                    xchg esi,edi
0x401012  90                       nop
0x401013  49 90                    xchg r8,rax
0x401015  4c 87 d9                 xchg rcx,r11
0x401018  86 4c 24 08              xchg BYTE PTR [rsp+0x8],cl
0x40101c  66 87 14 4c              xchg WORD PTR [rsp+rcx*2],dx
0x401020  87 1b                    xchg DWORD PTR [rbx],ebx
0x401022  4c 87 64 24 f8           xchg QWORD PTR [rsp-0x8],r12
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`xchgProg_progIn`), `Encodable`
(`xchg_encodable`), `R` for the start states (`xchg_start_R`, by `rTotal`, with the four data
bytes `01 02 03 04` at 0x600000), and a Kraken run whose step is not `False`:
* `xchgHigh_first_step`: from `startXchgHigh` (rax = 0x1111111111113412, directive 0), one step of
  `xchg ah, al` gives rax = 0x1111111111111234 at directive 1;
* `xchgMem_first_step`: from `startXchgMem` (rbx = 0x600000, directive 13), one step of
  `xchg [rbx], ebx` (the register is the base) stores `00 00 60 00` at 0x600000 and gives
  rbx = 0x04030201 at directive 14.
`headline_ext_xchgHigh_witness` and `headline_ext_xchgMem_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Xchg

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `xchgProg` under the default hint. -/
def xchgBytes : List (List Nat) :=
  [[0x86, 0xC4], [0x44, 0x86, 0xCE], [0x66, 0x91], [0x66, 0x90], [0x66, 0x44, 0x87, 0xD2],
   [0x87, 0xC0], [0x93], [0x87, 0xFE], [0x90], [0x49, 0x90], [0x4C, 0x87, 0xD9],
   [0x86, 0x4C, 0x24, 0x08], [0x66, 0x87, 0x14, 0x4C], [0x87, 0x1B],
   [0x4C, 0x87, 0x64, 0x24, 0xF8]]

/-- `xchgProg` at 0x401000, no GOT. -/
def xchgImage : Image := ⟨0x401000, xchgProg, xchgBytes, []⟩

theorem xchg_wf : xchgImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem xchgImage_check : xchgImage.check = true := by decide +kernel

/-- The `Host` of `xchgProg`. -/
@[instance_reducible] def xchgHost : Host := xchgImage.host xchg_wf

/-- The data memory of both start states: `01 02 03 04` at 0x600000. -/
def xchgMem4 : DataMem := ([1, 2, 3, 4] : List UInt8).At (0x600000 : BitVec 64)

section
attribute [local instance] xchgHost

theorem xchg_encodable : Encodable Enc.enc (fun _ => {}) :=
  xchgImage.encodable xchg_wf xchgImage_check

theorem xchgHost_progIn : ProgIn S_ext Host.prog := xchgProg_progIn

private theorem xchg_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.xchg (.reg .ah) (.low .rax .W8))) :
      Directive) := rfl

private theorem xchg_prog_13 :
    Host.prog[13]? = some (.instr (.regular .W64 .W32
      (.xchg (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.low .rbx .W32))) : Directive) := rfl

private theorem xchg_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem xchg_next_13 :
    Host.addrOf 13 + Int64.ofNat (Host.layout.instrSize 13) = Host.addrOf 14 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem xchg_canonical (k : Nat) (hk : k ≤ 15) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => decide +kernel
  | _ + 16, h => exact absurd h (by omega)

/-- Kraken's start state for the `xchg ah, al` run: ah = 0x34, al = 0x12, directive 0. -/
def startXchgHigh : MachineState :=
  ⟨{ regs := { rax := 0x1111111111113412 }, dmem := xchgMem4 }, Host.addrOf 0⟩

/-- Kraken's start state for the `xchg [rbx], ebx` run: rbx = 0x600000, directive 13. -/
def startXchgMem : MachineState :=
  ⟨{ regs := { rbx := 0x600000 }, dmem := xchgMem4 }, Host.addrOf 13⟩

/-- The post of the memory run: `00 00 60 00` at 0x600000, rbx = 0x04030201, at directive 14. -/
def xchgMemPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 4 = some [0, 0, 0x60, 0] ∧
    s.data.regs.get64 .rbx = 0x04030201#64 ∧ s.pc = Host.addrOf 14

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startXchgMem, xchgMem4])

private theorem xchg_addr : kA 13 startXchgMem.data.regs .rbx none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `xchg ah, al` swaps the two low bytes of rax. -/
theorem xchgHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111111234#64 ∧
      s.pc = Host.addrOf 1) startXchgHigh := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111111234#64 ∧
    s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect xchg_prog_0 rfl]
  refine (xchg_rr_instrEffect 0 .W64 .ah (.low .rax .W8) startXchgHigh.data _).2
    ⟨⟨?_, xchg_next_0⟩, ?_, ?_⟩
  · decide +kernel
  · show Canonical (nxt 0).toBitVec
    rw [nxt, xchg_next_0]; exact xchg_canonical 1 (by omega)
  · decide +kernel

/-- Kraken: one step of `xchg [rbx], ebx` from `startXchgMem` stores ebx at 0x600000 and loads
the four bytes there into ebx. -/
theorem xchgMem_first_step : Eventually step1C xchgMemPost startXchgMem := by
  refine .step _ xchgMemPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect xchg_prog_13 rfl]
  have hl : Mem.loadBytes startXchgMem.data.dmem (kA 13 startXchgMem.data.regs .rbx none
      (.int64 0)) Width.W32.bytes = some [1, 2, 3, 4] := by
    rw [xchg_addr]; mem_eval
  refine xchg_mr_intro 13 .rbx none (.int64 0) (.low .rbx .W32) _ _ hl ?_
  refine storeW_intro hl ?_
  refine ⟨⟨?_, ?_, xchg_next_13⟩, ?_, ?_⟩
  · rw [xchg_addr]; mem_eval
  · decide +kernel
  · show Canonical (nxt 13).toBitVec
    rw [nxt, xchg_next_13]
    exact xchg_canonical 14 (by omega)
  · exact (by decide +kernel : Canonical (startXchgMem.data.regs.get64 .rsp))

theorem xchg_end : xchgImage.base + (xchgImage.exeProg.map (·.size)).sum = 0x401027 := by
  decide +kernel

/-- No code byte is in `xchgMem4` (0x600000-0x600003). -/
theorem xchgMem4_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints xchgMem4 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt xchg_wf xchg_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for a start state with data memory `xchgMem4` at a directive address. -/
theorem xchg_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 15) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, dmem := xchgMem4 }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne xchg_encodable (xchgImage.codeConsistent xchg_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (xchg_canonical k hk) (xchgMem4_codeDisjoint _)

end

/-- `headline_ext` on `xchgHost` from `startXchgHigh`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 0x1111111111111234 at directive 1. -/
theorem headline_ext_xchgHigh_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := xchgHost
    ∃ σ, R Enc.enc (fun _ => {}) startXchgHigh σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111111234#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := xchgHost
  obtain ⟨σ, hR⟩ := xchg_start_R hne { rax := 0x1111111111113412 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startXchgHigh σ _ xchgHost_progIn xchg_encodable hR
      xchgHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startXchgHigh σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `xchgHost` from `startXchgMem`: a model run of at least one step to a state
`R`-related to a Kraken state in which `xchg [rbx], ebx` has stored `00 00 60 00` at 0x600000 and
loaded 0x04030201 into rbx, at directive 14. -/
theorem headline_ext_xchgMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := xchgHost
    ∃ σ, R Enc.enc (fun _ => {}) startXchgMem σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ xchgMemPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := xchgHost
  obtain ⟨σ, hR⟩ := xchg_start_R hne { rbx := 0x600000 } 13 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startXchgMem σ _ xchgHost_progIn xchg_encodable hR
      xchgMem_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startXchgMem σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startXchgMem, xchgMem4])

end KrakenRefinement.Ext
