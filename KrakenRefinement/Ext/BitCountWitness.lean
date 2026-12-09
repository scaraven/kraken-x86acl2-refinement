import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.BitCount

/-!
# Stage S1 (`BitCount`): non-vacuity of `headline_ext` through the new forms (§2.3 (4))

`bitCountHost` lays out `bitCountProg` at 0x401000 with the bytes the encoder emits under the
default hint (`bitCountImage_check`, by kernel evaluation; the 141 bytes equal GNU `as` output):

```
0x401000  f3 48 0f bc c1   tzcnt rax,rcx       0x401018  f3 0f b8 f8      popcnt edi,eax
0x401005  f3 44 0f bc ca   tzcnt r9d,edx       0x40101c  48 0f bd d0      bsr rdx,rax
0x40100a  f3 49 0f bd df   lzcnt rbx,r15       0x401020  45 0f bd c4      bsr r8d,r12d
0x40100f  f3 0f bd ce      lzcnt ecx,esi       0x401024  0f bd c0         bsr eax,eax
0x401013  f3 4d 0f b8 d3   popcnt r10,r11      0x401027  f3 48 0f bc e5   tzcnt rsp,rbp
0x40102c  66 f3 41 0f bc c1  tzcnt ax,r9w      0x401038  66 f3 0f b8 f7   popcnt si,di
0x401032  66 f3 44 0f bd f2  lzcnt r14w,dx     0x40103d  66 45 0f bd dc   bsr r11w,r12w
```
then the twelve memory-source directives of `bitCountProg` (75 bytes, listed in `bitCountBytes`).

The 26 directives cover every form of the batch, so `bitCountImage_check` also shows that the
encoder accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`bitCountProg_progIn`),
`Encodable` (`bitCount_encodable`), `R` for the start state (`rTotal`), and a Kraken run whose
step is not `False`: `tzcntRax_first_step`, from `startTzcnt` (rcx = 8, pc = directive 0), one
step of `tzcnt rax, rcx` writes 3 to rax and reaches directive 1, for every choice of the
undefined flags. `headline_ext_tzcnt_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.BitCount

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `bitCountProg` under the default hint. -/
def bitCountBytes : List (List Nat) :=
  [[0xF3, 0x48, 0x0F, 0xBC, 0xC1], [0xF3, 0x44, 0x0F, 0xBC, 0xCA], [0xF3, 0x49, 0x0F, 0xBD, 0xDF],
   [0xF3, 0x0F, 0xBD, 0xCE], [0xF3, 0x4D, 0x0F, 0xB8, 0xD3], [0xF3, 0x0F, 0xB8, 0xF8],
   [0x48, 0x0F, 0xBD, 0xD0], [0x45, 0x0F, 0xBD, 0xC4], [0x0F, 0xBD, 0xC0],
   [0xF3, 0x48, 0x0F, 0xBC, 0xE5], [0x66, 0xF3, 0x41, 0x0F, 0xBC, 0xC1],
   [0x66, 0xF3, 0x44, 0x0F, 0xBD, 0xF2], [0x66, 0xF3, 0x0F, 0xB8, 0xF7],
   [0x66, 0x45, 0x0F, 0xBD, 0xDC],
   [0xF3, 0x48, 0x0F, 0xBC, 0x43, 0x08], [0xF3, 0x4C, 0x0F, 0xBD, 0x4C, 0xCE, 0x10],
   [0xF3, 0x49, 0x0F, 0xB8, 0x14, 0x24], [0x4C, 0x0F, 0xBD, 0x5C, 0x7C, 0xF8],
   [0xF3, 0x41, 0x0F, 0xBC, 0x8D, 0x00, 0x01, 0x00, 0x00], [0xF3, 0x0F, 0xBD, 0x45, 0x00],
   [0xF3, 0x46, 0x0F, 0xB8, 0x04, 0xB2], [0x0F, 0xBD, 0x34, 0x18],
   [0x66, 0xF3, 0x0F, 0xBC, 0x57, 0x02], [0x66, 0xF3, 0x44, 0x0F, 0xBD, 0x54, 0x41, 0x06],
   [0x66, 0xF3, 0x0F, 0xB8, 0x03], [0x66, 0x43, 0x0F, 0xBD, 0x6C, 0xC7, 0x40]]

/-- `bitCountProg` at 0x401000, no GOT. -/
def bitCountImage : Image := ⟨0x401000, bitCountProg, bitCountBytes, []⟩

theorem bitCount_wf : bitCountImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem bitCountImage_check : bitCountImage.check = true := by decide +kernel

/-- The `Host` of `bitCountProg`. -/
@[instance_reducible] def bitCountHost : Host := bitCountImage.host bitCount_wf

section
attribute [local instance] bitCountHost

theorem bitCount_encodable : Encodable Enc.enc (fun _ => {}) :=
  bitCountImage.encodable bitCount_wf bitCountImage_check

theorem bitCountHost_progIn : ProgIn S_ext Host.prog := bitCountProg_progIn

private theorem bitCount_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64
      (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64)))) : Directive) := rfl

private theorem bitCount_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem bitCount_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `tzcnt rax, rcx` run: rcx = 8, at directive 0. -/
def startTzcnt : MachineState := ⟨{ regs := { rcx := 8 } }, Host.addrOf 0⟩

/-- `R` holds for the start state. -/
theorem tzcnt_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startTzcnt σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bitCount_encodable
    (bitCountImage.codeConsistent bitCount_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bitCount_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `tzcnt rax, rcx` from rcx = 8 writes 3 to rax. -/
theorem tzcntRax_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 3 ∧ s.pc = Host.addrOf 1)
      startTzcnt := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 3 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect bitCount_prog_0 rfl, tzcnt64_instrEffect]
  intro st
  refine ⟨⟨?_, bitCount_next_0⟩, ?_, ?_⟩
  · show (startTzcnt.data.regs.set64 .rax (startTzcnt.data.regs.get64 .rcx).ctz).get64 .rax = 3
    rw [get64_set64_self]; decide +kernel
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [bitCount_next_0]; exact bitCount_canonical 1 (by omega)
  · show Canonical ((startTzcnt.data.regs.set64 .rax _).get64 .rsp)
    rw [get64_set64_ne _ _ (by decide)]
    exact (by decide +kernel : Canonical (rspOf startTzcnt.data))

end

/-- `headline_ext` on `bitCountHost` from `startTzcnt`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 3 at directive 1. -/
theorem headline_ext_tzcnt_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := bitCountHost
    ∃ σ, R Enc.enc (fun _ => {}) startTzcnt σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 3 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := bitCountHost
  obtain ⟨σ, hR⟩ := tzcnt_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startTzcnt σ _ bitCountHost_progIn bitCount_encodable hR
      tzcntRax_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startTzcnt σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
