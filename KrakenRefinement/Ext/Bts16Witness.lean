import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Bts16

/-!
# Stage S3 (`Bts`): non-vacuity of `headline_ext` through the 16-bit forms (§2.3 (4))

`bts16Host` lays out `bts16Prog` at 0x401000 with the bytes the encoder emits under the default
hint (`bts16Image_check`, by kernel evaluation):

```
0x401000  66 0f ab c8           bts ax,cx        0x40100e  66 0f bb d3           btc bx,dx
0x401004  66 45 0f ab d1        bts r9w,r10w     0x401012  66 41 0f ba fb 13     btc r11w,0x13
0x401009  66 0f ba ea 0f        bts dx,0xf
```

The 5 directives cover every form of the batch, so `bts16Image_check` also shows that the encoder
accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`bts16Prog_progIn`), `Encodable`
(`bts16_encodable`), `R` for the start state (`rTotal`), and a Kraken run whose step is not
`False`: `bts16Ax_first_step`, from `startBts16Ax` (rax = 2^63, rcx = 31, pc = directive 0), one
step of `bts ax, cx` sets bit 15 of rax (31 mod 16) and keeps bit 63, reaching directive 1, for
every choice of the undefined flags. `headline_ext_bts16Ax_witness` applies `headline_ext` to it:
the model run ends in a state `R`-related to one with rax = 2^63 + 2^15.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Bts

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `bts16Prog` under the default hint. -/
def bts16Bytes : List (List Nat) :=
  [[0x66, 0x0F, 0xAB, 0xC8], [0x66, 0x45, 0x0F, 0xAB, 0xD1], [0x66, 0x0F, 0xBA, 0xEA, 0x0F],
   [0x66, 0x0F, 0xBB, 0xD3], [0x66, 0x41, 0x0F, 0xBA, 0xFB, 0x13]]

/-- `bts16Prog` at 0x401000, no GOT. -/
def bts16Image : Image := ⟨0x401000, bts16Prog, bts16Bytes, []⟩

theorem bts16_wf : bts16Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem bts16Image_check : bts16Image.check = true := by decide +kernel

/-- The `Host` of `bts16Prog`. -/
@[instance_reducible] def bts16Host : Host := bts16Image.host bts16_wf

section
attribute [local instance] bts16Host

theorem bts16_encodable : Encodable Enc.enc (fun _ => {}) :=
  bts16Image.encodable bts16_wf bts16Image_check

theorem bts16Host_progIn : ProgIn S_ext Host.prog := bts16Prog_progIn

private theorem bts16_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16
      (.bts (.low .rax .W16) (.reg (.low .rcx .W16)))) : Directive) := rfl

private theorem bts16_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem bts16_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `bts ax, cx` run: rax = 2^63, rcx = 31, at directive 0. -/
def startBts16Ax : MachineState :=
  ⟨{ regs := { rax := 0x8000000000000000, rcx := 31 } }, Host.addrOf 0⟩

/-- `R` holds for the start state. -/
theorem bts16_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBts16Ax σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bts16_encodable
    (bts16Image.codeConsistent bts16_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bts16_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `bts ax, cx` from rax = 2^63, rcx = 31 sets bit 15 of rax, keeping
bit 63. -/
theorem bts16Ax_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x8000000000008000#64 ∧
      s.pc = Host.addrOf 1) startBts16Ax := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x8000000000008000#64 ∧
      s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect bts16_prog_0 rfl, btsRR16_instrEffect]
  intro st
  refine ⟨⟨by simp only [get64_set64_self]; decide +kernel, bts16_next_0⟩, ?_, ?_⟩
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [bts16_next_0]; exact bts16_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (rspOf startBts16Ax.data))

end

/-- `headline_ext` on `bts16Host` from `startBts16Ax`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 2^63 + 2^15 at directive 1. -/
theorem headline_ext_bts16Ax_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := bts16Host
    ∃ σ, R Enc.enc (fun _ => {}) startBts16Ax σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x8000000000008000#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := bts16Host
  obtain ⟨σ, hR⟩ := bts16_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBts16Ax σ _ bts16Host_progIn bts16_encodable hR
      bts16Ax_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBts16Ax σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
