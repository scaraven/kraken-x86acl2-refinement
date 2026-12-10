import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Rot816X

/-!
# Stage P4 (round 4, `Rot816X`): non-vacuity of `headline_ext` through the new forms

`rot816XHost` lays out `rot816XProg` (one instruction of each `S_rot816X` form) at 0x401000 with
the bytes the encoder emits under the default hint (`rot816XImage_check`, by kernel evaluation):

```
0x401000  d2 c0               rol al, cl
0x401002  c0 cb 09            ror bl, 9
0x401005  d2 d2               rcl dl, cl
0x401007  40 c0 de 1f         rcr sil, 0x1f
0x40100b  66 c1 c0 2a         rol ax, 0x2a
0x40100f  66 41 d3 ca         ror r10w, cl
0x401013  66 c1 d2 12         rcl dx, 18
0x401017  66 d3 d9            rcr cx, cl
0x40101a  d2 c8               ror al, cl
0x40101c  c0 c3 3f            rol bl, 0x3f
0x40101f  41 c0 d1 0a         rcl r9b, 10
0x401023  d2 db               rcr bl, cl
0x401025  66 d3 c0            rol ax, cl
0x401028  66 c1 ca 11         ror dx, 17
0x40102c  66 d3 d1            rcl cx, cl
0x40102f  66 41 c1 da 30      rcr r10w, 0x30
```

Every premise of `headline_ext` holds on it, with a Kraken run whose step is not `False`, at a
count above the rotation width (the cells issue I-6 blocked):
* `rolcl8_first_step`: from `startRolCl8` (rax = 0xffffffffffffff81, rcx = 9, pc = directive 0),
  one step of `rol al, cl` gives rax = 0xffffffffffffff03 at directive 1, for every OF;
* `ror8x_first_step`: from `startRor8X` (rbx = 0xffffffffffffff01, pc = directive 1), one step of
  `ror bl, 9` gives rbx = 0xffffffffffffff80 at directive 2, for every OF.
`headline_ext_rolcl8_witness` and `headline_ext_ror8x_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rot816XProg` under the default hint. -/
def rot816XBytes : List (List Nat) :=
  [[0xD2, 0xC0], [0xC0, 0xCB, 0x09], [0xD2, 0xD2], [0x40, 0xC0, 0xDE, 0x1F],
   [0x66, 0xC1, 0xC0, 0x2A], [0x66, 0x41, 0xD3, 0xCA], [0x66, 0xC1, 0xD2, 0x12],
   [0x66, 0xD3, 0xD9], [0xD2, 0xC8], [0xC0, 0xC3, 0x3F], [0x41, 0xC0, 0xD1, 0x0A],
   [0xD2, 0xDB], [0x66, 0xD3, 0xC0], [0x66, 0xC1, 0xCA, 0x11], [0x66, 0xD3, 0xD1],
   [0x66, 0x41, 0xC1, 0xDA, 0x30]]

/-- `rot816XProg` at 0x401000, no GOT. -/
def rot816XImage : Image := ⟨0x401000, rot816XProg, rot816XBytes, []⟩

theorem rot816X_wf : rot816XImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rot816XImage_check : rot816XImage.check = true := by decide +kernel

/-- The `Host` of `rot816XProg`. -/
@[instance_reducible] def rot816XHost : Host := rot816XImage.host rot816X_wf

section
attribute [local instance] rot816XHost

theorem rot816X_encodable : Encodable Enc.enc (fun _ => {}) :=
  rot816XImage.encodable rot816X_wf rot816XImage_check

theorem rot816XHost_progIn : ProgIn S_ext Host.prog := rot816XProg_progIn

private theorem rot816X_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.rol (.reg (.low .rax .W8)) .cl)) :
      Directive) := rfl

private theorem rot816X_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W8 (.ror (.reg (.low .rbx .W8)) (rcnt 9))) :
      Directive) := rfl

private theorem rot816X_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rot816X_next_1 :
    Host.addrOf 1 + Int64.ofNat (Host.layout.instrSize 1) = Host.addrOf 2 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rot816X_canonical (k : Nat) (hk : k ≤ 2) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel
  | _ + 3, h => exact absurd h (by omega)

/-- Kraken's start state for the `rol al, cl` run: rax = 0xffffffffffffff81, rcx = 9, at
directive 0. -/
def startRolCl8 : MachineState :=
  ⟨{ regs := { rax := 0xffffffffffffff81, rcx := 9 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `ror bl, 9` run: rbx = 0xffffffffffffff01, at directive 1. -/
def startRor8X : MachineState := ⟨{ regs := { rbx := 0xffffffffffffff01 } }, Host.addrOf 1⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem rot816X_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 2) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rot816X_encodable
    (rot816XImage.codeConsistent rot816X_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (rot816X_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `rol al, cl` from rax = 0xffffffffffffff81, rcx = 9, whatever OF. -/
theorem rolcl8_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0xffffffffffffff03#64 ∧
      s.pc = Host.addrOf 1) startRolCl8 := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0xffffffffffffff03#64 ∧
    s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rot816X_prog_0 rfl,
    rol8_eff_ge2 0 .W64 .rax .cl startRolCl8.data _ (n := 9) (by decide +kernel) (by decide)]
  intro _
  refine ⟨⟨?_, rot816X_next_0⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [rot816X_next_0]; exact rot816X_canonical 1 (by omega)
  · decide +kernel +revert

/-- Kraken: one step of `ror bl, 9` from rbx = 0xffffffffffffff01, whatever OF. -/
theorem ror8x_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
      s.pc = Host.addrOf 2) startRor8X := by
  refine .step _ (fun s => s.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
    s.pc = Host.addrOf 2) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rot816X_prog_1 rfl,
    ror8_eff_ge2 1 .W64 .rbx (rcnt 9) startRor8X.data _ (n := 9) rfl (by decide)]
  intro _
  refine ⟨⟨?_, rot816X_next_1⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [rot816X_next_1]; exact rot816X_canonical 2 (by omega)
  · decide +kernel +revert

end

/-- `headline_ext` on `rot816XHost` from `startRolCl8`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0xffffffffffffff03 at directive 1. -/
theorem headline_ext_rolcl8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rot816XHost
    ∃ σ, R Enc.enc (fun _ => {}) startRolCl8 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0xffffffffffffff03#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rot816XHost
  obtain ⟨σ, hR⟩ := rot816X_start_R hne { rax := 0xffffffffffffff81, rcx := 9 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRolCl8 σ _ rot816XHost_progIn rot816X_encodable hR
      rolcl8_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRolCl8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `rot816XHost` from `startRor8X`: a model run of at least one step to a
state `R`-related to a Kraken state with rbx = 0xffffffffffffff80 at directive 2. -/
theorem headline_ext_ror8x_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rot816XHost
    ∃ σ, R Enc.enc (fun _ => {}) startRor8X σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rot816XHost
  obtain ⟨σ, hR⟩ := rot816X_start_R hne { rbx := 0xffffffffffffff01 } 1 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrbx, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRor8X σ _ rot816XHost_progIn rot816X_encodable hR
      ror8x_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrbx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRor8X σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrbx (by decide +kernel)

end KrakenRefinement.Ext
