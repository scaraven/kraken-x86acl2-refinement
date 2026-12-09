import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.NarrowShift
import KrakenRefinement.Sim.Forms.NarrowShift.Kraken

/-!
# Stage S6 (`NarrowShift`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`narrowShiftHost` lays out `narrowShiftProg` (one instruction of each `S_narrowShift` form) at
0x401000 with the bytes the encoder emits under the default hint (`narrowShiftImage_check`, by
kernel evaluation):

```
0x401000  c0 f8 03            sar al, 3
0x401003  40 d2 fe            sar sil, cl
0x401006  41 d2 e1            shl r9b, cl
0x401009  d2 eb               shr bl, cl
0x40100b  66 c1 f8 09         sar ax, 9
0x40100f  66 41 d3 fa         sar r10w, cl
0x401013  66 d1 e2            shl dx, 1
0x401016  66 d3 e1            shl cx, cl
0x401019  66 c1 ee 11         shr si, 17
0x40101d  66 41 d3 eb         shr r11w, cl
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowShiftProg_progIn`),
`Encodable` (`narrowShift_encodable`), `R` for the start states (`rTotal`), and a Kraken run whose
step is not `False`:
* `sarCl8_first_step`: from `startSarCl8` (rsi = 0xffffffffffffff80, rcx = 0x1203: `cl` = 3,
  pc = directive 1), one step of `sar sil, cl` gives rsi = 0xfffffffffffffff0 (the sign copied
  into the top bits of `sil`, the upper 56 bits kept) at directive 2, for every value of the
  undefined AF and OF;
* `shr16_first_step`: from `startShr16` (rsi = 0x123456789abc8000, pc = directive 8), one step
  of `shr si, 17` (masked count 17, above the width) gives rsi = 0x123456789abc0000 at directive
  9, for every value of the undefined CF, AF and OF.
`headline_ext_sarCl8_witness` and `headline_ext_shr16_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.NarrowShift

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowShiftProg` under the default hint. -/
def narrowShiftBytes : List (List Nat) :=
  [[0xC0, 0xF8, 0x03], [0x40, 0xD2, 0xFE], [0x41, 0xD2, 0xE1], [0xD2, 0xEB],
   [0x66, 0xC1, 0xF8, 0x09], [0x66, 0x41, 0xD3, 0xFA], [0x66, 0xD1, 0xE2], [0x66, 0xD3, 0xE1],
   [0x66, 0xC1, 0xEE, 0x11], [0x66, 0x41, 0xD3, 0xEB]]

/-- `narrowShiftProg` at 0x401000, no GOT. -/
def narrowShiftImage : Image := ⟨0x401000, narrowShiftProg, narrowShiftBytes, []⟩

theorem narrowShift_wf : narrowShiftImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowShiftImage_check : narrowShiftImage.check = true := by decide +kernel

/-- The `Host` of `narrowShiftProg`. -/
@[instance_reducible] def narrowShiftHost : Host := narrowShiftImage.host narrowShift_wf

section
attribute [local instance] narrowShiftHost

theorem narrowShift_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowShiftImage.encodable narrowShift_wf narrowShiftImage_check

theorem narrowShiftHost_progIn : ProgIn S_ext Host.prog := narrowShiftProg_progIn

private theorem narrowShift_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W8 (.sar (.reg (.low .rsi .W8)) .cl)) :
      Directive) := rfl

private theorem narrowShift_prog_8 :
    Host.prog[8]? = some (.instr (.regular .W64 .W16 (.shr (.reg (.low .rsi .W16)) (scnt 17))) :
      Directive) := rfl

private theorem narrowShift_next_1 :
    Host.addrOf 1 + Int64.ofNat (Host.layout.instrSize 1) = Host.addrOf 2 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowShift_next_8 :
    Host.addrOf 8 + Int64.ofNat (Host.layout.instrSize 8) = Host.addrOf 9 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowShift_canonical (k : Nat) (hk : k ≤ 10) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide +kernel
  | _ + 11, h => exact absurd h (by omega)

/-- Kraken's start state for the `sar sil, cl` run: rsi = 0xffffffffffffff80, `cl` = 3, at
directive 1. -/
def startSarCl8 : MachineState :=
  ⟨{ regs := { rsi := 0xffffffffffffff80, rcx := 0x1203 } }, Host.addrOf 1⟩

/-- Kraken's start state for the `shr si, 17` run: rsi = 0x123456789abc8000, at directive 8. -/
def startShr16 : MachineState := ⟨{ regs := { rsi := 0x123456789abc8000 } }, Host.addrOf 8⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem narrowShift_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 10) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrowShift_encodable
    (narrowShiftImage.codeConsistent narrowShift_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrowShift_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `sar sil, cl` with `cl` = 3 from sil = 0x80, whatever AF and OF. -/
theorem sarCl8_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rsi = 0xfffffffffffffff0#64 ∧
      s.pc = Host.addrOf 2) startSarCl8 := by
  refine .step _ (fun s => s.data.regs.get64 .rsi = 0xfffffffffffffff0#64 ∧
    s.pc = Host.addrOf 2) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowShift_prog_1 rfl,
    sar8_eff_ge2 1 .W64 .rsi .cl startSarCl8.data _ (n := 3) (by decide +kernel) (by decide)]
  intro _ _
  refine ⟨⟨?_, narrowShift_next_1⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [narrowShift_next_1]; exact narrowShift_canonical 2 (by omega)
  · decide +kernel +revert

/-- Kraken: one step of `shr si, 17` from si = 0x8000, whatever CF, AF and OF. -/
theorem shr16_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rsi = 0x123456789abc0000#64 ∧
      s.pc = Host.addrOf 9) startShr16 := by
  refine .step _ (fun s => s.data.regs.get64 .rsi = 0x123456789abc0000#64 ∧
    s.pc = Host.addrOf 9) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowShift_prog_8 rfl,
    shr16_eff_big 8 .W64 .rsi (scnt 17) startShr16.data _ (n := 17) rfl (by decide)]
  intro _ _ _
  refine ⟨⟨?_, narrowShift_next_8⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [narrowShift_next_8]; exact narrowShift_canonical 9 (by omega)
  · decide +kernel +revert

end

/-- `headline_ext` on `narrowShiftHost` from `startSarCl8`: a model run of at least one step to a
state `R`-related to a Kraken state with rsi = 0xfffffffffffffff0 at directive 2. -/
theorem headline_ext_sarCl8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowShiftHost
    ∃ σ, R Enc.enc (fun _ => {}) startSarCl8 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rsi = 0xfffffffffffffff0#64 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowShiftHost
  obtain ⟨σ, hR⟩ := narrowShift_start_R hne { rsi := 0xffffffffffffff80, rcx := 0x1203 } 1
    (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrsi, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startSarCl8 σ _ narrowShiftHost_progIn
      narrowShift_encodable hR sarCl8_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrsi, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startSarCl8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrsi (by decide +kernel)

/-- `headline_ext` on `narrowShiftHost` from `startShr16`: a model run of at least one step to a
state `R`-related to a Kraken state with rsi = 0x123456789abc0000 at directive 9. -/
theorem headline_ext_shr16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowShiftHost
    ∃ σ, R Enc.enc (fun _ => {}) startShr16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rsi = 0x123456789abc0000#64 ∧
        s'.pc = Host.addrOf 9 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowShiftHost
  obtain ⟨σ, hR⟩ := narrowShift_start_R hne { rsi := 0x123456789abc8000 } 8 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrsi, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startShr16 σ _ narrowShiftHost_progIn
      narrowShift_encodable hR shr16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrsi, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startShr16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrsi (by decide +kernel)

end KrakenRefinement.Ext
