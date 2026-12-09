import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.NarrowCarry

/-!
# Stage S6 (`NarrowCarry`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`narrowCarryHost` lays out `narrowCarryProg` (one instruction of each `S_narrowCarry` cell) at
0x401000 with the bytes the encoder emits under the default hint (`narrowCarryImage_check`, by
kernel evaluation):

```
0x401000  10 fc               adc ah, bh
0x401002  44 18 ce            sbb sil, r9b
0x401005  66 41 11 d1         adc r9w, dx
0x401009  66 19 c8            sbb ax, cx
0x40100c  14 12               adc al, 0x12
0x40100e  80 df 80            sbb bh, 0x80
0x401011  66 15 34 12         adc ax, 0x1234
0x401015  66 41 83 da fe      sbb r10w, -2
0x40101a  66 81 d6 34 12      adc si, 0x1234
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowCarryProg_progIn`),
`Encodable` (`narrowCarry_encodable`), `R` for the start states (`rTotal`), and a Kraken run whose
step is not `False`:
* `adcHigh_first_step`: from `startAdcHigh` (CF = 1, ah = 0x7f, bh = 0x80, directive 0), one step
  of `adc ah, bh` gives rax = 0x1111111111110022 (ah = 0x7f + 0x80 + 1 mod 256 = 0, the other bytes
  kept) and CF = 1 at directive 1;
* `sbbShort_first_step`: from `startSbbShort` (CF = 1, r10w = 5, directive 7), one step of
  `sbb r10w, -2` gives r10 = 0xaaaaaaaaaaaa0006 (5 - 0xfffe - 1 mod 2^16) and CF = 1 at
  directive 8.
`headline_ext_adcHigh_witness` and `headline_ext_sbbShort_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.NarrowCarry

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowCarryProg` under the default hint. -/
def narrowCarryBytes : List (List Nat) :=
  [[0x10, 0xFC], [0x44, 0x18, 0xCE], [0x66, 0x41, 0x11, 0xD1], [0x66, 0x19, 0xC8], [0x14, 0x12],
   [0x80, 0xDF, 0x80], [0x66, 0x15, 0x34, 0x12], [0x66, 0x41, 0x83, 0xDA, 0xFE],
   [0x66, 0x81, 0xD6, 0x34, 0x12]]

/-- `narrowCarryProg` at 0x401000, no GOT. -/
def narrowCarryImage : Image := ⟨0x401000, narrowCarryProg, narrowCarryBytes, []⟩

theorem narrowCarry_wf : narrowCarryImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowCarryImage_check : narrowCarryImage.check = true := by decide +kernel

/-- The `Host` of `narrowCarryProg`. -/
@[instance_reducible] def narrowCarryHost : Host := narrowCarryImage.host narrowCarry_wf

section
attribute [local instance] narrowCarryHost

theorem narrowCarry_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowCarryImage.encodable narrowCarry_wf narrowCarryImage_check

theorem narrowCarryHost_progIn : ProgIn S_ext Host.prog := narrowCarryProg_progIn

private theorem narrowCarry_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.adc (.reg .ah) (.regOrMem (.reg .bh)))) :
      Directive) := rfl

private theorem narrowCarry_prog_7 :
    Host.prog[7]? = some (.instr (.regular .W64 .W16 (.sbb (.reg (.low .r10 .W16)) (cimm (-2)))) :
      Directive) := rfl

private theorem narrowCarry_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowCarry_next_7 :
    Host.addrOf 7 + Int64.ofNat (Host.layout.instrSize 7) = Host.addrOf 8 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowCarry_canonical (k : Nat) (hk : k ≤ 9) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide +kernel
  | _ + 10, h => exact absurd h (by omega)

/-- The status with only CF set. -/
abbrev cfSet : StatusFlags := ⟨true, false, false, false, false, false⟩

/-- Kraken's start state for the `adc ah, bh` run: CF = 1, ah = 0x7f, bh = 0x80, directive 0. -/
def startAdcHigh : MachineState :=
  ⟨{ regs := { rax := 0x1111111111117f22, rbx := 0x2222222222228033 }, status := cfSet },
    Host.addrOf 0⟩

/-- Kraken's start state for the `sbb r10w, -2` run: CF = 1, r10w = 5, directive 7. -/
def startSbbShort : MachineState :=
  ⟨{ regs := { r10 := 0xaaaaaaaaaaaa0005 }, status := cfSet }, Host.addrOf 7⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem narrowCarry_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 9) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, status := st }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrowCarry_encodable
    (narrowCarryImage.codeConsistent narrowCarry_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrowCarry_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `adc ah, bh` with CF = 1 from ah = 0x7f, bh = 0x80. -/
theorem adcHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111110022#64 ∧
      s.data.status.cf = true ∧ s.pc = Host.addrOf 1) startAdcHigh := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111110022#64 ∧
    s.data.status.cf = true ∧ s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowCarry_prog_0 rfl]
  refine (crr_instrEffect 0 .W64 .adc .ah .bh startAdcHigh.data _).2 ⟨⟨?_, ?_, narrowCarry_next_0⟩,
    ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · dsimp only [cNext]
    rw [narrowCarry_next_0]; exact narrowCarry_canonical 1 (by omega)
  · decide +kernel

/-- Kraken: one step of `sbb r10w, -2` with CF = 1 from r10w = 5. -/
theorem sbbShort_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .r10 = 0xaaaaaaaaaaaa0006#64 ∧
      s.data.status.cf = true ∧ s.pc = Host.addrOf 8) startSbbShort := by
  refine .step _ (fun s => s.data.regs.get64 .r10 = 0xaaaaaaaaaaaa0006#64 ∧
    s.data.status.cf = true ∧ s.pc = Host.addrOf 8) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowCarry_prog_7 rfl]
  refine (cri_instrEffect 7 .W64 .sbb (.low .r10 .W16) (.int64 (-2)) startSbbShort.data _).2
    ⟨⟨?_, ?_, narrowCarry_next_7⟩, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · dsimp only [cNext]
    rw [narrowCarry_next_7]; exact narrowCarry_canonical 8 (by omega)
  · decide +kernel

end

/-- `headline_ext` on `narrowCarryHost` from `startAdcHigh`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0x1111111111110022 and CF = 1 at directive 1. -/
theorem headline_ext_adcHigh_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowCarryHost
    ∃ σ, R Enc.enc (fun _ => {}) startAdcHigh σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111110022#64 ∧
        s'.data.status.cf = true ∧ s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowCarryHost
  obtain ⟨σ, hR⟩ := narrowCarry_start_R hne { rax := 0x1111111111117f22, rbx := 0x2222222222228033 }
    cfSet 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startAdcHigh σ _ narrowCarryHost_progIn
      narrowCarry_encodable hR adcHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startAdcHigh σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `narrowCarryHost` from `startSbbShort`: a model run of at least one step to
a state `R`-related to a Kraken state with r10 = 0xaaaaaaaaaaaa0006 and CF = 1 at directive 8. -/
theorem headline_ext_sbbShort_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowCarryHost
    ∃ σ, R Enc.enc (fun _ => {}) startSbbShort σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .r10 = 0xaaaaaaaaaaaa0006#64 ∧
        s'.data.status.cf = true ∧ s'.pc = Host.addrOf 8 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowCarryHost
  obtain ⟨σ, hR⟩ := narrowCarry_start_R hne { r10 := 0xaaaaaaaaaaaa0005 } cfSet 7 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hr10, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startSbbShort σ _ narrowCarryHost_progIn
      narrowCarry_encodable hR sbbShort_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr10, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startSbbShort σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr10 (by decide +kernel)

end KrakenRefinement.Ext
