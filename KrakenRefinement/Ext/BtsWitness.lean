import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Bts

/-!
# Stage S3 (`Bts`): non-vacuity of `headline_ext` through the new forms (§2.3 (4))

`btsHost` lays out `btsProg` at 0x401000 with the bytes the encoder emits under the default hint
(`btsImage_check`, by kernel evaluation; the 33 bytes equal GNU `as` output):

```
0x401000  48 0f ab c8        bts rax,rcx       0x401011  48 0f bb d3        btc rbx,rdx
0x401004  45 0f ab d1        bts r9d,r10d      0x401015  0f bb fe           btc esi,edi
0x401008  49 0f ba e8 3f     bts r8,0x3f       0x401018  49 0f ba fb 46     btc r11,0x46
0x40100d  0f ba ea 1f        bts edx,0x1f      0x40101d  0f ba f9 00        btc ecx,0x0
```

The 8 directives cover every form of the batch, so `btsImage_check` also shows that the encoder
accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`btsProg_progIn`), `Encodable`
(`bts_encodable`), `R` for the start state (`rTotal`), and a Kraken run whose step is not `False`:
`btsRax_first_step`, from `startBtsRax` (rax = 0, rcx = 127, pc = directive 0), one step of
`bts rax, rcx` sets bit 63 of rax (127 mod 64) and reaches directive 1, for every choice of the
undefined flags. `headline_ext_btsRax_witness` applies `headline_ext` to it: the model run ends
in a state `R`-related to one with rax = 2^63. `btcR11_first_step` and
`headline_ext_btcR11_witness` do the same through `btc r11, 0x46` (an immediate form, directive 6)
from r11 = 0xff: bit 6 (70 mod 64) is cleared, r11 = 0xbf.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Bts

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `btsProg` under the default hint. -/
def btsBytes : List (List Nat) :=
  [[0x48, 0x0F, 0xAB, 0xC8], [0x45, 0x0F, 0xAB, 0xD1], [0x49, 0x0F, 0xBA, 0xE8, 0x3F],
   [0x0F, 0xBA, 0xEA, 0x1F], [0x48, 0x0F, 0xBB, 0xD3], [0x0F, 0xBB, 0xFE],
   [0x49, 0x0F, 0xBA, 0xFB, 0x46], [0x0F, 0xBA, 0xF9, 0x00]]

/-- `btsProg` at 0x401000, no GOT. -/
def btsImage : Image := ⟨0x401000, btsProg, btsBytes, []⟩

theorem bts_wf : btsImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem btsImage_check : btsImage.check = true := by decide +kernel

/-- The `Host` of `btsProg`. -/
@[instance_reducible] def btsHost : Host := btsImage.host bts_wf

section
attribute [local instance] btsHost

theorem bts_encodable : Encodable Enc.enc (fun _ => {}) :=
  btsImage.encodable bts_wf btsImage_check

theorem btsHost_progIn : ProgIn S_ext Host.prog := btsProg_progIn

private theorem bts_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64
      (.bts (.low .rax .W64) (.reg (.low .rcx .W64)))) : Directive) := rfl

private theorem bts_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem bts_prog_6 :
    Host.prog[6]? = some (.instr (.regular .W64 .W64
      (.btc (.reg (.low .r11 .W64)) (.imm (.int64 70)))) : Directive) := rfl

private theorem bts_next_6 :
    Host.addrOf 6 + Int64.ofNat (Host.layout.instrSize 6) = Host.addrOf 7 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem bts_canonical (k : Nat) (hk : k ≤ 7) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +kernel
  | _ + 8, h => exact absurd h (by omega)

/-- Kraken's start state for the `bts rax, rcx` run: rax = 0, rcx = 127, at directive 0. -/
def startBtsRax : MachineState := ⟨{ regs := { rax := 0, rcx := 127 } }, Host.addrOf 0⟩

/-- `R` holds for the start state. -/
theorem bts_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBtsRax σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bts_encodable
    (btsImage.codeConsistent bts_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bts_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `bts rax, rcx` from rax = 0, rcx = 127 sets bit 63 of rax. -/
theorem btsRax_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x8000000000000000#64 ∧
      s.pc = Host.addrOf 1) startBtsRax := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x8000000000000000#64 ∧
      s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect bts_prog_0 rfl, btsRR64_instrEffect]
  intro st
  refine ⟨⟨by simp only [get64_set64_self]; decide +kernel, bts_next_0⟩, ?_, ?_⟩
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [bts_next_0]; exact bts_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (rspOf startBtsRax.data))

/-- Kraken's start state for the `btc r11, 0x46` run: r11 = 0xff, at directive 6. -/
def startBtcR11 : MachineState := ⟨{ regs := { r11 := 0xff } }, Host.addrOf 6⟩

/-- `R` holds for the `btc` start state. -/
theorem btc_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBtcR11 σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bts_encodable
    (btsImage.codeConsistent bts_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bts_canonical 6 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `btc r11, 0x46` from r11 = 0xff clears bit 6 (70 mod 64) of r11. -/
theorem btcR11_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .r11 = 0xbf#64 ∧
      s.pc = Host.addrOf 7) startBtcR11 := by
  refine .step _ (fun s => s.data.regs.get64 .r11 = 0xbf#64 ∧
      s.pc = Host.addrOf 7) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect bts_prog_6 rfl, btcRI64_instrEffect]
  intro st
  refine ⟨⟨by simp only [get64_set64_self]; decide +kernel, bts_next_6⟩, ?_, ?_⟩
  · show Canonical (Host.addrOf 6 + _).toBitVec
    rw [bts_next_6]; exact bts_canonical 7 (by omega)
  · exact (by decide +kernel : Canonical (rspOf startBtcR11.data))

end

/-- `headline_ext` on `btsHost` from `startBtsRax`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 2^63 at directive 1. -/
theorem headline_ext_btsRax_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := btsHost
    ∃ σ, R Enc.enc (fun _ => {}) startBtsRax σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x8000000000000000#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := btsHost
  obtain ⟨σ, hR⟩ := bts_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBtsRax σ _ btsHost_progIn bts_encodable hR
      btsRax_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBtsRax σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `btsHost` from `startBtcR11`: a model run of at least one step to a
state `R`-related to a Kraken state with r11 = 0xbf at directive 7. -/
theorem headline_ext_btcR11_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := btsHost
    ∃ σ, R Enc.enc (fun _ => {}) startBtcR11 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .r11 = 0xbf#64 ∧
        s'.pc = Host.addrOf 7 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := btsHost
  obtain ⟨σ, hR⟩ := btc_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr11, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBtcR11 σ _ btsHost_progIn bts_encodable hR
      btcR11_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr11, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBtcR11 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr11 (by decide +kernel)

end KrakenRefinement.Ext
