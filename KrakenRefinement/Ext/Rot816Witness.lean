import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Rot816

/-!
# Stage E7 (`Rot816`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`rot816Host` lays out `rot816Prog` (one instruction of each `S_rot816` form) at 0x401000 with
the bytes the encoder emits under the default hint (`rot816Image_check`, by kernel evaluation):

```
0x401000  c0 c0 08            rol al, 8
0x401003  40 d0 ce            ror sil, 1
0x401006  41 c0 d1 09         rcl r9b, 9
0x40100a  c0 db 02            rcr bl, 2
0x40100d  66 c1 c0 10         rol ax, 16
0x401011  66 41 c1 ca 03      ror r10w, 3
0x401016  66 c1 d2 11         rcl dx, 17
0x40101a  66 d1 d9            rcr cx, 1
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rot816Prog_progIn`, from the
classifier), `Encodable` (`rot816_encodable`), `R` for the start states (`rTotal`), and a Kraken
run whose step is not `False`:
* `rcr8_first_step`: from `startRcr8` (rbx = 0xffffffffffffff01, CF = 0, pc = directive 3), one
  step of `rcr bl, 2` gives rbx = 0xffffffffffffff80 (the upper 56 bits kept) at directive 4,
  for every value of the undefined OF;
* `ror16_first_step`: from `startRor16` (r10 = 0xaaaa000000000001, pc = directive 5), one step of
  `ror r10w, 3` gives r10 = 0xaaaa000000002000 at directive 6, for every value of OF.
`headline_ext_rcr8_witness` and `headline_ext_ror16_witness` apply `headline_ext` to them: a
model run of at least one step to a state `R`-related to a Kraken state with those values.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rot816Prog` under the default hint. -/
def rot816Bytes : List (List Nat) :=
  [[0xC0, 0xC0, 0x08], [0x40, 0xD0, 0xCE], [0x41, 0xC0, 0xD1, 0x09], [0xC0, 0xDB, 0x02],
   [0x66, 0xC1, 0xC0, 0x10], [0x66, 0x41, 0xC1, 0xCA, 0x03], [0x66, 0xC1, 0xD2, 0x11],
   [0x66, 0xD1, 0xD9]]

/-- `rot816Prog` at 0x401000, no GOT. -/
def rot816Image : Image := ⟨0x401000, rot816Prog, rot816Bytes, []⟩

theorem rot816_noWrap : rot816Image.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rot816Image_check : rot816Image.check = true := by decide +kernel

/-- The `Host` of `rot816Prog`. -/
@[instance_reducible] def rot816Host : Host := rot816Image.host rot816_noWrap

section
attribute [local instance] rot816Host

theorem rot816_encodable : Encodable Enc.enc (fun _ => {}) :=
  rot816Image.encodable rot816_noWrap rot816Image_check

theorem rot816Host_progIn : ProgIn S_ext Host.prog := rot816Prog_progIn

private theorem rot816_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W8 (.rcr (.reg (.low .rbx .W8)) (rcnt 2))) :
      Directive) := rfl

private theorem rot816_prog_5 :
    Host.prog[5]? = some (.instr (.regular .W64 .W16 (.ror (.reg (.low .r10 .W16)) (rcnt 3))) :
      Directive) := rfl

private theorem rot816_next_3 :
    Host.addrOf 3 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 3) = Host.addrOf 4 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rot816_next_5 :
    Host.addrOf 5 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 5) = Host.addrOf 6 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem rot816_canonical (k : Nat) (hk : k ≤ 8) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel
  | _ + 9, h => exact absurd h (by omega)

/-- Kraken's start state for the `rcr bl, 2` run: rbx = 0xffffffffffffff01, CF = 0, at
directive 3. -/
def startRcr8 : MachineState := ⟨{ regs := { rbx := 0xffffffffffffff01 } }, Host.addrOf 3⟩

/-- Kraken's start state for the `ror r10w, 3` run: r10 = 0xaaaa000000000001, at directive 5. -/
def startRor16 : MachineState := ⟨{ regs := { r10 := 0xaaaa000000000001 } }, Host.addrOf 5⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem rot816_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 8) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rot816_encodable (rot816Image.codeConsistent rot816_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (rot816_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `rcr bl, 2` from rbx = 0xffffffffffffff01 with CF = 0, whatever OF. -/
theorem rcr8_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
      s.pc = Host.addrOf 4) startRcr8 := by
  refine .step _ (fun s => s.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
    s.pc = Host.addrOf 4) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rot816_prog_3 rfl,
    rcr8_eff_ge2 3 .W64 .rbx (rcnt 2) startRcr8.data _ (n := 2) rfl (by decide)]
  intro _
  refine ⟨⟨?_, rot816_next_3⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [rot816_next_3]; exact rot816_canonical 4 (by omega)
  · decide +kernel +revert

/-- Kraken: one step of `ror r10w, 3` from r10 = 0xaaaa000000000001, whatever OF. -/
theorem ror16_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .r10 = 0xaaaa000000002000#64 ∧
      s.pc = Host.addrOf 6) startRor16 := by
  refine .step _ (fun s => s.data.regs.get64 .r10 = 0xaaaa000000002000#64 ∧
    s.pc = Host.addrOf 6) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect rot816_prog_5 rfl,
    ror16_eff_ge2 5 .W64 .r10 (rcnt 3) startRor16.data _ (n := 3) rfl (by decide)]
  intro _
  refine ⟨⟨?_, rot816_next_5⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [rot816_next_5]; exact rot816_canonical 6 (by omega)
  · decide +kernel +revert

end

/-- `headline_ext` on `rot816Host` from `startRcr8`: a model run of at least one step to a state
`R`-related to a Kraken state with rbx = 0xffffffffffffff80 at directive 4. -/
theorem headline_ext_rcr8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rot816Host
    ∃ σ, R Enc.enc (fun _ => {}) startRcr8 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rbx = 0xffffffffffffff80#64 ∧
        s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rot816Host
  obtain ⟨σ, hR⟩ := rot816_start_R hne { rbx := 0xffffffffffffff01 } 3 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrbx, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRcr8 σ _ rot816Host_progIn rot816_encodable hR
      rcr8_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrbx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRcr8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrbx (by decide +kernel)

/-- `headline_ext` on `rot816Host` from `startRor16`: a model run of at least one step to a state
`R`-related to a Kraken state with r10 = 0xaaaa000000002000 at directive 6. -/
theorem headline_ext_ror16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rot816Host
    ∃ σ, R Enc.enc (fun _ => {}) startRor16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .r10 = 0xaaaa000000002000#64 ∧
        s'.pc = Host.addrOf 6 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rot816Host
  obtain ⟨σ, hR⟩ := rot816_start_R hne { r10 := 0xaaaa000000000001 } 5 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hr10, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRor16 σ _ rot816Host_progIn rot816_encodable hR
      ror16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr10, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRor16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr10 (by decide +kernel)

end KrakenRefinement.Ext
