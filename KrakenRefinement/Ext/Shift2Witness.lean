import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Shift2

/-!
# Stage E3 (`Shift2`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`shift2Host` lays out `shift2Prog` (one instruction of each `S_shift2` form) at 0x401000 with
the bytes the encoder emits under the default hint (`shift2Image_check`, by kernel evaluation):

```
0x401000  48 c1 f8 04      sar rax, 4
0x401004  49 d3 f9         sar r9, cl
0x401007  48 d1 cb         ror rbx, 1
0x40100a  48 d3 ca         ror rdx, cl
0x40100d  48 d3 c6         rol rsi, cl
0x401010  48 0f a4 d8 03   shld rax, rbx, 3
0x401015  4d 0f a5 da      shld r10, r11, cl
0x401019  48 0f ac d1 07   shrd rcx, rdx, 7
0x40101e  c1 f8 02         sar eax, 2
0x401021  41 d3 f8         sar r8d, cl
0x401024  c1 c9 09         ror ecx, 9
0x401027  d3 cf            ror edi, cl
0x401029  d3 c3            rol ebx, cl
0x40102b  d3 e2            shl edx, cl
0x40102d  41 d3 ec         shr r12d, cl
0x401030  0f a4 c8 05      shld eax, ecx, 5
0x401034  41 0f a5 c1      shld r9d, eax, cl
0x401038  44 0f ac d2 06   shrd edx, r10d, 6
0x40103d  0f ad de         shrd esi, ebx, cl
0x401040  48 d1 d0         rcl rax, 1
0x401043  49 d3 d5         rcl r13, cl
0x401046  48 c1 db 03      rcr rbx, 3
0x40104a  48 d3 d9         rcr rcx, cl
0x40104d  c1 d2 02         rcl edx, 2
0x401050  d3 d6            rcl esi, cl
0x401052  41 d1 db         rcr r11d, 1
0x401055  d3 df            rcr edi, cl
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`shift2Prog_progIn`, from the
classifier), `Encodable` (`shift2_encodable`), `R` for the start states (`rTotal`), and a Kraken
run whose step is not `False`:
* `sar_first_step` (A-4): from `startSar` (rax = -64, pc = directive 0), one step of
  `sar rax, 4` gives rax = -4 at directive 1, for every value of the two undefined flags;
* `rcl_first_step` (A-5): from `startRcl` (rax = 2^63 + 1, CF = 0, pc = directive 19), one step
  of `rcl rax, 1` gives rax = 2 and CF = 1 at directive 20.
`headline_ext_sar_witness` and `headline_ext_rcl_witness` apply `headline_ext` to them: a model
run of at least one step to a state `R`-related to a Kraken state with those values.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `shift2Prog` under the default hint. -/
def shift2Bytes : List (List Nat) :=
  [[0x48, 0xC1, 0xF8, 0x04], [0x49, 0xD3, 0xF9], [0x48, 0xD1, 0xCB], [0x48, 0xD3, 0xCA],
   [0x48, 0xD3, 0xC6], [0x48, 0x0F, 0xA4, 0xD8, 0x03], [0x4D, 0x0F, 0xA5, 0xDA],
   [0x48, 0x0F, 0xAC, 0xD1, 0x07], [0xC1, 0xF8, 0x02], [0x41, 0xD3, 0xF8], [0xC1, 0xC9, 0x09],
   [0xD3, 0xCF], [0xD3, 0xC3], [0xD3, 0xE2], [0x41, 0xD3, 0xEC], [0x0F, 0xA4, 0xC8, 0x05],
   [0x41, 0x0F, 0xA5, 0xC1], [0x44, 0x0F, 0xAC, 0xD2, 0x06], [0x0F, 0xAD, 0xDE],
   [0x48, 0xD1, 0xD0], [0x49, 0xD3, 0xD5], [0x48, 0xC1, 0xDB, 0x03], [0x48, 0xD3, 0xD9],
   [0xC1, 0xD2, 0x02], [0xD3, 0xD6], [0x41, 0xD1, 0xDB], [0xD3, 0xDF]]

/-- `shift2Prog` at 0x401000, no GOT. -/
def shift2Image : Image := ⟨0x401000, shift2Prog, shift2Bytes, []⟩

theorem shift2_noWrap : shift2Image.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem shift2Image_check : shift2Image.check = true := by decide +kernel

/-- The `Host` of `shift2Prog`. -/
@[instance_reducible] def shift2Host : Host := shift2Image.host shift2_noWrap

section
attribute [local instance] shift2Host

theorem shift2_encodable : Encodable Enc.enc (fun _ => {}) :=
  shift2Image.encodable shift2_noWrap shift2Image_check

theorem shift2Host_progIn : ProgIn S_ext Host.prog := shift2Prog_progIn

private theorem shift2_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.sar (.reg (.low .rax .W64)) (cnt 4))) :
      Directive) := rfl

private theorem shift2_prog_19 :
    Host.prog[19]? = some (.instr (.regular .W64 .W64 (.rcl (.reg (.low .rax .W64)) (cnt 1))) :
      Directive) := rfl

private theorem shift2_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem shift2_next_19 :
    Host.addrOf 19 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 19) = Host.addrOf 20 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem shift2_canonical (k : Nat) (hk : k ≤ 27) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ => decide +kernel
  | _ + 28, h => exact absurd h (by omega)

/-- Kraken's start state for the `sar` run: rax = -64, at directive 0. -/
def startSar : MachineState := ⟨{ regs := { rax := -64 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `rcl` run: rax = 2^63 + 1, CF = 0, at directive 19. -/
def startRcl : MachineState := ⟨{ regs := { rax := 0x8000000000000001 } }, Host.addrOf 19⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem shift2_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 27) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne shift2_encodable (shift2Image.codeConsistent shift2_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (shift2_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `sar rax, 4` from rax = -64, whatever the undefined flags. -/
theorem sar_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = -4#64 ∧ s.pc = Host.addrOf 1)
      startSar := by
  refine .step _ (fun s => s.data.regs.get64 .rax = -4#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect shift2_prog_0 rfl,
    sar_eff_ge2 0 .W64 .rax (cnt 4) startSar.data _ (n := 4) rfl (by decide)]
  intro _ _
  refine ⟨⟨?_, shift2_next_0⟩, ?_, ?_⟩
  · decide +kernel +revert
  · dsimp only
    rw [shift2_next_0]; exact shift2_canonical 1 (by omega)
  · decide +kernel +revert

/-- Kraken: one step of `rcl rax, 1` from rax = 2^63 + 1 with CF = 0. -/
theorem rcl_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 2#64 ∧ s.data.status.cf = true ∧
      s.pc = Host.addrOf 20) startRcl := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 2#64 ∧ s.data.status.cf = true ∧
    s.pc = Host.addrOf 20) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect shift2_prog_19 rfl,
    rcl_eff_one 19 .W64 .rax (cnt 1) startRcl.data _ (n := 1) rfl rfl]
  refine ⟨⟨?_, ?_, shift2_next_19⟩, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · dsimp only
    rw [shift2_next_19]; exact shift2_canonical 20 (by omega)
  · decide +kernel

end

/-- `headline_ext` on `shift2Host` from `startSar`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = -4 at directive 1. -/
theorem headline_ext_sar_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := shift2Host
    ∃ σ, R Enc.enc (fun _ => {}) startSar σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = -4#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := shift2Host
  obtain ⟨σ, hR⟩ := shift2_start_R hne { rax := -64 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startSar σ _ shift2Host_progIn shift2_encodable hR
      sar_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startSar σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `shift2Host` from `startRcl`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 2 and CF = 1 at directive 20. -/
theorem headline_ext_rcl_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := shift2Host
    ∃ σ, R Enc.enc (fun _ => {}) startRcl σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 2#64 ∧
        s'.data.status.cf = true ∧ s'.pc = Host.addrOf 20 ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := shift2Host
  obtain ⟨σ, hR⟩ := shift2_start_R hne { rax := 0x8000000000000001 } 19 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRcl σ _ shift2Host_progIn shift2_encodable hR
      rcl_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRcl σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
