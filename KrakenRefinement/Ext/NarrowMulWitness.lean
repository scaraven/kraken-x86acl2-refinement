import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.NarrowMul

/-!
# Stage S6 (`NarrowMul`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`narrowMulHost` lays out `narrowMulProg` (one instruction of each `S_narrowMul` cell, and `imul dx`)
at 0x401000 with the bytes the encoder emits under the default hint (`narrowMulImage_check`, by
kernel evaluation; GNU `as` emits the same bytes for these five lines):

```
0x401000  f6 e4               mul ah
0x401002  41 f6 e9            imul r9b
0x401005  66 f7 e6            mul si
0x401008  66 41 f7 ea         imul r10w
0x40100c  66 f7 ea            imul dx
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowMulProg_progIn`),
`Encodable` (`narrowMul_encodable`), `R` for the start states (`rTotal`), and a Kraken run whose
step is not `False`:
* `mulHigh_first_step`: from `startMulHigh` (al = 0xff, ah = 0x10, directive 0), one step of
  `mul ah` gives rax = 0x1111111111110ff0 (ax = 0xff * 0x10, the upper bytes kept) and CF = 1
  (the high byte is nonzero) at directive 1;
* `imulDx_first_step`: from `startImulDx` (ax = -1, dx = 2, directive 4), one step of `imul dx`
  gives ax = 0xfffe, dx = 0xffff (-2 sign-extended, the upper bytes kept) and CF = 0 at
  directive 5.
`headline_ext_mulHigh_witness` and `headline_ext_imulDx_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.NarrowMul

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowMulProg` under the default hint. -/
def narrowMulBytes : List (List Nat) :=
  [[0xF6, 0xE4], [0x41, 0xF6, 0xE9], [0x66, 0xF7, 0xE6], [0x66, 0x41, 0xF7, 0xEA],
   [0x66, 0xF7, 0xEA]]

/-- `narrowMulProg` at 0x401000, no GOT. -/
def narrowMulImage : Image := ⟨0x401000, narrowMulProg, narrowMulBytes, []⟩

theorem narrowMul_wf : narrowMulImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowMulImage_check : narrowMulImage.check = true := by decide +kernel

/-- The `Host` of `narrowMulProg`. -/
@[instance_reducible] def narrowMulHost : Host := narrowMulImage.host narrowMul_wf

section
attribute [local instance] narrowMulHost

theorem narrowMul_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowMulImage.encodable narrowMul_wf narrowMulImage_check

theorem narrowMulHost_progIn : ProgIn S_ext Host.prog := narrowMulProg_progIn

private theorem narrowMul_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.mul (.reg .ah))) : Directive) := rfl

private theorem narrowMul_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W16 (.imul1 (.reg (.low .rdx .W16)))) :
      Directive) := rfl

private theorem narrowMul_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowMul_next_4 :
    Host.addrOf 4 + Int64.ofNat (Host.layout.instrSize 4) = Host.addrOf 5 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowMul_canonical (k : Nat) (hk : k ≤ 5) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel
  | _ + 6, h => exact absurd h (by omega)

/-- Kraken's start state for the `mul ah` run: al = 0xff, ah = 0x10, directive 0. -/
def startMulHigh : MachineState :=
  ⟨{ regs := { rax := 0x11111111111110ff } }, Host.addrOf 0⟩

/-- Kraken's start state for the `imul dx` run: ax = 0xffff, dx = 2, directive 4. -/
def startImulDx : MachineState :=
  ⟨{ regs := { rax := 0x222222222222ffff, rdx := 0x3333333333330002 } }, Host.addrOf 4⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem narrowMul_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 5) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, status := st }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrowMul_encodable
    (narrowMulImage.codeConsistent narrowMul_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrowMul_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `mul ah` from al = 0xff, ah = 0x10. -/
theorem mulHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111110ff0#64 ∧
      s.data.status.cf = true ∧ s.pc = Host.addrOf 1) startMulHigh := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111110ff0#64 ∧
    s.data.status.cf = true ∧ s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowMul_prog_0 rfl]
  refine (mul8_instrEffect 0 .W64 .ah startMulHigh.data _).2 fun sf zf af pf =>
    ⟨⟨?_, ?_, narrowMul_next_0⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only
    rw [narrowMul_next_0]; exact narrowMul_canonical 1 (by omega)
  · dsimp only [rspOf]; decide +kernel

/-- Kraken: one step of `imul dx` from ax = -1, dx = 2. -/
theorem imulDx_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x222222222222fffe#64 ∧
      s.data.regs.get64 .rdx = 0x333333333333ffff#64 ∧ s.data.status.cf = false ∧
      s.pc = Host.addrOf 5) startImulDx := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x222222222222fffe#64 ∧
    s.data.regs.get64 .rdx = 0x333333333333ffff#64 ∧ s.data.status.cf = false ∧
      s.pc = Host.addrOf 5) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowMul_prog_4 rfl]
  refine (imul16_instrEffect 4 .W64 (.low .rdx .W16) startImulDx.data _).2 fun sf zf af pf =>
    ⟨⟨?_, ?_, ?_, narrowMul_next_4⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only
    rw [narrowMul_next_4]; exact narrowMul_canonical 5 (by omega)
  · dsimp only [rspOf]; decide +kernel

end

/-- `headline_ext` on `narrowMulHost` from `startMulHigh`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0x1111111111110ff0 and CF = 1 at directive 1. -/
theorem headline_ext_mulHigh_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowMulHost
    ∃ σ, R Enc.enc (fun _ => {}) startMulHigh σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111110ff0#64 ∧
        s'.data.status.cf = true ∧ s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowMulHost
  obtain ⟨σ, hR⟩ := narrowMul_start_R hne { rax := 0x11111111111110ff }
    startMulHigh.data.status 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMulHigh σ _ narrowMulHost_progIn
      narrowMul_encodable hR mulHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMulHigh σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `narrowMulHost` from `startImulDx`: a model run of at least one step to a
state `R`-related to a Kraken state with ax = 0xfffe, dx = 0xffff and CF = 0 at directive 5. -/
theorem headline_ext_imulDx_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowMulHost
    ∃ σ, R Enc.enc (fun _ => {}) startImulDx σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x222222222222fffe#64 ∧
        s'.data.regs.get64 .rdx = 0x333333333333ffff#64 ∧ s'.data.status.cf = false ∧
        s'.pc = Host.addrOf 5 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowMulHost
  obtain ⟨σ, hR⟩ := narrowMul_start_R hne { rax := 0x222222222222ffff, rdx := 0x3333333333330002 }
    startImulDx.data.status 4 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hrdx, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startImulDx σ _ narrowMulHost_progIn
      narrowMul_encodable hR imulDx_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hrdx, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startImulDx σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
