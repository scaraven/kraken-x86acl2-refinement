import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.NarrowImul

/-!
# Stage S6 (`NarrowImul`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`narrowImulHost` lays out `narrowImulProg` at 0x401000 with the bytes the encoder emits under the
default hint (`narrowImulImage_check`, by kernel evaluation; GNU `as --64` emits the same bytes for
these six lines):

```
0x401000  66 0f af c3         imul ax, bx
0x401004  66 45 0f af ca      imul r9w, r10w
0x401009  66 6b ca 05         imul cx, dx, 5
0x40100d  66 41 69 f0 34 12   imul si, r8w, 0x1234
0x401013  66 6b ff fe         imul di, -2
0x401017  66 6b db 80         imul bx, 0xff80
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowImulProg_progIn`),
`Encodable` (`narrowImul_encodable`), `R` for the start states (`rTotal`), and a Kraken run whose
step is not `False`:
* `imulRR_first_step`: from `startImulRR` (ax = bx = 0x100, directive 0), one step of
  `imul ax, bx` gives rax = 0x1111111111110000 (the product 0x10000 truncated, the upper bytes
  kept) and CF = 1 (the product does not fit) at directive 1;
* `imulRI_first_step`: from `startImulRI` (r8w = 2, directive 3), one step of
  `imul si, r8w, 0x1234` gives rsi = 0x5555555555552468 and CF = 0 at directive 4.
`headline_ext_imulRR_witness` and `headline_ext_imulRI_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowImulProg` under the default hint. -/
def narrowImulBytes : List (List Nat) :=
  [[0x66, 0x0F, 0xAF, 0xC3], [0x66, 0x45, 0x0F, 0xAF, 0xCA], [0x66, 0x6B, 0xCA, 0x05],
   [0x66, 0x41, 0x69, 0xF0, 0x34, 0x12], [0x66, 0x6B, 0xFF, 0xFE], [0x66, 0x6B, 0xDB, 0x80]]

/-- `narrowImulProg` at 0x401000, no GOT. -/
def narrowImulImage : Image := ⟨0x401000, narrowImulProg, narrowImulBytes, []⟩

theorem narrowImul_wf : narrowImulImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowImulImage_check : narrowImulImage.check = true := by decide +kernel

/-- The `Host` of `narrowImulProg`. -/
@[instance_reducible] def narrowImulHost : Host := narrowImulImage.host narrowImul_wf

section
attribute [local instance] narrowImulHost

theorem narrowImul_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowImulImage.encodable narrowImul_wf narrowImulImage_check

theorem narrowImulHost_progIn : ProgIn S_ext Host.prog := narrowImulProg_progIn

private theorem narrowImul_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.imul none (.reg (.low .rax .W16))
      (.regOrMem (.reg (.low .rbx .W16))))) : Directive) := rfl

private theorem narrowImul_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W16 (.imul (some (.reg (.low .rsi .W16)))
      (.reg (.low .r8 .W16)) (.imm (.int64 0x1234)))) : Directive) := rfl

private theorem narrowImul_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowImul_next_3 :
    Host.addrOf 3 + Int64.ofNat (Host.layout.instrSize 3) = Host.addrOf 4 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowImul_canonical (k : Nat) (hk : k ≤ 6) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel
  | _ + 7, h => exact absurd h (by omega)

/-- Kraken's start state for the `imul ax, bx` run: ax = bx = 0x100, directive 0. -/
def startImulRR : MachineState :=
  ⟨{ regs := { rax := 0x1111111111110100, rbx := 0x2222222222220100 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `imul si, r8w, 0x1234` run: r8w = 2, directive 3. -/
def startImulRI : MachineState :=
  ⟨{ regs := { rsi := 0x5555555555555555, r8 := 0x3333333333330002 } }, Host.addrOf 3⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem narrowImul_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 6) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, status := st }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrowImul_encodable
    (narrowImulImage.codeConsistent narrowImul_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrowImul_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `imul ax, bx` from ax = bx = 0x100. -/
theorem imulRR_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111110000#64 ∧
      s.data.status.cf = true ∧ s.pc = Host.addrOf 1) startImulRR := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111110000#64 ∧
    s.data.status.cf = true ∧ s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowImul_prog_0 rfl]
  refine (imulRR16_instrEffect 0 .W64 (.low .rax .W16) (.low .rbx .W16) startImulRR.data _).2
    fun sf zf af pf => ⟨⟨?_, ?_, narrowImul_next_0⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only
    rw [narrowImul_next_0]; exact narrowImul_canonical 1 (by omega)
  · dsimp only [rspOf]; decide +kernel

/-- Kraken: one step of `imul si, r8w, 0x1234` from r8w = 2. -/
theorem imulRI_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rsi = 0x5555555555552468#64 ∧
      s.data.status.cf = false ∧ s.pc = Host.addrOf 4) startImulRI := by
  refine .step _ (fun s => s.data.regs.get64 .rsi = 0x5555555555552468#64 ∧
    s.data.status.cf = false ∧ s.pc = Host.addrOf 4) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowImul_prog_3 rfl]
  refine (imulRI16_instrEffect 3 .W64 (some (.reg (.low .rsi .W16))) (.low .rsi .W16)
    (.low .r8 .W16) (.int64 0x1234) (.inl rfl) startImulRI.data _).2
    fun sf zf af pf => ⟨⟨?_, ?_, narrowImul_next_3⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only
    rw [narrowImul_next_3]; exact narrowImul_canonical 4 (by omega)
  · dsimp only [rspOf]; decide +kernel

end

/-- `headline_ext` on `narrowImulHost` from `startImulRR`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0x1111111111110000 and CF = 1 at directive 1. -/
theorem headline_ext_imulRR_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowImulHost
    ∃ σ, R Enc.enc (fun _ => {}) startImulRR σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111110000#64 ∧
        s'.data.status.cf = true ∧ s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowImulHost
  obtain ⟨σ, hR⟩ := narrowImul_start_R hne { rax := 0x1111111111110100, rbx := 0x2222222222220100 }
    startImulRR.data.status 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startImulRR σ _ narrowImulHost_progIn
      narrowImul_encodable hR imulRR_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startImulRR σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `narrowImulHost` from `startImulRI`: a model run of at least one step to a
state `R`-related to a Kraken state with rsi = 0x5555555555552468 and CF = 0 at directive 4. -/
theorem headline_ext_imulRI_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowImulHost
    ∃ σ, R Enc.enc (fun _ => {}) startImulRI σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rsi = 0x5555555555552468#64 ∧
        s'.data.status.cf = false ∧ s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowImulHost
  obtain ⟨σ, hR⟩ := narrowImul_start_R hne { rsi := 0x5555555555555555, r8 := 0x3333333333330002 }
    startImulRI.data.status 3 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrsi, hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startImulRI σ _ narrowImulHost_progIn
      narrowImul_encodable hR imulRI_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrsi, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startImulRI σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrsi (by decide +kernel)

end KrakenRefinement.Ext
