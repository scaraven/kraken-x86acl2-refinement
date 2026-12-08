import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.ExtMisc

/-!
# Stage E4 (`ExtMisc`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`extMiscHost` lays out `extMiscProg` (one instruction of each `S_extMisc` form) at 0x401000 with
the bytes the encoder emits under the default hint (`extMiscImage_check`, by kernel evaluation):

```
0x401000  0f be c1           movsx eax, cl         0x40101f  fc              cld
0x401003  0f bf ca           movsx ecx, dx         0x401020  fd              std
0x401006  49 0f be c1        movsx rax, r9b        0x401021  0f 1f 00        nop (3 bytes)
0x40100a  4c 0f bf d3        movsx r10, bx         0x401024  ff 24 df        jmp [rdi + rbx*8]
0x40100e  48 63 c1           movsxd rax, ecx       0x401027  ff 50 08        call [rax + 8]
0x401011  48 0f be 56 08     movsx rdx, byte [rsi + 8]        0x40102a  ff e0     jmp rax
0x401016  48 0f bf 54 4e 04  movsx rdx, word [rsi + rcx*2 + 4] 0x40102c  48 0f c8  bswap rax
0x40101c  4c 63 44 24 10     movsxd r8, dword [rsp + 16]      0x40102f  0f c9     bswap ecx
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`extMiscProg_progIn`, from the
classifier), `Encodable` (`extMisc_encodable`), `R` for the start states (`rTotal`), and a Kraken
run whose step is not `False`:
* `movsxd_first_step`: from `startMovsxd` (rcx = 0x8000_0000, pc = directive 4), one step of
  `movsxd rax, ecx` gives rax = 0xFFFF_FFFF_8000_0000 at directive 5 (the sign bit propagates);
* `jmpReg_first_step`: from `startJmp` (rax = 0x401000, pc = directive 13), one step of `jmp rax`
  gives pc = directive 0, a target taken from a register.
`headline_ext_movsxd_witness` and `headline_ext_jmp_witness` apply `headline_ext` to them: a
model run of at least one step to a state `R`-related to a Kraken state with those values.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.ExtMisc

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `extMiscProg` under the default hint. -/
def extMiscBytes : List (List Nat) :=
  [[0x0F, 0xBE, 0xC1], [0x0F, 0xBF, 0xCA], [0x49, 0x0F, 0xBE, 0xC1], [0x4C, 0x0F, 0xBF, 0xD3],
   [0x48, 0x63, 0xC1], [0x48, 0x0F, 0xBE, 0x56, 0x08], [0x48, 0x0F, 0xBF, 0x54, 0x4E, 0x04],
   [0x4C, 0x63, 0x44, 0x24, 0x10], [0xFC], [0xFD], [0x0F, 0x1F, 0x00], [0xFF, 0x24, 0xDF],
   [0xFF, 0x50, 0x08], [0xFF, 0xE0], [0x48, 0x0F, 0xC8], [0x0F, 0xC9]]

/-- `extMiscProg` at 0x401000, no GOT. -/
def extMiscImage : Image := ⟨0x401000, extMiscProg, extMiscBytes, []⟩

theorem extMisc_noWrap : extMiscImage.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem extMiscImage_check : extMiscImage.check = true := by decide +kernel

/-- The `Host` of `extMiscProg`. -/
@[instance_reducible] def extMiscHost : Host := extMiscImage.host extMisc_noWrap

section
attribute [local instance] extMiscHost

theorem extMisc_encodable : Encodable Enc.enc (fun _ => {}) :=
  extMiscImage.encodable extMisc_noWrap extMiscImage_check

theorem extMiscHost_progIn : ProgIn S_ext Host.prog := extMiscProg_progIn

private theorem extMisc_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W64 (.movsx (.reg (.low .rax .W64))
      (.reg (.low .rcx .W32) : RegOrMem .W32))) : Directive) := rfl

private theorem extMisc_prog_13 :
    Host.prog[13]? = some (.instr (.regular .W64 .W64 (.jmp (.reg (.low .rax .W64)))) :
      Directive) := rfl

private theorem extMisc_next_4 :
    Host.addrOf 4 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 4) = Host.addrOf 5 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem extMisc_addrOf_0 : Host.addrOf 0 = 0x401000 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem extMisc_canonical (k : Nat) (hk : k ≤ 14) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ => decide +kernel

/-- Kraken's start state for the `movsxd` run: rcx = 0x8000_0000, at directive 4. -/
def startMovsxd : MachineState := ⟨{ regs := { rcx := 0x80000000 } }, Host.addrOf 4⟩

/-- Kraken's start state for the `jmp` run: rax = 0x401000 (directive 0), at directive 13. -/
def startJmp : MachineState := ⟨{ regs := { rax := 0x401000 } }, Host.addrOf 13⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem extMisc_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 14) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne extMisc_encodable
    (extMiscImage.codeConsistent extMisc_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (extMisc_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `movsxd rax, ecx` from rcx = 0x8000_0000. -/
theorem movsxd_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0xFFFFFFFF80000000#64 ∧
      s.pc = Host.addrOf 5) startMovsxd := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0xFFFFFFFF80000000#64 ∧
    s.pc = Host.addrOf 5) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect extMisc_prog_4 rfl, movsxR64_instrEffect]
  refine ⟨⟨?_, extMisc_next_4⟩, ?_, ?_⟩
  · decide +kernel
  · rw [extMisc_next_4]; exact extMisc_canonical 5 (by omega)
  · decide +kernel

/-- Kraken: one step of `jmp rax` from rax = 0x401000, to directive 0. -/
theorem jmpReg_first_step :
    Eventually step1C (fun s => s.pc = Host.addrOf 0) startJmp := by
  refine .step _ (fun s => s.pc = Host.addrOf 0) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect extMisc_prog_13 rfl, jmpReg_instrEffect]
  refine ⟨?_, ?_, ?_⟩
  · rw [extMisc_addrOf_0]; decide +kernel
  · have := extMisc_canonical 0 (by omega)
    rw [extMisc_addrOf_0] at this
    exact this
  · decide +kernel

end

/-- `headline_ext` on `extMiscHost` from `startMovsxd`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0xFFFF_FFFF_8000_0000 at directive 5. -/
theorem headline_ext_movsxd_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := extMiscHost
    ∃ σ, R Enc.enc (fun _ => {}) startMovsxd σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧
        s'.data.regs.get64 .rax = 0xFFFFFFFF80000000#64 ∧
        s'.pc = Host.addrOf 5 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := extMiscHost
  obtain ⟨σ, hR⟩ := extMisc_start_R hne { rcx := 0x80000000 } 4 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMovsxd σ _ extMiscHost_progIn extMisc_encodable hR
      movsxd_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMovsxd σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `extMiscHost` from `startJmp`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 0. -/
theorem headline_ext_jmp_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := extMiscHost
    ∃ σ, R Enc.enc (fun _ => {}) startJmp σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.pc = Host.addrOf 0 ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := extMiscHost
  obtain ⟨σ, hR⟩ := extMisc_start_R hne { rax := 0x401000 } 13 (by omega)
  obtain ⟨n, σ', s', hrun, hpc, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startJmp σ _ extMiscHost_progIn extMisc_encodable hR
      jmpReg_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startJmp σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpc (by decide +kernel)

end KrakenRefinement.Ext
