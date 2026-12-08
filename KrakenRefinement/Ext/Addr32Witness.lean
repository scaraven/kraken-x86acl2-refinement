import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Addr32

/-!
# Stage E5 (`Addr32`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`addr32Host` lays out `addr32Prog` at 0x401000 with the bytes the encoder emits under the default
hint (`addr32Image_check`, by kernel evaluation):

```
0x401000  67 48 8d 43 08                lea rax, [ebx + 8]
0x401005  67 46 8d 4c 21 ff             lea r9d, [ecx + r12d - 1]
0x40100b  67 49 8d 94 b5 78 56 34 12    lea rdx, [r13d + esi*4 + 0x12345678]
0x401014  67 8d 0c 24                   lea ecx, [esp]
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`addr32Prog_progIn`, from the
classifier), `Encodable` (`addr32_encodable`), `R` for the start state (`rTotal`), and a Kraken
run whose step is not `False`: `lea_first_step`, from `startLea` (rbx = 2^32 - 4, pc = directive
0), one step of `lea rax, [ebx + 8]` gives rax = 4 (the 32-bit sum wraps) at directive 1.
`headline_ext_lea_witness` applies `headline_ext` to it: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 4.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `addr32Prog` under the default hint. -/
def addr32Bytes : List (List Nat) :=
  [[0x67, 0x48, 0x8D, 0x43, 0x08], [0x67, 0x46, 0x8D, 0x4C, 0x21, 0xFF],
   [0x67, 0x49, 0x8D, 0x94, 0xB5, 0x78, 0x56, 0x34, 0x12], [0x67, 0x8D, 0x0C, 0x24]]

/-- `addr32Prog` at 0x401000, no GOT. -/
def addr32Image : Image := ⟨0x401000, addr32Prog, addr32Bytes, []⟩

theorem addr32_noWrap : addr32Image.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem addr32Image_check : addr32Image.check = true := by decide +kernel

/-- The `Host` of `addr32Prog`. -/
@[instance_reducible] def addr32Host : Host := addr32Image.host addr32_noWrap

section
attribute [local instance] addr32Host

theorem addr32_encodable : Encodable Enc.enc (fun _ => {}) :=
  addr32Image.encodable addr32_noWrap addr32Image_check

theorem addr32Host_progIn : ProgIn S_ext Host.prog := addr32Prog_progIn

private theorem addr32_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W32 .W64
      (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩)) : Directive) := rfl

private theorem addr32_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem addr32_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- Kraken's start state for the `lea` run: rbx = 2^32 - 4, at directive 0. -/
def startLea : MachineState := ⟨{ regs := { rbx := 0xFFFFFFFC } }, Host.addrOf 0⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem addr32_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 4) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne addr32_encodable (addr32Image.codeConsistent addr32_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (addr32_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `lea rax, [ebx + 8]` from rbx = 2^32 - 4: the 32-bit sum wraps to 4. -/
theorem lea_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 4#64 ∧ s.pc = Host.addrOf 1)
      startLea := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 4#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect addr32_prog_0 rfl, lea64A_instrEffect]
  refine ⟨⟨?_, addr32_next_0⟩, ?_, ?_⟩
  · decide +kernel
  · rw [addr32_next_0]; exact addr32_canonical 1 (by omega)
  · decide +kernel

end

/-- `headline_ext` on `addr32Host` from `startLea`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 4 at directive 1. -/
theorem headline_ext_lea_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := addr32Host
    ∃ σ, R Enc.enc (fun _ => {}) startLea σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 4#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := addr32Host
  obtain ⟨σ, hR⟩ := addr32_start_R hne { rbx := 0xFFFFFFFC } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startLea σ _ addr32Host_progIn addr32_encodable hR
      lea_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startLea σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
