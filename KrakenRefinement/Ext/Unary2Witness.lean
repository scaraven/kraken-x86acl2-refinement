import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Unary2

/-!
# Stage E2 (`Unary2`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`unary2Host` lays out `unary2Prog` (one instruction of each `S_unary2` form) at 0x401000 with
the bytes the encoder emits under the default hint (`unary2Image_check`, by kernel evaluation):

```
0x401000  48 f7 d8   neg rax          0x40100b  48 f7 e1   mul rcx
0x401003  41 f7 d9   neg r9d          0x40100e  41 f7 e3   mul r11d
0x401006  48 ff cb   dec rbx          0x401011  48 f7 ea   imul rdx
0x401009  ff ca      dec edx          0x401014  f7 e9      imul ecx
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`unary2Prog_progIn`, from the
classifier), `Encodable` (`unary2_encodable`), `R` for the start states (`rTotal`), and a Kraken
run whose step is not `False`:
* `neg_first_step`: from `startNeg` (rax = 5, pc = directive 0), one step of `neg rax` gives
  rax = -5 at directive 1;
* `mul_first_step`: from `startMul` (rax = 3, rcx = 7, pc = directive 4), one step of `mul rcx`
  gives rax = 21, rdx = 0 at directive 5, for every value of the four undefined flags.
`headline_ext_neg_witness` and `headline_ext_mul_witness` apply `headline_ext` to them: a model run
of at least one step to a state `R`-related to a Kraken state with those register values.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Unary2

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `unary2Prog` under the default hint. -/
def unary2Bytes : List (List Nat) :=
  [[0x48, 0xF7, 0xD8], [0x41, 0xF7, 0xD9], [0x48, 0xFF, 0xCB], [0xFF, 0xCA],
   [0x48, 0xF7, 0xE1], [0x41, 0xF7, 0xE3], [0x48, 0xF7, 0xEA], [0xF7, 0xE9]]

/-- `unary2Prog` at 0x401000, no GOT. -/
def unary2Image : Image := ⟨0x401000, unary2Prog, unary2Bytes, []⟩

theorem unary2_noWrap : unary2Image.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem unary2Image_check : unary2Image.check = true := by decide +kernel

/-- The `Host` of `unary2Prog`. -/
@[instance_reducible] def unary2Host : Host := unary2Image.host unary2_noWrap

section
attribute [local instance] unary2Host

theorem unary2_encodable : Encodable Enc.enc (fun _ => {}) :=
  unary2Image.encodable unary2_noWrap unary2Image_check

theorem unary2Host_progIn : ProgIn S_ext Host.prog := unary2Prog_progIn

private theorem unary2_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.neg (.reg (.low .rax .W64)))) :
      Directive) := rfl

private theorem unary2_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W64 (.mul (.reg (.low .rcx .W64)))) :
      Directive) := rfl

private theorem unary2_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem unary2_next_4 :
    Host.addrOf 4 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 4) = Host.addrOf 5 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem unary2_canonical (k : Nat) (hk : k ≤ 8) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel

/-- Kraken's start state for the `neg` run: rax = 5, at directive 0. -/
def startNeg : MachineState := ⟨{ regs := { rax := 5 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `mul` run: rax = 3, rcx = 7, at directive 4. -/
def startMul : MachineState := ⟨{ regs := { rax := 3, rcx := 7 } }, Host.addrOf 4⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem unary2_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 8) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne unary2_encodable (unary2Image.codeConsistent unary2_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (unary2_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `neg rax` from rax = 5. -/
theorem neg_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = -5#64 ∧ s.pc = Host.addrOf 1)
      startNeg := by
  refine .step _ (fun s => s.data.regs.get64 .rax = -5#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect unary2_prog_0 rfl, neg64_instrEffect]
  refine ⟨⟨?_, unary2_next_0⟩, ?_, ?_⟩
  · decide +kernel
  · rw [unary2_next_0]; exact unary2_canonical 1 (by omega)
  · decide +kernel

/-- Kraken: one step of `mul rcx` from rax = 3, rcx = 7, whatever the undefined flags. -/
theorem mul_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 21#64 ∧
      s.data.regs.get64 .rdx = 0#64 ∧ s.pc = Host.addrOf 5) startMul := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 21#64 ∧ s.data.regs.get64 .rdx = 0#64 ∧
    s.pc = Host.addrOf 5) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect unary2_prog_4 rfl, mul64_instrEffect]
  intro _ _ _ _
  refine ⟨⟨?_, ?_, unary2_next_4⟩, ?_, ?_⟩
  · decide +kernel +revert
  · decide +kernel +revert
  · rw [unary2_next_4]; exact unary2_canonical 5 (by omega)
  · decide +kernel +revert

end

/-- `headline_ext` on `unary2Host` from `startNeg`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = -5 at directive 1. -/
theorem headline_ext_neg_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := unary2Host
    ∃ σ, R Enc.enc (fun _ => {}) startNeg σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = -5#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := unary2Host
  obtain ⟨σ, hR⟩ := unary2_start_R hne { rax := 5 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startNeg σ _ unary2Host_progIn unary2_encodable hR
      neg_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startNeg σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `unary2Host` from `startMul`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 21, rdx = 0 at directive 5. -/
theorem headline_ext_mul_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := unary2Host
    ∃ σ, R Enc.enc (fun _ => {}) startMul σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 21#64 ∧
        s'.data.regs.get64 .rdx = 0#64 ∧ s'.pc = Host.addrOf 5 ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := unary2Host
  obtain ⟨σ, hR⟩ := unary2_start_R hne { rax := 3, rcx := 7 } 4 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hrdx, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMul σ _ unary2Host_progIn unary2_encodable hR
      mul_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hrdx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMul σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
