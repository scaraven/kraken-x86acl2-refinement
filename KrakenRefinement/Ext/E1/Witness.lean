import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.E1.Embed

/-!
# Stage E1: a run of `headline_ext` through `adc` and `sub r32` (EXTEND-ABC §2.3 (3), (4))

`e1Start`: the E1 test program's entry (`0x401000`) with rax = 1, rbx = 2 and CF = 1, an
empty data memory. `e1_two_steps`: Kraken takes two steps from it, `adc rax, rbx`
(`AdcRR64`, with the incoming carry: rax := 2 + 1 + 1 = 4) and `sub eax, ebx` (`SubRR32`:
rax := zero-extend (4 - 2) = 2); neither step is a Kraken `False`. `headline_ext_e1_witness`
applies `headline_ext` to it from an `R`-partner given by `rTotal`: the model runs at least one
step without fault to a state `R`-related to a Kraken state with rax = 2.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Ext

namespace KrakenRefinement

/-- The E1 start state: entry pc, rax = 1, rbx = 2, CF = 1, no data memory. -/
def e1Start : MachineState :=
  ⟨{ regs := { rax := 1, rbx := 2 }, status := ⟨true, false, false, false, false, false⟩ },
    .ofNat 0x401000⟩

/-- The registers after the first step. -/
def e1Regs1 : Reg64s := { rax := 4, rbx := 2 }

section
attribute [local instance] e1Host

private theorem e1_prog : Host.prog = e1Image.prog := rfl

private theorem e1_prog_0 : Host.prog[0]? = some (.instr (.regular .W64 .W64
    (.adc (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))) : Directive) := by
  rw [e1_prog]; decide +kernel

private theorem e1_prog_1 : Host.prog[1]? = some (.instr (.regular .W64 .W32
    (.sub (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rbx .W32))))) : Directive) := by
  rw [e1_prog]; decide +kernel

private theorem e1_addrOf_0 : Host.addrOf 0 = 0x401000 := by
  rw [Image.host_addrOf]; decide +kernel

private theorem e1_addrOf_1 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem e1_addrOf_2 :
    Host.addrOf 1 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 1) = Host.addrOf 2 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem e1_canonical_1 : Canonical (Host.addrOf 1).toBitVec := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem e1_canonical_2 : Canonical (Host.addrOf 2).toBitVec := by
  simp only [Image.host_addrOf]; decide +kernel

/-- Kraken: from `e1Start`, `adc rax, rbx` then `sub eax, ebx` leave rax = 2. -/
theorem e1_two_steps :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 2#64 ∧ s.pc = Host.addrOf 2)
      e1Start := by
  refine .step _ (fun s => s.data.regs = e1Regs1 ∧ s.pc = Host.addrOf 1) ?_
    fun s ⟨hr, hp⟩ => ?_
  · unfold step1C
    have hpc : e1Start.pc = Host.addrOf 0 := by rw [e1_addrOf_0]; rfl
    rw [step1_eq_instrEffect e1_prog_0 hpc, AluCarry.adcRR64_instrEffect]
    refine ⟨⟨?_, e1_addrOf_1⟩, ?_, ?_⟩
    · decide +kernel
    · simp only [e1_addrOf_1]
      exact e1_canonical_1
    · decide +kernel
  · refine .step _ (fun s => s.data.regs.get64 .rax = 2#64 ∧ s.pc = Host.addrOf 2) ?_
      fun s h => .done _ h
    unfold step1C
    rw [step1_eq_instrEffect e1_prog_1 hp, Reg32.sub32_instrEffect, hr]
    refine ⟨⟨?_, e1_addrOf_2⟩, ?_, ?_⟩
    · exact (by decide +kernel : (e1Regs1.set64 .rax ((e1Regs1.get (.low .rax .W32) -
        e1Regs1.get (.low .rbx .W32)).zeroExtend 64)).get64 .rax = 2#64)
    · simp only [e1_addrOf_2]
      exact e1_canonical_2
    · exact (by decide +kernel : Canonical (e1Regs1.set64 .rax ((e1Regs1.get (.low .rax .W32) -
        e1Regs1.get (.low .rbx .W32)).zeroExtend 64)).rsp.toBitVec)

end

/-- EXTEND-ABC §2.3 (3), (4) for E1: `e1Start` has an `R`-partner (`rTotal`), and
`headline_ext` applied to `e1_two_steps` gives a fault-free model run of at least one step to a
state `R`-related to a Kraken state with rax = 2 at the third instruction. -/
theorem headline_ext_e1_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := e1Host
    ∃ σ, R Enc.enc (fun _ => {}) e1Start σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 2#64 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := e1Host
  obtain ⟨σ, hR⟩ := rTotal Enc.enc (hints := fun _ => {}) e1Start hne e1_encodable
    (e1Image.codeConsistent e1_noWrap _) (fun a ha => by simp [e1Start] at ha)
    (by decide +kernel) (fun _ _ _ ha => by simp [e1Start] at ha)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) e1Start σ _ e1_progIn e1_encodable hR e1_two_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' e1Start σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement
