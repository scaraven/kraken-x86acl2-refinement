import KrakenRefinement.Headline
import KrakenRefinement.Sim.Forms.AluReg.Mov

/-!
# An end-to-end instance of the headline on memcpy (one Kraken step)

`memcpy_first_step`: from the synthetic start state `startMemcpy` on `sixHost`, Kraken proves that
after one step (`movq %rdi, %rax`, directive 8 of the host program) rax holds the destination
`buf` and the pc is the next directive's address. This is an `Eventually step1C` fact about a
leanVM program at the layout of the locally linked ELF, so `headline_start` turns it into a model run:
`headline_memcpy_witness` gives, for every choice source with an inhabited state type, a model
state `R`-related to `startMemcpy` and a fault-free model run of at least one step to a state
`R`-related to a Kraken state with rax = `buf`.

It covers one instruction, not the whole function: a run of memcpy to its `ret` needs a loop
invariant over the copy loop and memory reasoning on `startMem` (`doc/evidence/headline.md`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs

namespace KrakenRefinement

section
attribute [local instance] sixHost

private theorem six_prog : Host.prog = sixImage.prog := rfl

private theorem six_prog_8 : Host.prog[8]? = some (.instr (.regular .W64 .W64
    (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64))))) : Directive) := by
  rw [six_prog]; decide +kernel

private theorem six_addrOf_8 : Host.addrOf 8 = 0x2015e0 := by
  rw [Image.host_addrOf]; decide +kernel

private theorem six_addrOf_9 :
    Host.addrOf 8 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 8) = Host.addrOf 9 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem six_canonical_9 : Canonical (Host.addrOf 9).toBitVec := by
  simp only [Image.host_addrOf]; decide +kernel

/-- Kraken: from `startMemcpy`, one step puts the destination into rax. -/
theorem memcpy_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = buf.toBitVec ∧ s.pc = Host.addrOf 9)
      startMemcpy := by
  refine .step _ (fun s => s.data.regs.get64 .rax = buf.toBitVec ∧ s.pc = Host.addrOf 9) ?_
    fun s h => .done _ h
  unfold step1C
  have hpc : startMemcpy.pc = Host.addrOf 8 := by rw [six_addrOf_8]; rfl
  rw [step1_eq_instrEffect six_prog_8 hpc, AluReg.mov64_instrEffect]
  refine ⟨⟨?_, six_addrOf_9⟩, ?_, ?_⟩
  · decide +kernel
  · simp only [six_addrOf_9]
    exact six_canonical_9
  · decide +kernel

end

/-- The headline applied to `memcpy_first_step`: the model, started in a state `R`-related to
`startMemcpy`, runs at least one step without fault to a state `R`-related to a Kraken state
with rax = `buf`. -/
theorem headline_memcpy_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∃ σ, R Enc.enc (fun _ => {}) startMemcpy σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = buf.toBitVec ∧
        s'.pc = Host.addrOf 9 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := sixHost
  obtain ⟨⟨σ, hR⟩, h⟩ := headline_start hne startMemcpy (by simp)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ := h σ _ hR memcpy_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMemcpy σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement
