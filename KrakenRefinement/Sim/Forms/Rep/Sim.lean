import KrakenRefinement.Sim.Forms.Rep.Loop

/-!
# String instructions: `InstrSimFor` (EXTEND-ABC §3.1, B-1)

`movs` and `stos`, with and without `rep`, at widths 8-64 and address sizes 64 and 32.
Without `rep`: one iteration (`movs_iter`). With `rep`: `rep_loop` at the count Kraken reads;
at address size 32 and count zero Kraken leaves the choice of clearing the upper halves
undefined, and its `All` holds for both choices, in particular for `clear := false`, which is
what the model does.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Rep

namespace KrakenRefinement.Sim.Rep

/-- `movs` (`rep` or not) at address size 64 or 32. -/
def Movs (i : Instr) : Prop :=
  ∃ aw w rep, (aw = .W64 ∨ aw = .W32) ∧ i = .regular aw w (.movs rep)

/-- `stos` (`rep` or not) at address size 64 or 32. -/
def Stos (i : Instr) : Prop :=
  ∃ aw w rep, (aw = .W64 ∨ aw = .W32) ∧ i = .regular aw w (.stos rep)

/-- `repString` at the count Kraken reads is `repeatString` (the undefined choice taken as
"leave the registers"). -/
theorem repString_all [Host] {aw : Width} (haw : aw = .W64 ∨ aw = .W32) {k : Nat}
    {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {d : MachineData} {P : MachineState → Prop}
    (h : (@MachineData.repString ⟨aw⟩ step rs d (nextK k)).All P) :
    (@MachineData.repeatString ⟨aw⟩ step (ptrOf (aOf aw) (d.regs.get64 .rcx)).toNat d
      (nextK k)).All P := by
  unfold MachineData.repString at h
  simp only [count_eq haw] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hc.1]
    exact h false
  · exact h

theorem instrSim_movs : InstrSimFor Enc.enc Movs := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, rep, haw, rfl⟩ := hS
  obtain ⟨d, pc⟩ := s
  simp only at hpc
  subst hpc
  rw [movs_instrEffect] at hstep
  cases rep
  · obtain ⟨d₁, σ₁, hK, h1, hR₁, hF, hD, -, -⟩ :=
      movs_iter haw hk he hR (by simp) (K := nextK k) hstep
    exact ⟨1, σ₁, _, h1, hK.1, hR₁, hF, hD⟩
  · obtain ⟨n, σ', s', hn, hP, hR', hF, hD⟩ :=
      rep_loop haw (movsStep aw w (strDelta w.bytes d.df)) d.df
        (fun d' σ' K hR' hdf hne hK => movs_iter haw hk he hR' (fun _ => hne)
          (by rw [hdf]; exact hK))
        (fun d' σ' hR' h0 => movs_zero haw hk he hR' h0)
        _ d σ hR rfl rfl (repString_all haw hstep)
    exact ⟨n, σ', s', hn, hP.1, hR', hF, hD⟩

theorem instrSim_stos : InstrSimFor Enc.enc Stos := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, rep, haw, rfl⟩ := hS
  obtain ⟨d, pc⟩ := s
  simp only at hpc
  subst hpc
  rw [stos_instrEffect] at hstep
  cases rep
  · obtain ⟨d₁, σ₁, hK, h1, hR₁, hF, hD, -, -⟩ :=
      stos_iter haw hk he hR (by simp) (K := nextK k) hstep
    exact ⟨1, σ₁, _, h1, hK.1, hR₁, hF, hD⟩
  · obtain ⟨n, σ', s', hn, hP, hR', hF, hD⟩ :=
      rep_loop haw (stosStep aw w (strDelta w.bytes d.df)) d.df
        (fun d' σ' K hR' hdf hne hK => stos_iter haw hk he hR' (fun _ => hne)
          (by rw [hdf]; exact hK))
        (fun d' σ' hR' h0 => stos_zero haw hk he hR' h0)
        _ d σ hR rfl rfl (repString_all haw hstep)
    exact ⟨n, σ', s', hn, hP.1, hR', hF, hD⟩

end KrakenRefinement.Sim.Rep
