import KrakenRefinement.Sim.Forms.Narrow.RR
import KrakenRefinement.Sim.Forms.Narrow.Unary

/-!
# Stage E8 (`Narrow`): the batch `S_narrow` (EXTEND-ABC §1.2 A-12, A-13)

The 8- and 16-bit register forms:
* `NarrowRR o w`: `op r, r` for `op` in `add or and sub xor cmp test` (`BOp`), 14 forms;
* `NarrowUn u w`: `inc dec not neg r` (`UOp`), 8 forms;
at `w` = 8 (`al`..`r15b` and `ah ch dh bh`) or 16 (`ax`..`r15w`). `instrSim_narrow` is the one-step
simulation for all of them. The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Narrow

/-- An instruction simulated for every member of a family is simulated for the family. -/
theorem instrSim_exists {E : Encoder} {ι : Type} {S : ι → Instr → Prop}
    (h : ∀ o, InstrSimFor E (S o)) : InstrSimFor E (fun i => ∃ o, S o i) :=
  fun hints k i s σ Q hk hS hpop hpc he hR hstep =>
    hS.elim fun o ho => h o hints k i s σ Q hk ho hpop hpc he hR hstep

/-- The instructions of batch E8. -/
def S_narrow (i : Instr) : Prop :=
  (∃ (p : BOp × Width), Narrow p.2 ∧ NarrowRR p.1 p.2 i) ∨
  (∃ (p : UOp × Width), Narrow p.2 ∧ NarrowUn p.1 p.2 i)

theorem instrSim_narrow : InstrSimFor Enc.enc S_narrow := by
  refine instrSim_or (instrSim_exists fun p => ?_) (instrSim_exists fun p => ?_)
  · intro _ _ hints k i s σ Q hk hS
    exact instrSim_rr p.1 hS.1 hints k i s σ Q hk hS.2
  · intro _ _ hints k i s σ Q hk hS
    exact instrSim_un p.1 hS.1 hints k i s σ Q hk hS.2

end KrakenRefinement.Sim.Narrow
