import KrakenRefinement.Sim.Forms.RmwAny32.Shxd
import KrakenRefinement.Sim.Forms.RmwShift
import KrakenRefinement.Sim.Forms.RmwShiftN

/-!
# Stage T5 (pass 2): the batch `S_rmwAny32` (read-modify-write forms at address size 32)

The read-modify-write cells of stages S4 and S4b at address size 32 (`Instr.regular .W32 w`,
encoded with the `67` prefix), with the memory operand any `mA : AddrExpr` but a `rip` base
(eip-relative has no Kraken encoding): a base register with an optional index, absolute
`[disp32]` and index-only `[x*s + disp32]`. The sub-batches have the parameters of
`S_rmwAny` (`Sim/Forms/RmwAny.lean`); the narrow rotates keep the count side condition
(`NCount`, I-6). `instrSim_rmwAny32` is the one-step simulation; the batch enters `S_ext`
through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- `add or and sub xor cmp test` on memory, every width, address size 32, any operand but `rip`. -/
def S_rmwAluAny32 (i : Instr) : Prop :=
  ∃ (p : BOp × Width), BopMRAny32 p.1 p.2 i ∨ BopRMAny32 p.1 p.2 i ∨ BopMIAny32 p.1 p.2 i

/-- `adc sbb` on memory, every width, address size 32, any operand but `rip`. -/
def S_rmwCarryAny32 (i : Instr) : Prop :=
  ∃ (p : COp × Width), CopMRAny32 p.1 p.2 i ∨ CopRMAny32 p.1 p.2 i ∨ CopMIAny32 p.1 p.2 i

/-- `inc dec not neg` on memory, every width, address size 32, any operand but `rip`. -/
def S_rmwUnaryAny32 (i : Instr) : Prop :=
  ∃ (p : UOp × Width), UopMAny32 p.1 p.2 i

/-- Group 2 on memory at widths 32 and 64, address size 32, any operand but `rip`. -/
def S_rmwShiftAny32 (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopMAny32 p.1 (sopW p.2) i

/-- Group 2 on memory at widths 8 and 16 (narrow rotates by a literal count up to the bound),
address size 32, any operand but `rip`. -/
def S_rmwShiftNAny32 (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopMNAny32 p.1 (sopWN p.2) i

/-- `shld`/`shrd` on memory at widths 32 and 64, address size 32, any operand but `rip`. -/
def S_rmwShxdAny32 (i : Instr) : Prop :=
  ∃ (p : Bool × Bool), ShxdMAny32 p.1 (sopW p.2) i

/-- The read-modify-write forms of stages S4 and S4b at address size 32, any operand but `rip`. -/
def S_rmwAny32 (i : Instr) : Prop :=
  S_rmwAluAny32 i ∨ S_rmwCarryAny32 i ∨ S_rmwUnaryAny32 i ∨ S_rmwShiftAny32 i ∨ S_rmwShiftNAny32 i ∨
    S_rmwShxdAny32 i

theorem instrSim_rmwAny32 : InstrSimFor Enc.enc S_rmwAny32 := by
  refine instrSim_or (instrSim_exists fun p => ?_) (instrSim_or (instrSim_exists fun p => ?_)
    (instrSim_or (instrSim_exists fun p => instrSim_uopMAny32 p.1 p.2)
      (instrSim_or (instrSim_exists fun p => ?_)
        (instrSim_or (instrSim_exists fun p => ?_) (instrSim_exists fun p => ?_)))))
  · exact instrSim_or (instrSim_bopMRAny32 p.1 p.2)
      (instrSim_or (instrSim_bopRMAny32 p.1 p.2) (instrSim_bopMIAny32 p.1 p.2))
  · exact instrSim_or (instrSim_copMRAny32 p.1 p.2)
      (instrSim_or (instrSim_copRMAny32 p.1 p.2) (instrSim_copMIAny32 p.1 p.2))
  · exact instrSim_sopMAny32 p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]) (sagree_all p.1 p.2)
  · exact instrSim_sopMNAny32 p.1 (sopWN p.2) (by cases p.2 <;> simp [sopWN])
      (sagreeN_all p.1 p.2)
  · exact instrSim_shxdMAny32 p.1 (sopW p.2) (by cases p.2 <;> simp [sopW])
      (xagree_all p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]))

end KrakenRefinement.Sim.Rmw
