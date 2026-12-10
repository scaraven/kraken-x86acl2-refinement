import KrakenRefinement.Sim.Forms.RmwAny.Shxd
import KrakenRefinement.Sim.Forms.RmwShift
import KrakenRefinement.Sim.Forms.RmwShiftN

/-!
# Stage T5: the batch `S_rmwAny` (read-modify-write forms at any address-size-64 operand)

The read-modify-write cells of stages S4 and S4b (`S_rmwAlu`, `S_rmwCarry`, `S_rmwUnary`,
`S_rmwShift`, `S_rmwShiftN`, `S_rmwShxd`) with the memory operand any `mA : AddrExpr` at address
size 64: a base register with an optional index (the S4 operands), rip-relative, absolute
`[disp32]` and index-only `[x*s + disp32]`. Each sub-batch has the parameters of its S4 batch;
the narrow rotates keep S4's count side condition (`NCount`, I-6). `instrSim_rmwAny` is the
one-step simulation; the batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- `add or and sub xor cmp test` on memory, every width, any operand. -/
def S_rmwAluAny (i : Instr) : Prop :=
  ∃ (p : BOp × Width), BopMRAny p.1 p.2 i ∨ BopRMAny p.1 p.2 i ∨ BopMIAny p.1 p.2 i

/-- `adc sbb` on memory, every width, any operand. -/
def S_rmwCarryAny (i : Instr) : Prop :=
  ∃ (p : COp × Width), CopMRAny p.1 p.2 i ∨ CopRMAny p.1 p.2 i ∨ CopMIAny p.1 p.2 i

/-- `inc dec not neg` on memory, every width, any operand. -/
def S_rmwUnaryAny (i : Instr) : Prop :=
  ∃ (p : UOp × Width), UopMAny p.1 p.2 i

/-- Group 2 on memory at widths 32 and 64, any operand. -/
def S_rmwShiftAny (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopMAny p.1 (sopW p.2) i

/-- Group 2 on memory at widths 8 and 16 (narrow rotates by a literal count up to the bound),
any operand. -/
def S_rmwShiftNAny (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopMNAny p.1 (sopWN p.2) i

/-- `shld`/`shrd` on memory at widths 32 and 64, any operand. -/
def S_rmwShxdAny (i : Instr) : Prop :=
  ∃ (p : Bool × Bool), ShxdMAny p.1 (sopW p.2) i

/-- The read-modify-write forms of stages S4 and S4b at any address-size-64 operand. -/
def S_rmwAny (i : Instr) : Prop :=
  S_rmwAluAny i ∨ S_rmwCarryAny i ∨ S_rmwUnaryAny i ∨ S_rmwShiftAny i ∨ S_rmwShiftNAny i ∨
    S_rmwShxdAny i

theorem instrSim_rmwAny : InstrSimFor Enc.enc S_rmwAny := by
  refine instrSim_or (instrSim_exists fun p => ?_) (instrSim_or (instrSim_exists fun p => ?_)
    (instrSim_or (instrSim_exists fun p => instrSim_uopMAny p.1 p.2)
      (instrSim_or (instrSim_exists fun p => ?_)
        (instrSim_or (instrSim_exists fun p => ?_) (instrSim_exists fun p => ?_)))))
  · exact instrSim_or (instrSim_bopMRAny p.1 p.2)
      (instrSim_or (instrSim_bopRMAny p.1 p.2) (instrSim_bopMIAny p.1 p.2))
  · exact instrSim_or (instrSim_copMRAny p.1 p.2)
      (instrSim_or (instrSim_copRMAny p.1 p.2) (instrSim_copMIAny p.1 p.2))
  · exact instrSim_sopMAny p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]) (sagree_all p.1 p.2)
  · exact instrSim_sopMNAny p.1 (sopWN p.2) (by cases p.2 <;> simp [sopWN])
      (sagreeN_all p.1 p.2)
  · exact instrSim_shxdMAny p.1 (sopW p.2) (by cases p.2 <;> simp [sopW])
      (xagree_all p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]))

end KrakenRefinement.Sim.Rmw
