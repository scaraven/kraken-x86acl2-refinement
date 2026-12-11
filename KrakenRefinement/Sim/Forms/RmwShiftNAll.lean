import KrakenRefinement.Sim.Forms.RmwAny
import KrakenRefinement.Sim.Forms.RmwAny32
import KrakenRefinement.Sim.Forms.Rmw.ShiftAgreeNB

/-!
# Stage P4 (round 4): the batch `S_rmwShiftNAll` (narrow group 2 on memory at every count)

`rol ror rcl rcr shl shr sar [m], count` at widths 8 and 16 with any count (1, `imm8` of any
value, `cl`) and any memory operand: address size 64 (`SopMNAnyP`, every `mA`) and address size
32 (`SopMNAny32P`, no `rip` base). Stages S4 and T5 (`S_rmwShiftN`, `S_rmwShiftNAny`,
`S_rmwShiftNAny32`) admitted the rotates only by a literal count whose masked value is at most
the rotation width (`NCount`), because the model's narrow rotation was wrong above it (issue
I-6). With the I-6 translator fix (REGEN-2026-NOTES item 20) the model's spec agrees with Kraken
at every masked count (`sagreeNB_all`, from `Sim/Forms/Rmw/ShiftAgreeNB.lean`), and the
simulations are T5's (`instrSim_sopMNAnyB`, `instrSim_sopMNAny32B`) with the bound 31. The new
cells are the rotates by `cl` and by a literal above the rotation width; the shifts are already
in `S_rmwShiftN*` and are admitted here again at no cost.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- Every count expression. -/
def AnyCount (_ : ShiftCountExpr) : Prop := True

/-- Every narrow group-2 memory cell at every masked count. -/
theorem sagreeNB_all [SailChoice] (o : SOp) (W : Bool) : SAgreeNB 31 o (sopWN W) := by
  cases o <;> cases W
  · exact sagreeB_rol8
  · exact sagreeB_rol16
  · exact sagreeB_ror8
  · exact sagreeB_ror16
  · exact sagreeB_rcl8
  · exact sagreeB_rcl16
  · exact sagreeB_rcr8
  · exact sagreeB_rcr16
  · exact sagree_shl8
  · exact sagree_shl16
  · exact sagree_shr8
  · exact sagree_shr16
  · exact sagree_sar8
  · exact sagree_sar16

/-- Kraken's masked count at width 8 or 16 is at most 31. -/
theorem interpMasked_le31 [Host] {w : Width} (hw : w = .W8 ∨ w = .W16) (c : ShiftCountExpr)
    (k : Nat) (dat : MachineData) : c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w ≤ 31 := by
  rw [interpM_eqN w hw]; exact Nat.and_le_right

theorem sopWN_cases (W : Bool) : sopWN W = .W8 ∨ sopWN W = .W16 := by
  cases W <;> simp [sopWN]

/-- Narrow group 2 on memory at every count: any operand at address size 64, any operand but a
`rip` base at address size 32. -/
def S_rmwShiftNAll (i : Instr) : Prop :=
  (∃ (p : SOp × Bool), SopMNAnyP AnyCount p.1 (sopWN p.2) i) ∨
    ∃ (p : SOp × Bool), SopMNAny32P AnyCount p.1 (sopWN p.2) i

theorem instrSim_rmwShiftNAll : InstrSimFor Enc.enc S_rmwShiftNAll :=
  instrSim_or
    (instrSim_exists fun p => instrSim_sopMNAnyB p.1 (sopWN p.2) (sopWN_cases p.2) AnyCount 31
      (fun c _ k dat => interpMasked_le31 (sopWN_cases p.2) c k dat) (sagreeNB_all p.1 p.2))
    (instrSim_exists fun p => instrSim_sopMNAny32B p.1 (sopWN p.2) (sopWN_cases p.2) AnyCount 31
      (fun c _ k dat => interpMasked_le31 (sopWN_cases p.2) c k dat) (sagreeNB_all p.1 p.2))

end KrakenRefinement.Sim.Rmw
