import KrakenRefinement.Sim.Forms.Rot816.Classify

/-!
# Stage T5 (pass 2): Boolean classifier of `S_rmwAny32` (light: imports only Kraken and the
Kraken-only `Rot816/Classify.lean` for `rotCount`)

`rmwAny32B` mirrors `S_rmwAny32` (`Sim/Forms/RmwAny32.lean`): the patterns of `rmwAnyB`
(`RmwAny/Classify.lean`) at address size 32, each memory pattern split into a base-less operand
(`⟨none, _, _⟩`) and a base register (`⟨some (.reg _), _, _⟩`), so a `rip` base is rejected.
Soundness: `Sim/Forms/RmwAny32/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Rot816 (rotCount)

/-- The memory forms of `add or and sub xor cmp test` at address size 32 (a base register or none;
never `rip`). -/
def rmwAluAny32B : Instr → Bool
  | .regular .W32 _ (.add (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.add (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.or (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.or (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.and (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.and (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.sub (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.sub (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.xor (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.xor (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.cmp (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.cmp (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.test (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.test (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.add (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.add (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.or (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.or (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.and (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.and (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.sub (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.sub (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.xor (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.xor (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.cmp (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.cmp (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.test (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.test (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.add (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.add (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.or (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.or (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.and (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.and (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.sub (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.sub (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.xor (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.cmp (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.test (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.test (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- The memory forms of `adc`/`sbb` at address size 32 (a base register or none; never `rip`). -/
def rmwCarryAny32B : Instr → Bool
  | .regular .W32 _ (.adc (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.adc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.sbb (.mem ⟨none, _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.sbb (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W32 _ (.adc (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.adc (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.sbb (.reg _) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 _ (.sbb (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 _ (.adc (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.adc (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.sbb (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 _ (.sbb (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `inc dec neg not` on memory at address size 32 (a base register or none; never `rip`). -/
def rmwUnaryAny32B : Instr → Bool
  | .regular .W32 _ (.inc (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 _ (.inc (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 _ (.dec (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 _ (.dec (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 _ (.not (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 _ (.not (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 _ (.neg (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 _ (.neg (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- Group 2 on memory at widths 32 and 64, address size 32 (a base register or none; never `rip`).
-/
def rmwShiftAny32B : Instr → Bool
  | .regular .W32 .W32 (.rol (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.ror (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.rcl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.rcr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.shl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.shr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.sar (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.rol (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.ror (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.rcl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.rcr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.shl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.shr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W64 (.sar (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

/-- Group 2 on memory at widths 8 and 16, address size 32 (a base register or none; never `rip`). -/
def rmwShiftNAny32B : Instr → Bool
  | .regular .W32 .W8 (.shl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.shr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.sar (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.shl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.shr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.sar (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.rol (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W32 .W8 (.rol (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W32 .W8 (.ror (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W32 .W8 (.ror (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W32 .W8 (.rcl (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W32 .W8 (.rcl (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W32 .W8 (.rcr (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W32 .W8 (.rcr (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W32 .W16 (.rol (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W32 .W16 (.rol (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W32 .W16 (.ror (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W32 .W16 (.ror (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W32 .W16 (.rcl (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | .regular .W32 .W16 (.rcl (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | .regular .W32 .W16 (.rcr (.mem ⟨none, _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | .regular .W32 .W16 (.rcr (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | _ => false

/-- `shld`/`shrd` on memory at widths 32 and 64, address size 32 (a base register or none; never
`rip`). -/
def rmwShxdAny32B : Instr → Bool
  | .regular .W32 .W32 (.shld (.mem ⟨none, _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W32 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W32 (.shrd (.mem ⟨none, _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W32 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W64 (.shld (.mem ⟨none, _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W64 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W64 (.shrd (.mem ⟨none, _, _⟩) (.low _ _) _) => true
  | .regular .W32 .W64 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | _ => false

/-- The read-modify-write forms of S4 and S4b at address size 32, any operand but a `rip` base. -/
def rmwAny32B (i : Instr) : Bool :=
  rmwAluAny32B i || rmwCarryAny32B i || rmwUnaryAny32B i || rmwShiftAny32B i || rmwShiftNAny32B i ||
    rmwShxdAny32B i

end KrakenRefinement.Sim.Rmw.Classify
