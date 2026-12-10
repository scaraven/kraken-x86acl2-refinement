import KrakenRefinement.Sim.Forms.Rot816.Classify

/-!
# Stage T5: Boolean classifier of `S_rmwAny` (light: imports only Kraken and the Kraken-only
`Rot816/Classify.lean` for `rotCount`)

`rmwAnyB` mirrors `S_rmwAny` (`Sim/Forms/RmwAny.lean`): the patterns of S4's and S4b's
classifiers (`rmwAluB`, `rmwCarryB`, `rmwUnaryB`, `rmwShiftB`, `rmwShiftNB`, `rmwShxdB`) with the
memory operand any `AddrExpr` (`.mem _`) instead of a base register. Soundness:
`Sim/Forms/RmwAny/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Rot816 (rotCount)

/-- The memory forms of `add or and sub xor cmp test` at address size 64. -/
def rmwAluAnyB : Instr → Bool
  | .regular .W64 _ (.add (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.or (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.and (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.sub (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.xor (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.cmp (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.test (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.add (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.or (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.and (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.sub (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.xor (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.cmp (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.test (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.add (.mem _) (.imm _)) => true
  | .regular .W64 _ (.or (.mem _) (.imm _)) => true
  | .regular .W64 _ (.and (.mem _) (.imm _)) => true
  | .regular .W64 _ (.sub (.mem _) (.imm _)) => true
  | .regular .W64 _ (.xor (.mem _) (.imm _)) => true
  | .regular .W64 _ (.cmp (.mem _) (.imm _)) => true
  | .regular .W64 _ (.test (.mem _) (.imm _)) => true
  | _ => false

/-- The memory forms of `adc`/`sbb` at address size 64. -/
def rmwCarryAnyB : Instr → Bool
  | .regular .W64 _ (.adc (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.sbb (.mem _) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.adc (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.sbb (.reg _) (.regOrMem (.mem _))) => true
  | .regular .W64 _ (.adc (.mem _) (.imm _)) => true
  | .regular .W64 _ (.sbb (.mem _) (.imm _)) => true
  | _ => false

/-- `inc dec neg not` on memory at address size 64. -/
def rmwUnaryAnyB : Instr → Bool
  | .regular .W64 _ (.inc (.mem _)) => true
  | .regular .W64 _ (.dec (.mem _)) => true
  | .regular .W64 _ (.not (.mem _)) => true
  | .regular .W64 _ (.neg (.mem _)) => true
  | _ => false

/-- Group 2 on memory at widths 32 and 64, address size 64. -/
def rmwShiftAnyB : Instr → Bool
  | .regular .W64 .W32 (.rol (.mem _) _) => true
  | .regular .W64 .W32 (.ror (.mem _) _) => true
  | .regular .W64 .W32 (.rcl (.mem _) _) => true
  | .regular .W64 .W32 (.rcr (.mem _) _) => true
  | .regular .W64 .W32 (.shl (.mem _) _) => true
  | .regular .W64 .W32 (.shr (.mem _) _) => true
  | .regular .W64 .W32 (.sar (.mem _) _) => true
  | .regular .W64 .W64 (.rol (.mem _) _) => true
  | .regular .W64 .W64 (.ror (.mem _) _) => true
  | .regular .W64 .W64 (.rcl (.mem _) _) => true
  | .regular .W64 .W64 (.rcr (.mem _) _) => true
  | .regular .W64 .W64 (.shl (.mem _) _) => true
  | .regular .W64 .W64 (.shr (.mem _) _) => true
  | .regular .W64 .W64 (.sar (.mem _) _) => true
  | _ => false

/-- Group 2 on memory at widths 8 and 16, address size 64. -/
def rmwShiftNAnyB : Instr → Bool
  | .regular .W64 .W8 (.shl (.mem _) _) => true
  | .regular .W64 .W8 (.shr (.mem _) _) => true
  | .regular .W64 .W8 (.sar (.mem _) _) => true
  | .regular .W64 .W16 (.shl (.mem _) _) => true
  | .regular .W64 .W16 (.shr (.mem _) _) => true
  | .regular .W64 .W16 (.sar (.mem _) _) => true
  | .regular .W64 .W8 (.rol (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W64 .W8 (.ror (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W64 .W8 (.rcl (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W64 .W8 (.rcr (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W64 .W16 (.rol (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W64 .W16 (.ror (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W64 .W16 (.rcl (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | .regular .W64 .W16 (.rcr (.mem _) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | _ => false

/-- `shld`/`shrd` on memory at widths 32 and 64, address size 64. -/
def rmwShxdAnyB : Instr → Bool
  | .regular .W64 .W32 (.shld (.mem _) (.low _ _) _) => true
  | .regular .W64 .W32 (.shrd (.mem _) (.low _ _) _) => true
  | .regular .W64 .W64 (.shld (.mem _) (.low _ _) _) => true
  | .regular .W64 .W64 (.shrd (.mem _) (.low _ _) _) => true
  | _ => false

/-- The read-modify-write forms of S4 and S4b at any address-size-64 operand. -/
def rmwAnyB (i : Instr) : Bool :=
  rmwAluAnyB i || rmwCarryAnyB i || rmwUnaryAnyB i || rmwShiftAnyB i || rmwShiftNAnyB i ||
    rmwShxdAnyB i

end KrakenRefinement.Sim.Rmw.Classify
