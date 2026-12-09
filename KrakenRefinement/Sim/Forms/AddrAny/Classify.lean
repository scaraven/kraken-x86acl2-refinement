import Kraken.X64.Semantics

/-!
# Stage S7 (`AddrAny`): Boolean classifier (light: imports only Kraken)

`addrAnyB` mirrors `S_addrAny` (`Sim/Forms/AddrAny.lean`): each `…Any` form at address size 64
with any memory operand (`AddrExpr`: a base register, `rip` or none, any index, any displacement),
and the `…A` forms at address size 32 with a base register (`Movsx32A.lean`, `MemSrc32A.lean`,
`AluCarry32A.lean`, `Misc32A.lean`, `ImulRmi32A.lean`), and the `…AAny` forms at address size 32
with a base register or none (`B3Any32.lean`, `S7Any32.lean`, `ImmAny32.lean`, `ImulRmiAny32.lean`).
Soundness: `Sim/Forms/AddrAny/Sound.lean`.
-/

namespace KrakenRefinement.Sim.AddrAny.Classify

/-- `MovLoad64Any`. -/
def movLoad64AnyB : Instr → Bool
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `MovStore64Any`. -/
def movStore64AnyB : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem _) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `Lea64Any`. -/
def lea64AnyB : Instr → Bool
  | .regular .W64 .W64 (.lea (.low _ .W64) _) => true
  | _ => false

/-- `XorRM64Any`. -/
def xorRM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `AdcRM64Any`. -/
def adcRM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `SbbRM64Any`. -/
def sbbRM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `MovLoad32Any`. -/
def movLoad32AnyB : Instr → Bool
  | .regular .W64 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `MovStore32Any`. -/
def movStore32AnyB : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem _) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `XorMR64Any`. -/
def xorMR64AnyB : Instr → Bool
  | .regular .W64 .W64 (.xor (.mem _) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `MovStore8Any`. -/
def movStore8AnyB : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem _) (.regOrMem (.reg (.low _ .W8)))) => true
  | _ => false

/-- `MovStore16Any`. -/
def movStore16AnyB : Instr → Bool
  | .regular .W64 .W16 (.mov (.mem _) (.regOrMem (.reg (.low _ .W16)))) => true
  | _ => false

/-- `MovMI64Any`. -/
def movMI64AnyB : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem _) (.imm _)) => true
  | _ => false

/-- `MovMI32Any`. -/
def movMI32AnyB : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem _) (.imm _)) => true
  | _ => false

/-- `MovMI16Any`. -/
def movMI16AnyB : Instr → Bool
  | .regular .W64 .W16 (.mov (.mem _) (.imm _)) => true
  | _ => false

/-- `MovMI8Any`. -/
def movMI8AnyB : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem _) (.imm _)) => true
  | _ => false

/-- `Lea32Any`. -/
def lea32AnyB : Instr → Bool
  | .regular .W64 .W32 (.lea (.low _ .W32) _) => true
  | _ => false

/-- `Movzx8MAny`. -/
def movzx8MAnyB : Instr → Bool
  | .regular .W64 .W32 (.movzx (.reg (.low _ .W32)) (.mem _ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16MAny`. -/
def movzx16MAnyB : Instr → Bool
  | .regular .W64 .W32 (.movzx (.reg (.low _ .W32)) (.mem _ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsx8M32Any`. -/
def movsx8M32AnyB : Instr → Bool
  | .regular .W64 .W32 (.movsx (.reg (.low _ .W32)) (.mem _ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M32Any`. -/
def movsx16M32AnyB : Instr → Bool
  | .regular .W64 .W32 (.movsx (.reg (.low _ .W32)) (.mem _ : RegOrMem .W16)) => true
  | _ => false

/-- `Movzx8M64Any`. -/
def movzx8M64AnyB : Instr → Bool
  | .regular .W64 .W64 (.movzx (.reg (.low _ .W64)) (.mem _ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16M64Any`. -/
def movzx16M64AnyB : Instr → Bool
  | .regular .W64 .W64 (.movzx (.reg (.low _ .W64)) (.mem _ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsx8M64Any`. -/
def movsx8M64AnyB : Instr → Bool
  | .regular .W64 .W64 (.movsx (.reg (.low _ .W64)) (.mem _ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M64Any`. -/
def movsx16M64AnyB : Instr → Bool
  | .regular .W64 .W64 (.movsx (.reg (.low _ .W64)) (.mem _ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsxd64MAny`. -/
def movsxd64MAnyB : Instr → Bool
  | .regular .W64 .W64 (.movsx (.reg (.low _ .W64)) (.mem _ : RegOrMem .W32)) => true
  | _ => false

/-- `XorMI8Any`. -/
def xorMI8AnyB : Instr → Bool
  | .regular .W64 .W8 (.xor (.mem _) (.imm _)) => true
  | _ => false

/-- `CmpMI8Any`. -/
def cmpMI8AnyB : Instr → Bool
  | .regular .W64 .W8 (.cmp (.mem _) (.imm _)) => true
  | _ => false

/-- `CmovM64Any`. -/
def cmovM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.cmovcc _ (.low _ .W64) (.mem _)) => true
  | _ => false

/-- `CmovM32Any`. -/
def cmovM32AnyB : Instr → Bool
  | .regular .W64 .W32 (.cmovcc _ (.low _ .W32) (.mem _)) => true
  | _ => false

/-- `ImulRM64Any`. -/
def imulRM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `ImulRM32Any`. -/
def imulRM32AnyB : Instr → Bool
  | .regular .W64 .W32 (.imul none (.reg (.low _ .W32)) (.regOrMem (.mem _))) => true
  | _ => false

/-- `ImulRMI64Any`. -/
def imulRMI64AnyB : Instr → Bool
  | .regular .W64 .W64 (.imul (some (.reg (.low _ .W64))) (.mem _) (.imm _)) => true
  | _ => false

/-- `ImulRMI32Any`. -/
def imulRMI32AnyB : Instr → Bool
  | .regular .W64 .W32 (.imul (some (.reg (.low _ .W32))) (.mem _) (.imm _)) => true
  | _ => false

/-- `MulM64Any`. -/
def mulM64AnyB : Instr → Bool
  | .regular .W64 .W64 (.mul (.mem _)) => true
  | _ => false

/-- `MulM32Any`. -/
def mulM32AnyB : Instr → Bool
  | .regular .W64 .W32 (.mul (.mem _)) => true
  | _ => false

/-- `Imul1M64Any`. -/
def imul1M64AnyB : Instr → Bool
  | .regular .W64 .W64 (.imul1 (.mem _)) => true
  | _ => false

/-- `Imul1M32Any`. -/
def imul1M32AnyB : Instr → Bool
  | .regular .W64 .W32 (.imul1 (.mem _)) => true
  | _ => false

/-- `JmpMemAny`. -/
def jmpMemAnyB : Instr → Bool
  | .regular .W64 .W64 (.jmp (.mem _)) => true
  | _ => false

/-- `CallMemAny`. -/
def callMemAnyB : Instr → Bool
  | .regular .W64 .W64 (.call (.mem _)) => true
  | _ => false

/-- `Movsx8M64A`. -/
def movsx8M64AB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M64A`. -/
def movsx16M64AB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsx8M32A`. -/
def movsx8M32AB : Instr → Bool
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M32A`. -/
def movsx16M32AB : Instr → Bool
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movzx8M64A`. -/
def movzx8M64AB : Instr → Bool
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16M64A`. -/
def movzx16M64AB : Instr → Bool
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `CmovM64A`. -/
def cmovM64AB : Instr → Bool
  | .regular .W32 .W64 (.cmovcc _ (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `CmovM32A`. -/
def cmovM32AB : Instr → Bool
  | .regular .W32 .W32 (.cmovcc _ (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `ImulRM64A`. -/
def imulRM64AB : Instr → Bool
  | .regular .W32 .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `ImulRM32A`. -/
def imulRM32AB : Instr → Bool
  | .regular .W32 .W32 (.imul none (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `MulM64A`. -/
def mulM64AB : Instr → Bool
  | .regular .W32 .W64 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `MulM32A`. -/
def mulM32AB : Instr → Bool
  | .regular .W32 .W32 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M64A`. -/
def imul1M64AB : Instr → Bool
  | .regular .W32 .W64 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M32A`. -/
def imul1M32AB : Instr → Bool
  | .regular .W32 .W32 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `AdcRM64A`. -/
def adcRM64AB : Instr → Bool
  | .regular .W32 .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `SbbRM64A`. -/
def sbbRM64AB : Instr → Bool
  | .regular .W32 .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `Movsxd64MA`. -/
def movsxd64MAB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W32)) => true
  | _ => false

/-- `JmpMemA`. -/
def jmpMemAB : Instr → Bool
  | .regular .W32 .W64 (.jmp (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `CallMemA`. -/
def callMemAB : Instr → Bool
  | .regular .W32 .W64 (.call (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `ImulRMI64A`. -/
def imulRMI64AB : Instr → Bool
  | .regular .W32 .W64 (.imul (some (.reg (.low _ .W64))) (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `ImulRMI32A`. -/
def imulRMI32AB : Instr → Bool
  | .regular .W32 .W32 (.imul (some (.reg (.low _ .W32))) (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `MovLoad64AAny`. -/
def movLoad64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `MovLoad32AAny`. -/
def movLoad32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `MovStore64AAny`. -/
def movStore64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.mov (.mem ⟨none, _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | .regular .W32 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `MovStore32AAny`. -/
def movStore32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.mov (.mem ⟨none, _, _⟩) (.regOrMem (.reg (.low _ .W32)))) => true
  | .regular .W32 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `MovStore16AAny`. -/
def movStore16AAnyB : Instr → Bool
  | .regular .W32 .W16 (.mov (.mem ⟨none, _, _⟩) (.regOrMem (.reg (.low _ .W16)))) => true
  | .regular .W32 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W16)))) => true
  | _ => false

/-- `MovStore8AAny`. -/
def movStore8AAnyB : Instr → Bool
  | .regular .W32 .W8 (.mov (.mem ⟨none, _, _⟩) (.regOrMem (.reg (.low _ .W8)))) => true
  | .regular .W32 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W8)))) => true
  | _ => false

/-- `Lea64AAny`. -/
def lea64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.lea (.low _ .W64) ⟨none, _, _⟩) => true
  | .regular .W32 .W64 (.lea (.low _ .W64) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `Lea32AAny`. -/
def lea32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.lea (.low _ .W32) ⟨none, _, _⟩) => true
  | .regular .W32 .W32 (.lea (.low _ .W32) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `XorRM64AAny`. -/
def xorRM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `XorMR64AAny`. -/
def xorMR64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.xor (.mem ⟨none, _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | .regular .W32 .W64 (.xor (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `Movzx8MAAny`. -/
def movzx8MAAnyB : Instr → Bool
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32)) (.mem ⟨none, _, _⟩ : RegOrMem .W8)) => true
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16MAAny`. -/
def movzx16MAAnyB : Instr → Bool
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32)) (.mem ⟨none, _, _⟩ : RegOrMem .W16)) => true
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsx8M64AAny`. -/
def movsx8M64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨none, _, _⟩ : RegOrMem .W8)) => true
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M64AAny`. -/
def movsx16M64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨none, _, _⟩ : RegOrMem .W16)) => true
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movsx8M32AAny`. -/
def movsx8M32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨none, _, _⟩ : RegOrMem .W8)) => true
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M32AAny`. -/
def movsx16M32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨none, _, _⟩ : RegOrMem .W16)) => true
  | .regular .W32 .W32 (.movsx (.reg (.low _ .W32)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movzx8M64AAny`. -/
def movzx8M64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨none, _, _⟩ : RegOrMem .W8)) => true
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16M64AAny`. -/
def movzx16M64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨none, _, _⟩ : RegOrMem .W16)) => true
  | .regular .W32 .W64 (.movzx (.reg (.low _ .W64)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `CmovM64AAny`. -/
def cmovM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.cmovcc _ (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.cmovcc _ (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `CmovM32AAny`. -/
def cmovM32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.cmovcc _ (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.cmovcc _ (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `ImulRM64AAny`. -/
def imulRM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some
      (.reg _), _, _⟩))) => true
  | _ => false

/-- `ImulRM32AAny`. -/
def imulRM32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.imul none (.reg (.low _ .W32)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W32 (.imul none (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some
      (.reg _), _, _⟩))) => true
  | _ => false

/-- `MulM64AAny`. -/
def mulM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.mul (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `MulM32AAny`. -/
def mulM32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.mul (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M64AAny`. -/
def imul1M64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.imul1 (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M32AAny`. -/
def imul1M32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.imul1 (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `AdcRM64AAny`. -/
def adcRM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `SbbRM64AAny`. -/
def sbbRM64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `Movsxd64MAAny`. -/
def movsxd64MAAnyB : Instr → Bool
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨none, _, _⟩ : RegOrMem .W32)) => true
  | .regular .W32 .W64 (.movsx (.reg (.low _ .W64)) (.mem ⟨some
      (.reg _), _, _⟩ : RegOrMem .W32)) => true
  | _ => false

/-- `JmpMemAAny`. -/
def jmpMemAAnyB : Instr → Bool
  | .regular .W32 .W64 (.jmp (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.jmp (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `CallMemAAny`. -/
def callMemAAnyB : Instr → Bool
  | .regular .W32 .W64 (.call (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.call (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `MovMI64AAny`. -/
def movMI64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.mov (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `MovMI32AAny`. -/
def movMI32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.mov (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `MovMI16AAny`. -/
def movMI16AAnyB : Instr → Bool
  | .regular .W32 .W16 (.mov (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `MovMI8AAny`. -/
def movMI8AAnyB : Instr → Bool
  | .regular .W32 .W8 (.mov (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `XorMI8AAny`. -/
def xorMI8AAnyB : Instr → Bool
  | .regular .W32 .W8 (.xor (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W8 (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `CmpMI8AAny`. -/
def cmpMI8AAnyB : Instr → Bool
  | .regular .W32 .W8 (.cmp (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W8 (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `ImulRMI64AAny`. -/
def imulRMI64AAnyB : Instr → Bool
  | .regular .W32 .W64 (.imul (some (.reg (.low _ .W64))) (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W64 (.imul (some (.reg (.low _ .W64))) (.mem ⟨some (.reg _), _, _⟩)
      (.imm _)) => true
  | _ => false

/-- `ImulRMI32AAny`. -/
def imulRMI32AAnyB : Instr → Bool
  | .regular .W32 .W32 (.imul (some (.reg (.low _ .W32))) (.mem ⟨none, _, _⟩) (.imm _)) => true
  | .regular .W32 .W32 (.imul (some (.reg (.low _ .W32))) (.mem ⟨some (.reg _), _, _⟩)
      (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_addrAny`. -/
def addrAnyB (i : Instr) : Bool :=
  movLoad64AnyB i || (movStore64AnyB i || (lea64AnyB i || (xorRM64AnyB i || (adcRM64AnyB i ||
    (sbbRM64AnyB i || (movLoad32AnyB i || (movStore32AnyB i || (xorMR64AnyB i || (movStore8AnyB i
    || (movStore16AnyB i || (movMI64AnyB i || (movMI32AnyB i || (movMI16AnyB i || (movMI8AnyB i ||
    (lea32AnyB i || (movzx8MAnyB i || (movzx16MAnyB i || (movsx8M32AnyB i || (movsx16M32AnyB i ||
    (movzx8M64AnyB i || (movzx16M64AnyB i || (movsx8M64AnyB i || (movsx16M64AnyB i ||
    (movsxd64MAnyB i || (xorMI8AnyB i || (cmpMI8AnyB i || (cmovM64AnyB i || (cmovM32AnyB i ||
    (imulRM64AnyB i || (imulRM32AnyB i || (imulRMI64AnyB i || (imulRMI32AnyB i || (mulM64AnyB i ||
    (mulM32AnyB i || (imul1M64AnyB i || (imul1M32AnyB i || (jmpMemAnyB i || (callMemAnyB i ||
    (movsx8M64AB i || (movsx16M64AB i || (movsx8M32AB i || (movsx16M32AB i || (movzx8M64AB i ||
    (movzx16M64AB i || (cmovM64AB i || (cmovM32AB i || (imulRM64AB i || (imulRM32AB i || (mulM64AB
    i || (mulM32AB i || (imul1M64AB i || (imul1M32AB i || (adcRM64AB i || (sbbRM64AB i ||
    (movsxd64MAB i || (jmpMemAB i || (callMemAB i || (imulRMI64AB i || (imulRMI32AB i ||
    (movLoad64AAnyB i || (movLoad32AAnyB i || (movStore64AAnyB i || (movStore32AAnyB i ||
    (movStore16AAnyB i || (movStore8AAnyB i || (lea64AAnyB i || (lea32AAnyB i || (xorRM64AAnyB i ||
    (xorMR64AAnyB i || (movzx8MAAnyB i || (movzx16MAAnyB i || (movsx8M64AAnyB i || (movsx16M64AAnyB
    i || (movsx8M32AAnyB i || (movsx16M32AAnyB i || (movzx8M64AAnyB i || (movzx16M64AAnyB i ||
    (cmovM64AAnyB i || (cmovM32AAnyB i || (imulRM64AAnyB i || (imulRM32AAnyB i || (mulM64AAnyB i ||
    (mulM32AAnyB i || (imul1M64AAnyB i || (imul1M32AAnyB i || (adcRM64AAnyB i || (sbbRM64AAnyB i ||
    (movsxd64MAAnyB i || (jmpMemAAnyB i || (callMemAAnyB i || (movMI64AAnyB i || (movMI32AAnyB i ||
    (movMI16AAnyB i || (movMI8AAnyB i || (xorMI8AAnyB i || (cmpMI8AAnyB i || (imulRMI64AAnyB i ||
    (imulRMI32AAnyB
    i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    )))))))

end KrakenRefinement.Sim.AddrAny.Classify
