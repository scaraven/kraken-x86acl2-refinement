import Kraken.X64.Semantics

/-!
# Batch `Reg32`: Boolean classifier (light: imports only Kraken)

`reg32B` mirrors `S_reg32` (`Sim/Forms/Reg32.lean`), one `Bool` function per form predicate, so
that membership of a concrete program's instructions is decided by kernel evaluation.
Soundness: `reg32B_sound` (`Sim/Forms/Reg32/Sound.lean`).
-/

namespace KrakenRefinement.Sim.Reg32

/-- `sub r32, r32` (`SubRR32`). -/
def subRR32B : Instr → Bool
  | .regular _ .W32 (.sub (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `and r32, r32` (`AndRR32`). -/
def andRR32B : Instr → Bool
  | .regular _ .W32 (.and (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `cmp r32, r32` (`CmpRR32`). -/
def cmpRR32B : Instr → Bool
  | .regular _ .W32 (.cmp (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `or r64, imm` (`OrRI64`). -/
def orRI64B : Instr → Bool
  | .regular _ .W64 (.or (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `xor r64, imm` (`XorRI64`). -/
def xorRI64B : Instr → Bool
  | .regular _ .W64 (.xor (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `add r32, imm` (`AddRI32`). -/
def addRI32B : Instr → Bool
  | .regular _ .W32 (.add (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `sub r32, imm` (`SubRI32`). -/
def subRI32B : Instr → Bool
  | .regular _ .W32 (.sub (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `and r32, imm` (`AndRI32`). -/
def andRI32B : Instr → Bool
  | .regular _ .W32 (.and (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `xor r32, imm` (`XorRI32`). -/
def xorRI32B : Instr → Bool
  | .regular _ .W32 (.xor (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `test r64, imm` (`TestRI64`). -/
def testRI64B : Instr → Bool
  | .regular _ .W64 (.test (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `test r32, imm` (`TestRI32`). -/
def testRI32B : Instr → Bool
  | .regular _ .W32 (.test (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `inc r32` (`Inc32`). -/
def inc32B : Instr → Bool
  | .regular _ .W32 (.inc (.reg (.low _ .W32))) => true
  | _ => false

/-- `not r32` (`Not32`). -/
def not32B : Instr → Bool
  | .regular _ .W32 (.not (.reg (.low _ .W32))) => true
  | _ => false

/-- `cmovcc r32, r32` (`Cmov32`). -/
def cmov32B : Instr → Bool
  | .regular _ .W32 (.cmovcc _ (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `imul r32, r32` (`Imul32`). -/
def imul32B : Instr → Bool
  | .regular _ .W32 (.imul none (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `imul r64, r64, imm` and `imul r64, imm` (`ImulRI64`). -/
def imulRI64B : Instr → Bool
  | .regular _ .W64 (.imul (some (.reg (.low _ .W64))) (.reg (.low _ .W64)) (.imm _)) => true
  | .regular _ .W64 (.imul none (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `imul r32, r32, imm` and `imul r32, imm` (`ImulRI32`). -/
def imulRI32B : Instr → Bool
  | .regular _ .W32 (.imul (some (.reg (.low _ .W32))) (.reg (.low _ .W32)) (.imm _)) => true
  | .regular _ .W32 (.imul none (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_reg32`. -/
def reg32B (i : Instr) : Bool :=
  subRR32B i || andRR32B i || cmpRR32B i || orRI64B i || xorRI64B i ||
    addRI32B i || subRI32B i || andRI32B i || xorRI32B i ||
    testRI64B i || testRI32B i || inc32B i || not32B i || cmov32B i || imul32B i ||
    imulRI64B i || imulRI32B i

end KrakenRefinement.Sim.Reg32
