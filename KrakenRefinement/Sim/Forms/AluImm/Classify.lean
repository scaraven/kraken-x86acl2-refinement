import Kraken.X64.Semantics

/-!
# Batch B2 (`AluImm`): Boolean classifier (light: imports only Kraken)

`aluImmB` mirrors `S_aluImm` (`Sim/Forms/AluImm.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions can be decided by kernel evaluation and
the census can count B2 without importing the model. Soundness: `Sim/Forms/AluImm/Sound.lean`.
-/

namespace KrakenRefinement.Sim.AluImm.Classify

/-- `add r64, imm` (`AddRI64`). -/
def addRI64B : Instr → Bool
  | .regular _ .W64 (.add (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `sub r64, imm` (`SubRI64`). -/
def subRI64B : Instr → Bool
  | .regular _ .W64 (.sub (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `and r64, imm` (`AndRI64`). -/
def andRI64B : Instr → Bool
  | .regular _ .W64 (.and (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `cmp rax, imm` (`CmpRaxImm`). -/
def cmpRaxImmB : Instr → Bool
  | .regular _ .W64 (.cmp (.reg (.low .rax .W64)) (.imm _)) => true
  | _ => false

/-- `not r64` (`Not64`). -/
def not64B : Instr → Bool
  | .regular _ .W64 (.not (.reg (.low _ .W64))) => true
  | _ => false

/-- `inc r64` (`Inc64`). -/
def inc64B : Instr → Bool
  | .regular _ .W64 (.inc (.reg (.low _ .W64))) => true
  | _ => false

/-- `rol r64, imm8` (`RolI64`). -/
def rolI64B : Instr → Bool
  | .regular _ .W64 (.rol (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `shl r64, imm8` (`ShlI64`). -/
def shlI64B : Instr → Bool
  | .regular _ .W64 (.shl (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `shr r64, imm8` (`ShrI64`). -/
def shrI64B : Instr → Bool
  | .regular _ .W64 (.shr (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `shl r64, cl` (`ShlCL64`). -/
def shlCL64B : Instr → Bool
  | .regular _ .W64 (.shl (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `shr r64, cl` (`ShrCL64`). -/
def shrCL64B : Instr → Bool
  | .regular _ .W64 (.shr (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `cmp r32, imm` (`CmpRI32`). -/
def cmpRI32B : Instr → Bool
  | .regular _ .W32 (.cmp (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `or r32, imm` (`OrRI32`). -/
def orRI32B : Instr → Bool
  | .regular _ .W32 (.or (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `test r8, imm8` (`TestRI8`). -/
def testRI8B : Instr → Bool
  | .regular _ .W8 (.test (.reg (.low _ .W8)) (.imm _)) => true
  | _ => false

/-- `and r8, imm8` (`AndRI8`). -/
def andRI8B : Instr → Bool
  | .regular _ .W8 (.and (.reg (.low _ .W8)) (.imm _)) => true
  | _ => false

/-- `inc r8` (`Inc8`). -/
def inc8B : Instr → Bool
  | .regular _ .W8 (.inc (.reg (.low _ .W8))) => true
  | _ => false

/-- `rol r32, imm8` (`RolI32`). -/
def rolI32B : Instr → Bool
  | .regular _ .W32 (.rol (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `shl r32, imm8` (`ShlI32`). -/
def shlI32B : Instr → Bool
  | .regular _ .W32 (.shl (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `shr r32, imm8` (`ShrI32`). -/
def shrI32B : Instr → Bool
  | .regular _ .W32 (.shr (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `shl r8, imm8` (`ShlI8`). -/
def shlI8B : Instr → Bool
  | .regular _ .W8 (.shl (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `shr r8, imm8` (`ShrI8`). -/
def shrI8B : Instr → Bool
  | .regular _ .W8 (.shr (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `shrd r64, r64, cl` (`Shrd64`). -/
def shrd64B : Instr → Bool
  | .regular _ .W64 (.shrd (.reg (.low _ .W64)) (.low _ .W64) .cl) => true
  | _ => false

/-- The Boolean mirror of `S_aluImm`. -/
def aluImmB (i : Instr) : Bool :=
  addRI64B i || (subRI64B i || (andRI64B i || (cmpRaxImmB i || (not64B i || (inc64B i ||
    (rolI64B i || (shlI64B i || (shrI64B i || (shlCL64B i || (shrCL64B i || (cmpRI32B i ||
    (orRI32B i || (testRI8B i || (andRI8B i || (inc8B i || (rolI32B i || (shlI32B i ||
    (shrI32B i || (shlI8B i || (shrI8B i || shrd64B i))))))))))))))))))))

end KrakenRefinement.Sim.AluImm.Classify
