import Kraken.X64.Semantics

/-!
# Stage E4 (`ExtMisc`): Boolean classifier (light: imports only Kraken)

`extMiscB` mirrors `S_extMisc` (`Sim/Forms/ExtMisc.lean`), one `Bool` function per form
predicate, so that membership of a concrete program's instructions is decided by kernel
evaluation. Soundness: `Sim/Forms/ExtMisc/Sound.lean`.
-/

namespace KrakenRefinement.Sim.ExtMisc.Classify

/-- `movsx r32, r8`, low-byte source (`Movsx8R32`). -/
def movsx8R32B : Instr → Bool
  | .regular .W64 .W32 (.movsx (w' := .W8) (.reg (.low _ .W32)) (.reg (.low _ .W8))) => true
  | _ => false

/-- `movsx r32, r16` (`Movsx16R32`). -/
def movsx16R32B : Instr → Bool
  | .regular .W64 .W32 (.movsx (w' := .W16) (.reg (.low _ .W32)) (.reg (.low _ .W16))) => true
  | _ => false

/-- `movsx r64, r8`, low-byte source (`Movsx8R64`). -/
def movsx8R64B : Instr → Bool
  | .regular .W64 .W64 (.movsx (w' := .W8) (.reg (.low _ .W64)) (.reg (.low _ .W8))) => true
  | _ => false

/-- `movsx r64, r16` (`Movsx16R64`). -/
def movsx16R64B : Instr → Bool
  | .regular .W64 .W64 (.movsx (w' := .W16) (.reg (.low _ .W64)) (.reg (.low _ .W16))) => true
  | _ => false

/-- `movsxd r64, r32` (`Movsxd64R`). -/
def movsxd64RB : Instr → Bool
  | .regular .W64 .W64 (.movsx (w' := .W32) (.reg (.low _ .W64)) (.reg (.low _ .W32))) => true
  | _ => false

/-- `movsx r64, byte [b + ix + e]` (`Movsx8M64`). -/
def movsx8M64B : Instr → Bool
  | .regular .W64 .W64 (.movsx (w' := .W8) (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

/-- `movsx r64, word [b + ix + e]` (`Movsx16M64`). -/
def movsx16M64B : Instr → Bool
  | .regular .W64 .W64
      (.movsx (w' := .W16) (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

/-- `movsxd r64, dword [b + ix + e]` (`Movsxd64M`). -/
def movsxd64MB : Instr → Bool
  | .regular .W64 .W64
      (.movsx (w' := .W32) (.reg (.low _ .W64)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

/-- `cld` (`Cld`). -/
def cldB : Instr → Bool
  | .regular _ _ .cld => true
  | _ => false

/-- `std` (`Std`). -/
def stdB : Instr → Bool
  | .regular _ _ .std => true
  | _ => false

/-- `nop n` (`NopN`). -/
def nopNB : Instr → Bool
  | .regular _ _ (.nop _) => true
  | _ => false

/-- `jmp r64` (`JmpReg`). -/
def jmpRegB : Instr → Bool
  | .regular _ .W64 (.jmp (.reg (.low _ .W64))) => true
  | _ => false

/-- `jmp [b + ix + e]` (`JmpMem`). -/
def jmpMemB : Instr → Bool
  | .regular .W64 .W64 (.jmp t) => match t with
    | .mem ⟨some (.reg _), _, _⟩ => true
    | _ => false
  | _ => false

/-- `call [b + ix + e]` (`CallMem`). -/
def callMemB : Instr → Bool
  | .regular .W64 .W64 (.call t) => match t with
    | .mem ⟨some (.reg _), _, _⟩ => true
    | _ => false
  | _ => false

/-- `bswap r64` (`Bswap64`). -/
def bswap64B : Instr → Bool
  | .regular _ .W64 (.bswap (.low _ .W64)) => true
  | _ => false

/-- `bswap r32` (`Bswap32`). -/
def bswap32B : Instr → Bool
  | .regular _ .W32 (.bswap (.low _ .W32)) => true
  | _ => false

/-- The Boolean mirror of `S_extMisc`. -/
def extMiscB (i : Instr) : Bool :=
  movsx8R32B i || movsx16R32B i || movsx8R64B i || movsx16R64B i || movsxd64RB i ||
    movsx8M64B i || movsx16M64B i || movsxd64MB i || cldB i || stdB i || nopNB i ||
    jmpRegB i || jmpMemB i || callMemB i || bswap64B i || bswap32B i

end KrakenRefinement.Sim.ExtMisc.Classify
