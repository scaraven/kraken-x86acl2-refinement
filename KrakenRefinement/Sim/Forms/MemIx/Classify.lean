import Kraken.X64.Semantics

/-!
# Stage S2 (`MemIx`): Boolean classifier (light: imports only Kraken)

`memIxB` mirrors `S_memIx` (`Sim/Forms/MemIx.lean`), one `Bool` function per form predicate, so
that membership of a concrete program's instructions is decided by kernel evaluation. Each
accepts address size 64, a base register and any index (`_`). Soundness:
`Sim/Forms/MemIx/Sound.lean`.
-/

namespace KrakenRefinement.Sim.MemIx

/-- `mov r32, [b + ix + e]` (`MovLoad32Ix`). -/
def movLoad32IxB : Instr → Bool
  | .regular .W64 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `mov [b + ix + e], r32` (`MovStore32Ix`). -/
def movStore32IxB : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `mov qword [b + ix + e], imm32` (`MovMI64Ix`). -/
def movMI64IxB : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov dword [b + ix + e], imm32` (`MovMI32Ix`). -/
def movMI32IxB : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov word [b + ix + e], imm16` (`MovMI16Ix`). -/
def movMI16IxB : Instr → Bool
  | .regular .W64 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov byte [b + ix + e], imm8` (`MovMI8Ix`). -/
def movMI8IxB : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `xor [b + ix + e], r64` (`XorMR64Ix`). -/
def xorMR64IxB : Instr → Bool
  | .regular .W64 .W64 (.xor (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `mov r64, [b + ix + e]` (`MovLoad64Ix`). -/
def movLoad64IxB : Instr → Bool
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `mov [b + ix + e], r64` (`MovStore64Ix`). -/
def movStore64IxB : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- The batch classifier. -/
def memIxB (i : Instr) : Bool :=
  movLoad32IxB i || movStore32IxB i || movMI64IxB i || movMI32IxB i || movMI16IxB i ||
    movMI8IxB i || xorMR64IxB i || movLoad64IxB i || movStore64IxB i

end KrakenRefinement.Sim.MemIx
