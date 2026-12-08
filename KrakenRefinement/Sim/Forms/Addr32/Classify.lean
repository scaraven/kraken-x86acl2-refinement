import Kraken.X64.Semantics

/-!
# Stage E5 (`Addr32`): Boolean classifier (light: imports only Kraken)

`addr32B` mirrors `S_addr32` (`Sim/Forms/Addr32.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions is decided by kernel evaluation.
Soundness: `Sim/Forms/Addr32/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Addr32.Classify

/-- `lea r64, [b + ix + e]` at address size 32 (`Lea64A`). -/
def lea64AB : Instr → Bool
  | .regular .W32 .W64 (.lea (.low _ .W64) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `lea r32, [b + ix + e]` at address size 32 (`Lea32A`). -/
def lea32AB : Instr → Bool
  | .regular .W32 .W32 (.lea (.low _ .W32) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `mov r64, [b + ix + e]` at address size 32 (`MovLoad64A`). -/
def movLoad64AB : Instr → Bool
  | .regular .W32 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `mov r32, [b + ix + e]` at address size 32 (`MovLoad32A`). -/
def movLoad32AB : Instr → Bool
  | .regular .W32 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `mov [b + ix + e], r64` at address size 32 (`MovStore64A`). -/
def movStore64AB : Instr → Bool
  | .regular .W32 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `mov [b + ix + e], r32` at address size 32 (`MovStore32A`). -/
def movStore32AB : Instr → Bool
  | .regular .W32 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `mov [b + ix + e], r16` at address size 32 (`MovStore16A`). -/
def movStore16AB : Instr → Bool
  | .regular .W32 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W16)))) => true
  | _ => false

/-- `mov [b + ix + e], r8` (not `ah`..`bh`) at address size 32 (`MovStore8A`). -/
def movStore8AB : Instr → Bool
  | .regular .W32 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W8)))) => true
  | _ => false

/-- `mov qword [b + ix + e], imm32` at address size 32 (`MovMI64A`). -/
def movMI64AB : Instr → Bool
  | .regular .W32 .W64 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov dword [b + ix + e], imm32` at address size 32 (`MovMI32A`). -/
def movMI32AB : Instr → Bool
  | .regular .W32 .W32 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov word [b + ix + e], imm16` at address size 32 (`MovMI16A`). -/
def movMI16AB : Instr → Bool
  | .regular .W32 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `mov byte [b + ix + e], imm8` at address size 32 (`MovMI8A`). -/
def movMI8AB : Instr → Bool
  | .regular .W32 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `movzx r32, byte [b + ix + e]` at address size 32 (`Movzx8MA`). -/
def movzx8MAB : Instr → Bool
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `movzx r32, word [b + ix + e]` at address size 32 (`Movzx16MA`). -/
def movzx16MAB : Instr → Bool
  | .regular .W32 .W32 (.movzx (.reg (.low _ .W32))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `xor byte [b + ix + e], imm8` at address size 32 (`XorMI8A`). -/
def xorMI8AB : Instr → Bool
  | .regular .W32 .W8 (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `cmp byte [b + ix + e], imm8` at address size 32 (`CmpMI8A`). -/
def cmpMI8AB : Instr → Bool
  | .regular .W32 .W8 (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `xor r64, [b + ix + e]` at address size 32 (`XorRM64A`). -/
def xorRM64AB : Instr → Bool
  | .regular .W32 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `xor [b + ix + e], r64` at address size 32 (`XorMR64A`). -/
def xorMR64AB : Instr → Bool
  | .regular .W32 .W64 (.xor (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `movzx r32, r8` at any address size (`Movzx8RAW`). -/
def movzx8RAWB : Instr → Bool
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg (.low _ .W8) : RegOrMem .W8)) => true
  | _ => false

/-- `movzx r32, ah/ch/dh/bh` at any address size (`Movzx8HAW`). -/
def movzx8HAWB : Instr → Bool
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg .ah : RegOrMem .W8)) => true
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg .ch : RegOrMem .W8)) => true
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg .dh : RegOrMem .W8)) => true
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg .bh : RegOrMem .W8)) => true
  | _ => false

/-- `movzx r32, r16` at any address size (`Movzx16RAW`). -/
def movzx16RAWB : Instr → Bool
  | .regular _ .W32 (.movzx (.reg (.low _ .W32)) (.reg (.low _ .W16) : RegOrMem .W16)) => true
  | _ => false

/-- The Boolean mirror of `S_addr32`. -/
def addr32B (i : Instr) : Bool :=
  lea64AB i || (lea32AB i || (movLoad64AB i || (movLoad32AB i || (movStore64AB i || (movStore32AB i
    || (movStore16AB i || (movStore8AB i || (movMI64AB i || (movMI32AB i || (movMI16AB i ||
    (movMI8AB i || (movzx8MAB i || (movzx16MAB i || (xorMI8AB i || (cmpMI8AB i || (xorRM64AB i ||
    (xorMR64AB i || (movzx8RAWB i || (movzx8HAWB i || movzx16RAWB i)))))))))))))))))))

end KrakenRefinement.Sim.Addr32.Classify
