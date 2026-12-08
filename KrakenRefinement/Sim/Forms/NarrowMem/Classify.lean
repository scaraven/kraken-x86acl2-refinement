import Kraken.X64.Semantics

/-!
# B4 `NarrowMem`: Boolean form classifiers (light: imports only Kraken)

One `Bool` function per form predicate of `S_narrowMem`, and their disjunction `narrowMemB`, so
that membership can be decided by kernel evaluation on concrete programs (`test/c2-narrowMem/`).
Soundness: `narrowMemB_sound` (`Sim/Forms/NarrowMem/Sound.lean`).
-/

namespace KrakenRefinement.Sim.NarrowMem

/-- `mov [b + ix + e], r8` (`MovStore8`). -/
def movStore8B : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W8)))) => true
  | _ => false

/-- `mov [b + ix + e], r16` (`MovStore16`). -/
def movStore16B : Instr → Bool
  | .regular .W64 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W16)))) =>
    true
  | _ => false

/-- `mov qword [b + e], imm32` (`MovMI64`). -/
def movMI64B : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | _ => false

/-- `mov word [b + e], imm16` (`MovMI16`). -/
def movMI16B : Instr → Bool
  | .regular .W64 .W16 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | _ => false

/-- `mov byte [b + e], imm8` (`MovMI8`). -/
def movMI8B : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | _ => false

/-- `movzx r32, r8` with a low-byte source (`Movzx8R`). -/
def movzx8RB : Instr → Bool
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.reg (.low _ .W8))) => true
  | _ => false

/-- `movzx r32, r16` (`Movzx16R`). -/
def movzx16RB : Instr → Bool
  | .regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low _ .W32)) (.reg (.low _ .W16))) => true
  | _ => false

/-- `movzx r32, byte [b + ix + e]` (`Movzx8M`). -/
def movzx8MB : Instr → Bool
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

/-- `movzx r32, word [b + ix + e]` (`Movzx16M`). -/
def movzx16MB : Instr → Bool
  | .regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low _ .W32)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

/-- `xor byte [b + ix + e], imm8` (`XorMI8`). -/
def xorMI8B : Instr → Bool
  | .regular .W64 .W8 (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `cmp byte [b + ix + e], imm8` (`CmpMI8`). -/
def cmpMI8B : Instr → Bool
  | .regular .W64 .W8 (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `lea r32, [b + ix + e]` (`Lea32`). -/
def lea32B : Instr → Bool
  | .regular .W64 .W32 (.lea (.low _ .W32) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `movzx r32, ah/ch/dh/bh` (`Movzx8H`). -/
def movzx8HB : Instr → Bool
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.reg .ah)) => true
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.reg .ch)) => true
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.reg .dh)) => true
  | .regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low _ .W32)) (.reg .bh)) => true
  | _ => false

/-- The Boolean mirror of `S_narrowMem`. -/
def narrowMemB (i : Instr) : Bool :=
  movStore8B i || movStore16B i || movMI64B i || movMI16B i || movMI8B i || movzx8RB i ||
    movzx16RB i || movzx8MB i || movzx16MB i || xorMI8B i || cmpMI8B i || lea32B i ||
    movzx8HB i

end KrakenRefinement.Sim.NarrowMem
