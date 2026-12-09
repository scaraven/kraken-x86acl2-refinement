import Kraken.X64.Semantics

/-!
# Stage S1 (`BitCount`): Boolean classifier (light: imports only Kraken)

`bitCountB` mirrors `S_bitCount` (`Sim/Forms/BitCount.lean`): `tzcnt`, `lzcnt`, `popcnt` and
`bsr` with a 64-, 32- or 16-bit destination and a register source of the same width, or a memory
source `[b + ix + e]` at address size 64. The 8-bit forms, address size 32 and memory operands
without a base register are not accepted. Soundness: `Sim/Forms/BitCount/Sound.lean`.
-/

namespace KrakenRefinement.Sim.BitCount.Classify

/-- `tzcnt r64, r64` (`TzcntRR64`). -/
def tzcntRR64B : Instr → Bool
  | .regular _ .W64 (.tzcnt (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `tzcnt r32, r32` (`TzcntRR32`). -/
def tzcntRR32B : Instr → Bool
  | .regular _ .W32 (.tzcnt (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `lzcnt r64, r64` (`LzcntRR64`). -/
def lzcntRR64B : Instr → Bool
  | .regular _ .W64 (.lzcnt (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `lzcnt r32, r32` (`LzcntRR32`). -/
def lzcntRR32B : Instr → Bool
  | .regular _ .W32 (.lzcnt (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `popcnt r64, r64` (`PopcntRR64`). -/
def popcntRR64B : Instr → Bool
  | .regular _ .W64 (.popcnt (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `popcnt r32, r32` (`PopcntRR32`). -/
def popcntRR32B : Instr → Bool
  | .regular _ .W32 (.popcnt (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `bsr r64, r64` (`BsrRR64`). -/
def bsrRR64B : Instr → Bool
  | .regular _ .W64 (.bsr (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `bsr r32, r32` (`BsrRR32`). -/
def bsrRR32B : Instr → Bool
  | .regular _ .W32 (.bsr (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `tzcnt r16, r16` (`TzcntRR16`). -/
def tzcntRR16B : Instr → Bool
  | .regular _ .W16 (.tzcnt (.low _ .W16) (.reg (.low _ .W16))) => true
  | _ => false

/-- `lzcnt r16, r16` (`LzcntRR16`). -/
def lzcntRR16B : Instr → Bool
  | .regular _ .W16 (.lzcnt (.low _ .W16) (.reg (.low _ .W16))) => true
  | _ => false

/-- `popcnt r16, r16` (`PopcntRR16`). -/
def popcntRR16B : Instr → Bool
  | .regular _ .W16 (.popcnt (.low _ .W16) (.reg (.low _ .W16))) => true
  | _ => false

/-- `bsr r16, r16` (`BsrRR16`). -/
def bsrRR16B : Instr → Bool
  | .regular _ .W16 (.bsr (.low _ .W16) (.reg (.low _ .W16))) => true
  | _ => false

/-- `tzcnt r64, [b + ix + e]` (`TzcntRM64`). -/
def tzcntRM64B : Instr → Bool
  | .regular .W64 .W64 (.tzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `lzcnt r64, [b + ix + e]` (`LzcntRM64`). -/
def lzcntRM64B : Instr → Bool
  | .regular .W64 .W64 (.lzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `popcnt r64, [b + ix + e]` (`PopcntRM64`). -/
def popcntRM64B : Instr → Bool
  | .regular .W64 .W64 (.popcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `bsr r64, [b + ix + e]` (`BsrRM64`). -/
def bsrRM64B : Instr → Bool
  | .regular .W64 .W64 (.bsr (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `tzcnt r32, [b + ix + e]` (`TzcntRM32`). -/
def tzcntRM32B : Instr → Bool
  | .regular .W64 .W32 (.tzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `lzcnt r32, [b + ix + e]` (`LzcntRM32`). -/
def lzcntRM32B : Instr → Bool
  | .regular .W64 .W32 (.lzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `popcnt r32, [b + ix + e]` (`PopcntRM32`). -/
def popcntRM32B : Instr → Bool
  | .regular .W64 .W32 (.popcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `bsr r32, [b + ix + e]` (`BsrRM32`). -/
def bsrRM32B : Instr → Bool
  | .regular .W64 .W32 (.bsr (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `tzcnt r16, [b + ix + e]` (`TzcntRM16`). -/
def tzcntRM16B : Instr → Bool
  | .regular .W64 .W16 (.tzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `lzcnt r16, [b + ix + e]` (`LzcntRM16`). -/
def lzcntRM16B : Instr → Bool
  | .regular .W64 .W16 (.lzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `popcnt r16, [b + ix + e]` (`PopcntRM16`). -/
def popcntRM16B : Instr → Bool
  | .regular .W64 .W16 (.popcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `bsr r16, [b + ix + e]` (`BsrRM16`). -/
def bsrRM16B : Instr → Bool
  | .regular .W64 .W16 (.bsr (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- The Boolean mirror of `S_bitCount`. -/
def bitCountB (i : Instr) : Bool :=
  tzcntRR64B i || (tzcntRR32B i || (lzcntRR64B i || (lzcntRR32B i || (popcntRR64B i ||
      (popcntRR32B i || (bsrRR64B i || (bsrRR32B i || (tzcntRR16B i || (lzcntRR16B i ||
      (popcntRR16B i || (bsrRR16B i || (tzcntRM64B i || (lzcntRM64B i || (popcntRM64B i ||
      (bsrRM64B i || (tzcntRM32B i || (lzcntRM32B i || (popcntRM32B i || (bsrRM32B i ||
      (tzcntRM16B i || (lzcntRM16B i || (popcntRM16B i || (bsrRM16B i)))))))))))))))))))))))

end KrakenRefinement.Sim.BitCount.Classify
