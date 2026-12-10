import Kraken.X64.Semantics

/-!
# Stage T4 (round 3, `S_t4Shxd16M`): Boolean classifier (light: imports only Kraken)

`t4Shxd16MB` mirrors `S_t4Shxd16M` (`Sim/Forms/T4/Shxd16M.lean`): `shld`/`shrd` with a 16-bit
memory destination `[b + ix + e]` (a register base, address size 64), a 16-bit register source
and an imm8 or `cl` count. Soundness: `Sim/Forms/T4/SoundShxd16M.lean`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- `shld word [m], r16, imm8`. -/
def shldMI16B : Instr → Bool
  | .regular .W64 .W16 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ .W16) (.imm8 _)) => true
  | _ => false

/-- `shld word [m], r16, cl`. -/
def shldMCL16B : Instr → Bool
  | .regular .W64 .W16 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ .W16) .cl) => true
  | _ => false

/-- `shrd word [m], r16, imm8`. -/
def shrdMI16B : Instr → Bool
  | .regular .W64 .W16 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ .W16) (.imm8 _)) => true
  | _ => false

/-- `shrd word [m], r16, cl`. -/
def shrdMCL16B : Instr → Bool
  | .regular .W64 .W16 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ .W16) .cl) => true
  | _ => false

/-- The Boolean mirror of `S_t4Shxd16M`. -/
def t4Shxd16MB (i : Instr) : Bool :=
  shldMI16B i || shldMCL16B i || shrdMI16B i || shrdMCL16B i

end KrakenRefinement.Sim.T4.Classify
