import Kraken.X64.Semantics

/-!
# Stage T4 (round 3, `S_t4Shxd16`): Boolean classifier (light: imports only Kraken)

`t4Shxd16B` mirrors `S_t4Shxd16` (`Sim/Forms/T4/Shxd16Forms.lean`): `shld`/`shrd` with a 16-bit
register destination, a 16-bit register source and an imm8 or `cl` count, any address-size tag.
Soundness: `Sim/Forms/T4/SoundShxd16.lean`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- `shld r16, r16, imm8`. -/
def shldI16B : Instr → Bool
  | .regular _ .W16 (.shld (.reg (.low _ .W16)) (.low _ .W16) (.imm8 _)) => true
  | _ => false

/-- `shld r16, r16, cl`. -/
def shldCL16B : Instr → Bool
  | .regular _ .W16 (.shld (.reg (.low _ .W16)) (.low _ .W16) .cl) => true
  | _ => false

/-- `shrd r16, r16, imm8`. -/
def shrdI16B : Instr → Bool
  | .regular _ .W16 (.shrd (.reg (.low _ .W16)) (.low _ .W16) (.imm8 _)) => true
  | _ => false

/-- `shrd r16, r16, cl`. -/
def shrdCL16B : Instr → Bool
  | .regular _ .W16 (.shrd (.reg (.low _ .W16)) (.low _ .W16) .cl) => true
  | _ => false

/-- The Boolean mirror of `S_t4Shxd16`. -/
def t4Shxd16B (i : Instr) : Bool :=
  shldI16B i || shldCL16B i || shrdI16B i || shrdCL16B i

end KrakenRefinement.Sim.T4.Classify
