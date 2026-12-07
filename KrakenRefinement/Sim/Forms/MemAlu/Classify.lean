import Kraken.X64.Semantics

/-!
# B3 `MemAlu`: Boolean form classifiers (light: imports only Kraken)

One `Bool` function per form predicate of `S_memAlu`, and their disjunction `memAluB`, so that
membership can be decided by kernel evaluation on concrete programs (`test/c2-memAlu/`).
Soundness: `memAluB_sound` (`Sim/Forms/MemAlu/Sound.lean`).
-/

namespace KrakenRefinement.Sim.MemAlu

/-- `xor [b + e], r64` (`XorMR64`). -/
def xorMR64B : Instr → Bool
  | .regular .W64 .W64 (.xor (.mem ⟨some (.reg _), none, _⟩) (.regOrMem (.reg (.low _ .W64)))) =>
    true
  | _ => false

/-- `xor r64, [b + e]` or `xor r64, [b + x*s + e]` (`XorRM64`). -/
def xorRM64B : Instr → Bool
  | .regular .W64 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) =>
    true
  | _ => false

/-- `lea r64, [b + e]` or `lea r64, [b + x*s + e]` (`Lea64`). -/
def lea64B : Instr → Bool
  | .regular .W64 .W64 (.lea (.low _ .W64) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- The Boolean mirror of `S_memAlu`. -/
def memAluB (i : Instr) : Bool := xorMR64B i || xorRM64B i || lea64B i

end KrakenRefinement.Sim.MemAlu
