import Kraken.X64.Semantics

/-!
# Stage S4 (read-modify-write): Boolean classifier (light: imports only Kraken)

`rmwAluB` mirrors `S_rmwAlu` (`Sim/Forms/Rmw.lean`): `op [m], r`, `op r, [m]` and `op [m], imm`
for `op` in `add or and sub xor cmp test`, any width, address size 64, the memory operand a base
register with an optional index and a displacement. Soundness: `Sim/Forms/Rmw/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- The memory forms of `add or and sub xor cmp test` at address size 64 with a base register. -/
def rmwAluB : Instr → Bool
  | .regular .W64 _ (.add (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.or (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.and (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.sub (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.xor (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.cmp (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.test (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.add (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.or (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.and (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.sub (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.xor (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.cmp (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.test (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.add (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.or (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.and (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.sub (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.test (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
