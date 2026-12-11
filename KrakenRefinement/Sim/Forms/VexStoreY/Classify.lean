import Kraken.X64.Semantics

/-!
# Stage P4 (round 4): Boolean classifier of `S_vexStoreY` (light: imports only Kraken)

`vexStoreYB` mirrors `S_vexStoreY` (`Sim/Forms/VexStoreY.lean`): the four VEX.256 stores
`[m] ← ymm` at address size 64 (any operand) and at address size 32 with a base-less operand
(`⟨none, _, _⟩`) or a base register (`⟨some (.reg _), _, _⟩`), so a `rip` base at address size
32 is rejected. Soundness: `Sim/Forms/VexStoreY/Sound.lean`.
-/

namespace KrakenRefinement.Sim.VexStoreY.Classify

/-- The VEX.256 stores to memory. -/
def vexStoreYB : Instr → Bool
  | .avx .W64 .W256 (.vmovups (.mem _) (.avx (.ymm _))) => true
  | .avx .W64 .W256 (.vmovdqu (.mem _) (.avx (.ymm _))) => true
  | .avx .W64 .W256 (.vmovaps (.mem _) (.avx (.ymm _))) => true
  | .avx .W64 .W256 (.vmovdqa (.mem _) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovups (.mem ⟨none, _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovups (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovdqu (.mem ⟨none, _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovdqu (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovaps (.mem ⟨none, _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovdqa (.mem ⟨none, _, _⟩) (.avx (.ymm _))) => true
  | .avx .W32 .W256 (.vmovdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _))) => true
  | _ => false

end KrakenRefinement.Sim.VexStoreY.Classify
