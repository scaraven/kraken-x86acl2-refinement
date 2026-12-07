import KrakenRefinement.Glue.Reduction
import KrakenRefinement.Statement.Witness

/-!
# Non-vacuity of the obligation's Kraken hypothesis

On the leaf `push %rbx; pop %rbx; ret` of `Statement/Witness.lean`, the three `step1C` facts
proved there become `instrEffect` facts at directives 0, 1, 2 through `step1_eq_instrEffect`. So the
hypothesis `(instrEffect k i s.data).All (fun s' => Q s' ∧ CanonSucc s')` of `InstrSimFor` is
satisfiable for real instructions, including a `ret` (a `jmp` continuation).
-/

namespace KrakenRefinement.Glue.Witness
open KrakenRefinement.Witness

section Leaf
attribute [local instance] leafHost

theorem push_instrEffect :
    (instrEffect 0 (.regular .W64 .W64 (.push (.reg (.low .rbx .W64)))) d0).All
      (fun s' => s' = ⟨d1, 0x401001⟩ ∧ CanonSucc s') := by
  rw [← step1_eq_instrEffect (s := ⟨d0, 0x401000⟩) rfl rfl]
  exact step_push

theorem pop_instrEffect :
    (instrEffect 1 (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64)))) d1).All
      (fun s' => s' = ⟨d2, 0x401002⟩ ∧ CanonSucc s') := by
  rw [← step1_eq_instrEffect (s := ⟨d1, 0x401001⟩) rfl rfl]
  exact step_pop

theorem ret_instrEffect :
    (instrEffect 2 (.regular .W64 .W64 .ret) d2).All (fun s' => leafPost s' ∧ CanonSucc s') := by
  rw [← step1_eq_instrEffect (s := ⟨d2, 0x401002⟩) rfl rfl]
  exact step_ret

end Leaf

end KrakenRefinement.Glue.Witness
