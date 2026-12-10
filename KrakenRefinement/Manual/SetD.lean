import KrakenRefinement.HeadlineExtX
import KrakenRefinement.Manual.Statement
import KrakenRefinement.Ext.UpstreamOps.U2
-- Batch predicates over `xstepM` (stage U2): one `import` line per batch.
import KrakenRefinement.Manual.Sim.Vpsrld

/-!
# Stage U2: `S_D`, the forms proved over the step with manual semantics

`S_D` is the disjunction of the landed batches whose instructions the vendored model has no
semantics for and which are simulated against `xstepM` (`Manual/Step.lean`), the model extended
by the hand-written SDM semantics (`Manual/`). `S_extM := S_extX ∨ S_D`.

* `instrSimM_D`: every `S_D` form is simulated over `xstepM`;
* `dB`: a Boolean classifier, sound for `S_D` (`dB_sound`);
* `extX_le_extM`, `D_le_extM`: the two parts of `S_extM`;
* `D_not_extX`: no `S_D` instruction is in `S_extX` (every `S_D` operation is one of stage U2's,
  `extX_not_u2Op`), so `S_extM` adds instructions and changes no `S_extX` encoding.

A new batch appends a disjunct to `S_D`, an arm to `instrSimM_D`, a classifier to `dB` and a
case to `D_u2Op`.
-/

namespace KrakenRefinement.Manual

open KrakenRefinement.Ext

set_option linter.unusedVariables false in
/-- Group D (stage U2): the forms with hand-written semantics, the disjunction of the landed
batches. -/
def S_D (i : Instr) : Prop :=
  False
  ∨ VexPsrldRI i

theorem instrSimM_empty {E : Encoder} : InstrSimForM E (fun _ => False) :=
  fun _ _ _ _ _ _ _ h => h.elim

/-- Every `S_D` form is simulated over `xstepM`. -/
theorem instrSimM_D : InstrSimForM Enc.encX S_D := by
  delta S_D
  repeat' first
    | with_reducible apply instrSimM_or
    | exact instrSimM_empty
    | exact instrSimM_vexPsrldRI

/-- Classifier for `VexPsrldRI`. -/
def vexPsrldRIB : Instr → Bool
  | .avx _ .W128 (.vpsrld (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | .avx _ .W256 (.vpsrld (.avx (.ymm _)) (.avx (.ymm _)) _) => true
  | _ => false

theorem vexPsrldRIB_sound {i : Instr} (h : vexPsrldRIB i = true) : VexPsrldRI i := by
  unfold vexPsrldRIB at h
  split at h
  · exact ⟨_, _, _, _, .inl rfl⟩
  · exact ⟨_, _, _, _, .inr rfl⟩
  · cases h

/-- Classifier for `S_D`. -/
def dB (i : Instr) : Bool := vexPsrldRIB i

-- `true_or` is unused while `VexPsrldRI` is the last disjunct of `S_D`; it keeps the proof
-- working when a later batch is appended after it.
set_option linter.unusedSimpArgs false in
theorem dB_sound {i : Instr} (h : dB i = true) : S_D i := by
  simp only [dB] at h
  have h := vexPsrldRIB_sound h
  simp only [S_D, h, true_or, or_true]

/-- Every `S_D` instruction has a stage-U2 operation. -/
theorem D_u2Op : ∀ i, S_D i → u2OpB i = true := by
  intro i h
  rcases h with h | ⟨aw, a, b, e, h | h⟩
  · exact h.elim
  all_goals (subst h; rfl)

/-- The instructions proved over the model with manual semantics. -/
def S_extM (i : Instr) : Prop := S_extX i ∨ S_D i

theorem extX_le_extM : ∀ i, S_extX i → S_extM i := fun _ h => Or.inl h

theorem D_le_extM : ∀ i, S_D i → S_extM i := fun _ h => Or.inr h

/-- No `S_D` instruction is in `S_extX`. -/
theorem D_not_extX : ∀ i, S_D i → ¬ S_extX i := fun i hD hX => by
  have := extX_not_u2Op i hX
  rw [D_u2Op i hD] at this
  cases this

end KrakenRefinement.Manual
