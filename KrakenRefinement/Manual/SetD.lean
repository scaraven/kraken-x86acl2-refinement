import KrakenRefinement.HeadlineExtX
import KrakenRefinement.Manual.Statement
import KrakenRefinement.Ext.UpstreamOps.U2
-- Batch predicates over `xstepM` (stage U2): one `import` line per batch.
import KrakenRefinement.Manual.Sim.Vpsrld
import KrakenRefinement.Manual.Sim.Vmovq
import KrakenRefinement.Manual.Sim.VmovGpr
import KrakenRefinement.Manual.Sim.Legacy
import KrakenRefinement.Manual.Sim.Evex
import KrakenRefinement.Manual.Sim.LegacyMem
import KrakenRefinement.Manual.Sim.VmovMem
import KrakenRefinement.Manual.Sim.EvexMem
import KrakenRefinement.Manual.Sim.EvexMemI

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
  ∨ VexMovqRR i
  ∨ VexMovGpr i
  ∨ SseShufRR i
  ∨ ShaRR i
  ∨ EvexMovRR i
  ∨ EvexProrRI i
  ∨ EvexPsrldZ i
  ∨ EvexTernRRI i
  ∨ SseShufM i
  ∨ ShaM i
  ∨ VexMovMem i
  ∨ EvexMovMem i
  ∨ EvexArithMem i

theorem instrSimM_empty {E : Encoder} : InstrSimForM E (fun _ => False) :=
  fun _ _ _ _ _ _ _ h => h.elim

/-- Every `S_D` form is simulated over `xstepM`. -/
theorem instrSimM_D : InstrSimForM Enc.encX S_D := by
  delta S_D
  repeat' first
    | with_reducible apply instrSimM_or
    | exact instrSimM_empty
    | exact instrSimM_vexPsrldRI
    | exact instrSimM_vexMovqRR
    | exact instrSimM_vexMovGpr
    | exact instrSimM_sseShufRR
    | exact instrSimM_shaRR
    | exact instrSimM_evexMovRR
    | exact instrSimM_evexProrRI
    | exact instrSimM_evexPsrldZ
    | exact instrSimM_evexTernRRI
    | exact instrSimM_sseShufM
    | exact instrSimM_shaM
    | exact instrSimM_vexMovMem
    | exact instrSimM_evexMovMem
    | exact instrSimM_evexArithMem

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

/-- Classifier for `VexMovqRR`. -/
def vexMovqRRB : Instr → Bool
  | .avx _ .W128 (.vmovq (.xmm _) (.xmm _)) => true
  | _ => false

theorem vexMovqRRB_sound {i : Instr} (h : vexMovqRRB i = true) : VexMovqRR i := by
  unfold vexMovqRRB at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

/-- Classifier for `VexMovGpr`. -/
def vexMovGprB : Instr → Bool
  | .avx _ .W128 (.vmovIn .W32 (.xmm _) (.reg (.low _ .W32))) => true
  | .avx _ .W128 (.vmovIn .W64 (.xmm _) (.reg (.low _ .W64))) => true
  | .avx _ .W128 (.vmovOut .W32 (.reg (.low _ .W32)) (.xmm _)) => true
  | .avx _ .W128 (.vmovOut .W64 (.reg (.low _ .W64)) (.xmm _)) => true
  | _ => false

theorem vexMovGprB_sound {i : Instr} (h : vexMovGprB i = true) : VexMovGpr i := by
  unfold vexMovGprB at h
  split at h
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · cases h

/-- Classifier for `SseShufRR`. -/
def sseShufRRB : Instr → Bool
  | .avx _ .W128 (.pshufb (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.palignr (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | .avx _ .W128 (.pblendw (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | _ => false

theorem sseShufRRB_sound {i : Instr} (h : sseShufRRB i = true) : SseShufRR i := by
  unfold sseShufRRB at h
  split at h
  · exact ⟨_, _, _, .int64 0, .inl rfl⟩
  · exact ⟨_, _, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `ShaRR`. -/
def shaRRB : Instr → Bool
  | .avx _ .W128 (.sha256rnds2 (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.sha256msg1 (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.sha256msg2 (.avx (.xmm _)) (.avx (.xmm _))) => true
  | _ => false

theorem shaRRB_sound {i : Instr} (h : shaRRB i = true) : ShaRR i := by
  unfold shaRRB at h
  split at h
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `EvexMovRR`. -/
def evexMovRRB : Instr → Bool
  | .avx _ .W128 (.vmovdqu32 (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vmovdqu32 (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ .W512 (.vmovdqu32 (.avx (.zmm _)) (.avx (.zmm _))) => true
  | .avx _ .W128 (.vmovdqa32 (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vmovdqa32 (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ .W512 (.vmovdqa32 (.avx (.zmm _)) (.avx (.zmm _))) => true
  | _ => false

theorem evexMovRRB_sound {i : Instr} (h : evexMovRRB i = true) : EvexMovRR i := by
  unfold evexMovRRB at h
  split at h
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr (.inl rfl)))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr (.inr (.inr rfl))))⟩
  · cases h

/-- Classifier for `EvexProrRI`. -/
def evexProrRIB : Instr → Bool
  | .avx _ .W128 (.vprord (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | .avx _ .W256 (.vprord (.avx (.ymm _)) (.avx (.ymm _)) _) => true
  | .avx _ .W512 (.vprord (.avx (.zmm _)) (.avx (.zmm _)) _) => true
  | _ => false

theorem evexProrRIB_sound {i : Instr} (h : evexProrRIB i = true) : EvexProrRI i := by
  unfold evexProrRIB at h
  split at h
  · exact ⟨_, _, _, _, .inl rfl⟩
  · exact ⟨_, _, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `EvexPsrldZ`. -/
def evexPsrldZB : Instr → Bool
  | .avx _ .W512 (.vpsrld (.avx (.zmm _)) (.avx (.zmm _)) _) => true
  | _ => false

theorem evexPsrldZB_sound {i : Instr} (h : evexPsrldZB i = true) : EvexPsrldZ i := by
  unfold evexPsrldZB at h
  split at h
  · exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- Classifier for `EvexTernRRI`. -/
def evexTernRRIB : Instr → Bool
  | .avx _ .W128 (.vpternlogd (.avx (.xmm _)) (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | .avx _ .W256 (.vpternlogd (.avx (.ymm _)) (.avx (.ymm _)) (.avx (.ymm _)) _) => true
  | .avx _ .W512 (.vpternlogd (.avx (.zmm _)) (.avx (.zmm _)) (.avx (.zmm _)) _) => true
  | _ => false

theorem evexTernRRIB_sound {i : Instr} (h : evexTernRRIB i = true) : EvexTernRRI i := by
  unfold evexTernRRIB at h
  split at h
  · exact ⟨_, _, _, _, _, .inl rfl⟩
  · exact ⟨_, _, _, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, _, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `SseShufM`. -/
def sseShufMB : Instr → Bool
  | .avx .W64 .W128 (.pshufb (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.palignr (.avx (.xmm _)) (.mem _) _) => true
  | .avx .W64 .W128 (.pblendw (.avx (.xmm _)) (.mem _) _) => true
  | _ => false

theorem sseShufMB_sound {i : Instr} (h : sseShufMB i = true) : SseShufM i := by
  unfold sseShufMB at h
  split at h
  · exact ⟨_, _, .int64 0, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `ShaM`. -/
def shaMB : Instr → Bool
  | .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.sha256msg1 (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.sha256msg2 (.avx (.xmm _)) (.mem _)) => true
  | _ => false

theorem shaMB_sound {i : Instr} (h : shaMB i = true) : ShaM i := by
  unfold shaMB at h
  split at h
  · exact ⟨_, _, .inl rfl⟩
  · exact ⟨_, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, .inr (.inr rfl)⟩
  · cases h

/-- Classifier for `VexMovMem`. -/
def vexMovMemB : Instr → Bool
  | .avx .W64 .W128 (.vmovIn .W32 (.xmm _) (.mem _)) => true
  | .avx .W64 .W128 (.vmovIn .W64 (.xmm _) (.mem _)) => true
  | .avx .W64 .W128 (.vmovOut .W32 (.mem _) (.xmm _)) => true
  | .avx .W64 .W128 (.vmovOut .W64 (.mem _) (.xmm _)) => true
  | _ => false

theorem vexMovMemB_sound {i : Instr} (h : vexMovMemB i = true) : VexMovMem i := by
  unfold vexMovMemB at h
  split at h
  · exact ⟨_, _, .inl rfl⟩
  · exact ⟨_, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, .inr (.inr (.inr rfl))⟩
  · cases h

/-- Classifier for `EvexMovMem`. -/
def evexMovMemB : Instr → Bool
  | .avx .W64 .W128 (.vmovdqu32 (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovdqu32 (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovdqa32 (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovdqa32 (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W512 (.vmovdqa32 (.avx (.zmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovdqu32 (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W256 (.vmovdqu32 (.mem _) (.avx (.ymm _))) => true
  | .avx .W64 .W512 (.vmovdqu32 (.mem _) (.avx (.zmm _))) => true
  | .avx .W64 .W128 (.vmovdqa32 (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W256 (.vmovdqa32 (.mem _) (.avx (.ymm _))) => true
  | .avx .W64 .W512 (.vmovdqa32 (.mem _) (.avx (.zmm _))) => true
  | _ => false

theorem evexMovMemB_sound {i : Instr} (h : evexMovMemB i = true) : EvexMovMem i := by
  unfold evexMovMemB at h
  split at h
  · exact ⟨_, _, .inl rfl⟩
  · exact ⟨_, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inl rfl)))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))⟩
  · cases h

/-- Classifier for `EvexArithMem`. -/
def evexArithMemB : Instr → Bool
  | .avx .W64 .W128 (.vprord (.avx (.xmm _)) (.mem _) _) => true
  | .avx .W64 .W256 (.vprord (.avx (.ymm _)) (.mem _) _) => true
  | .avx .W64 .W512 (.vprord (.avx (.zmm _)) (.mem _) _) => true
  | .avx .W64 .W128 (.vpsrld (.avx (.xmm _)) (.mem _) _) => true
  | .avx .W64 .W256 (.vpsrld (.avx (.ymm _)) (.mem _) _) => true
  | .avx .W64 .W512 (.vpsrld (.avx (.zmm _)) (.mem _) _) => true
  | .avx .W64 .W128 (.vpternlogd (.avx (.xmm _)) (.avx (.xmm _)) (.mem _) _) => true
  | .avx .W64 .W256 (.vpternlogd (.avx (.ymm _)) (.avx (.ymm _)) (.mem _) _) => true
  | .avx .W64 .W512 (.vpternlogd (.avx (.zmm _)) (.avx (.zmm _)) (.mem _) _) => true
  | _ => false

theorem evexArithMemB_sound {i : Instr} (h : evexArithMemB i = true) : EvexArithMem i := by
  unfold evexArithMemB at h
  split at h
  · exact ⟨_, .mm0, _, _, .inl rfl⟩
  · exact ⟨_, .mm0, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, .mm0, _, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, .mm0, _, _, .inr (.inr (.inr (.inl rfl)))⟩
  · exact ⟨_, .mm0, _, _, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact ⟨_, .mm0, _, _, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  · exact ⟨_, _, _, _, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  · exact ⟨_, _, _, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  · exact ⟨_, _, _, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))⟩
  · cases h

/-- Classifier for `S_D`. -/
def dB (i : Instr) : Bool :=
  vexPsrldRIB i || vexMovqRRB i || vexMovGprB i || sseShufRRB i || shaRRB i || evexMovRRB i ||
    evexProrRIB i || evexPsrldZB i || evexTernRRIB i || sseShufMB i || shaMB i || vexMovMemB i ||
    evexMovMemB i || evexArithMemB i

-- The proof does not depend on the position of a batch in `S_D` (`true_or` and `or_true`).
set_option linter.unusedSimpArgs false in
theorem dB_sound {i : Instr} (h : dB i = true) : S_D i := by
  simp only [dB, Bool.or_eq_true] at h
  rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have h := vexPsrldRIB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := vexMovqRRB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := vexMovGprB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := sseShufRRB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := shaRRB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexMovRRB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexProrRIB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexPsrldZB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexTernRRIB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := sseShufMB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := shaMB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := vexMovMemB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexMovMemB_sound h
    simp only [S_D, h, true_or, or_true]
  · have h := evexArithMemB_sound h
    simp only [S_D, h, true_or, or_true]

/-- Every `S_D` instruction has a stage-U2 operation. -/
theorem D_u2Op : ∀ i, S_D i → u2OpB i = true := by
  intro i h
  rcases h with h | ⟨aw, a, b, e, h | h⟩ | ⟨aw, a, b, h⟩ | ⟨aw, x, r, h | h | h | h⟩ |
    ⟨aw, a, b, e, h | h | h⟩ | ⟨aw, a, b, h | h | h⟩ | ⟨aw, a, b, h | h | h | h | h | h⟩ |
    ⟨aw, a, b, e, h | h | h⟩ | ⟨aw, a, b, e, h⟩ | ⟨aw, a, b, x, e, h | h | h⟩ |
    ⟨a, mA, e, h | h | h⟩ | ⟨a, mA, h | h | h⟩ | ⟨x, mA, h | h | h | h⟩ |
    ⟨x, mA, h | h | h | h | h | h | h | h | h | h | h | h⟩ |
    ⟨a, b, mA, e, h | h | h | h | h | h | h | h | h⟩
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
