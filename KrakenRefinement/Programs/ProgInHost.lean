import KrakenRefinement.Programs.Layout
import KrakenRefinement.Statement.Defs

/-!
# `ProgIn` transfers from leanVM's program to the host program

`ElfFn.prog` is `f.code` surrounded by labels and `gap`s (`ElfFn.image?`), none of which is an
`.instr`. So `ProgIn S f.code` gives `ProgIn S f.prog`, for every `S` (`ElfFn.progIn_prog`).
-/

namespace KrakenRefinement.Programs

/-- `ProgIn` only looks at which instructions occur in the program. -/
theorem progIn_iff_mem {S : Instr → Prop} {p : Program} :
    ProgIn S p ↔ ∀ i, (.instr i : Directive) ∈ p → S i ∧ ¬ PopToRsp i := by
  constructor
  · intro h i hi
    obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi
    exact h k i (by simp [hk, hki])
  · intro h k i hk
    exact h i (List.mem_of_getElem? hk)

/-- The output of `anchors` contains no instruction. -/
theorem anchors_no_instr {cur : Nat} {ls : List (String × Nat)} {p : Program} {e : Nat}
    (h : anchors cur ls = some (p, e)) (i : Instr) : (.instr i : Directive) ∉ p := by
  induction ls generalizing cur p e with
  | nil =>
    simp only [anchors, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | cons le rest ih =>
    obtain ⟨l, a⟩ := le
    simp only [anchors] at h
    split at h
    · obtain ⟨⟨ds, e'⟩, hr, hde⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hde
      rw [← hde.1]
      simp [gap, ih hr]
    · simp at h

/-- `ProgIn` for the host program from `ProgIn` for leanVM's program. -/
theorem ElfFn.progIn_prog (f : ElfFn) {S : Instr → Prop} (h : ProgIn S f.code) :
    ProgIn S f.prog := by
  rw [progIn_iff_mem] at h ⊢
  intro i hi
  unfold ElfFn.prog at hi
  cases him : f.image? with
  | none => simp [him] at hi
  | some r =>
    obtain ⟨base, q, bs⟩ := r
    rw [him] at hi
    unfold ElfFn.image? at him
    simp only [bind, Option.bind_eq_some_iff] at him
    obtain ⟨bytes, -, ⟨p, e⟩, hpe, him⟩ := him
    split at him
    · obtain ⟨⟨q', e'⟩, hqe, him⟩ := Option.bind_eq_some_iff.mp him
      simp only [Option.some.injEq, Prod.mk.injEq] at him
      simp only [Option.map_some, Option.getD_some, ← him.2.1] at hi
      simp only [List.mem_append, List.mem_cons, gap, reduceCtorEq, false_or] at hi
      rcases hi with (hp | hc) | hq
      · exact absurd hp (anchors_no_instr hpe i)
      · exact h i hc
      · exact absurd hq (anchors_no_instr hqe i)
    · simp at him

end KrakenRefinement.Programs
