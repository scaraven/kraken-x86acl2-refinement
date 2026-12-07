import Std.Data.ExtHashMap.Lemmas

/-!
# Deciding facts about extensional hash maps by listing their keys

R's memory clauses quantify over every key of a `Std.ExtHashMap`, which has no key listing. A
checker is handed a list `l` of keys instead and checks that `l` is complete: erasing every key of
`l` leaves the empty map (`coversB`). Then every key of the map is in `l` (`mem_of_coversB`), so a
clause over the map's keys reduces to a check over `l`.
-/

namespace KrakenRefinement.Check

open Std

section
variable {α β : Type} [BEq α] [LawfulBEq α] [Hashable α]

/-- `m` with every key of `l` erased. -/
def eraseAll (m : ExtHashMap α β) (l : List α) : ExtHashMap α β := l.foldl (fun m a => m.erase a) m

@[simp] theorem eraseAll_nil (m : ExtHashMap α β) : eraseAll m [] = m := rfl

@[simp] theorem eraseAll_cons (m : ExtHashMap α β) (a : α) (l : List α) :
    eraseAll m (a :: l) = eraseAll (m.erase a) l := rfl

/-- Erasing keys other than `a` does not change the lookup at `a`. -/
theorem getElem?_eraseAll {l : List α} {a : α} (ha : a ∉ l) :
    ∀ (m : ExtHashMap α β), (eraseAll m l)[a]? = m[a]? := by
  induction l with
  | nil => intro m; rfl
  | cons b l ih =>
    intro m
    simp only [List.mem_cons, not_or] at ha
    rw [eraseAll_cons, ih ha.2, ExtHashMap.getElem?_erase]
    have : (b == a) = false := by simpa using Ne.symm ha.1
    simp [this]

/-- A key outside `l` that is in `m` survives `eraseAll`. -/
theorem mem_eraseAll {l : List α} {a : α} (ha : a ∉ l) {m : ExtHashMap α β} (hm : a ∈ m) :
    a ∈ eraseAll m l := by
  rw [← ExtHashMap.isSome_getElem?_iff_mem, getElem?_eraseAll ha, ExtHashMap.isSome_getElem?_iff_mem]
  exact hm

/-- `l` lists every key of `m` (it may list more). -/
def coversB (l : List α) (m : ExtHashMap α β) : Bool := (eraseAll m l).isEmpty

/-- **Soundness of `coversB`.** -/
theorem mem_of_coversB {l : List α} {m : ExtHashMap α β} (h : coversB l m = true) {a : α}
    (ha : a ∈ m) : a ∈ l := by
  refine Classical.byContradiction fun hl => ?_
  have hmem := mem_eraseAll hl ha
  rw [coversB, ExtHashMap.isEmpty_iff] at h
  rw [h] at hmem
  exact ExtHashMap.not_mem_empty hmem

/-- Two maps agree outside `l` when they agree after erasing `l`. -/
theorem getElem?_eq_of_eraseAll_eq {l : List α} {m m' : ExtHashMap α β}
    (h : eraseAll m l = eraseAll m' l) {a : α} (ha : a ∉ l) : m[a]? = m'[a]? := by
  rw [← getElem?_eraseAll ha m, ← getElem?_eraseAll ha m', h]

end

end KrakenRefinement.Check
