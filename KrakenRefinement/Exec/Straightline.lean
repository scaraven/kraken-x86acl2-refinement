import KrakenRefinement.Exec.Param

/-!
# `Executable.straightline` is a chain of `Executable.step`s

`Executable.step e s` (what `step1` uses) interprets `e.directivesAtAddress s.pc`, the run of
directives that start at `s.pc`. `Executable.straightline e s` (what `eval` uses) interprets
`e.directivesFromAddress s.pc`: that run AND every directive after it, falling through until a
jump or the end of the program.

Under `AddrDeterminesOffset e` (two directives at one address have the same offset; this is
`Host.addr_determines_offset`):

* `straightline_leaf`: every leaf of the straightline tree is reached from `s` by a finite chain
  of `Step1Leaf` transitions (each a leaf of one `Executable.step` tree);
* `straightline_fails`: a failure of the straightline tree is a failure of the step tree of some
  state reached from `s` that way.

The proof splits `directivesFromAddress pc` into the run at `pc` and the rest, which starts at the
address `pc'` right after the run and is exactly `directivesFromAddress pc'` (no earlier directive
sits at `pc'`, by `AddrDeterminesOffset`). The run is interpreted with different `next`
continuations by the two interpreters, which `directive_interp_rel` relates.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Exec

/-! ## Vocabulary -/

/-- Finite chains of `R`-transitions (reflexive-transitive closure). -/
inductive Steps {α : Type _} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Steps R a a
  | head {a b c : α} : R a b → Steps R b c → Steps R a c

theorem Steps.trans {α : Type _} {R : α → α → Prop} {a b c : α} (h₁ : Steps R a b)
    (h₂ : Steps R b c) : Steps R a c := by
  induction h₁ with
  | refl => exact h₂
  | head h _ ih => exact .head h (ih h₂)

theorem Steps.single {α : Type _} {R : α → α → Prop} {a b : α} (h : R a b) : Steps R a b :=
  .head h (.refl b)

/-- `t` is an outcome of one Kraken step from `s`: a `.done t` leaf of the tree that `step1`
evaluates, under some resolution of `undefined`. -/
def Step1Leaf (e : Executable) (labels : Labels) (s t : MachineState) : Prop :=
  Leaf (e.step s .done labels) t

/-- Directives at equal addresses have equal offsets (`Host.addr_determines_offset`). -/
def AddrDeterminesOffset (e : Executable) : Prop :=
  ∀ j k, e.addrOf j = e.addrOf k → e.sizeBefore j = e.sizeBefore k

/-! ## Proof helpers -/

/-- `Directives.interp` with separate continuations for the end of the list and for jumps. -/
private def interpK [Labels] : List (Kraken.Sized Directive) → MachineData → Int64 →
    (Int64 → MachineData → Effects) → (Int64 → MachineData → Effects) → Effects
  | [], s, pc, endK, _ => endK pc s
  | c :: ds, s, pc, endK, jmpK =>
    c.directive.interp s ⟨pc, pc + .ofNat c.size⟩
      (fun s => interpK ds s (pc + .ofNat c.size) endK jmpK) jmpK

/-- The address after a list of directives starting at `pc`. -/
private def endPc : List (Kraken.Sized Directive) → Int64 → Int64
  | [], pc => pc
  | c :: ds, pc => endPc ds (pc + .ofNat c.size)

private theorem interp_eq_interpK [Labels] (ds : List (Kraken.Sized Directive)) (s : MachineData)
    (pc : Int64) (ret : Int64 → MachineData → Effects) :
    Directives.interp ds s pc ret = interpK ds s pc ret ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    obtain ⟨dir, sz⟩ := c
    simp only [Directives.interp, interpK, ih]

private theorem interpK_append [Labels] (xs ys : List (Kraken.Sized Directive)) (s : MachineData)
    (pc : Int64) (endK jmpK : Int64 → MachineData → Effects) :
    interpK (xs ++ ys) s pc endK jmpK = interpK xs s pc (fun pc s => interpK ys s pc endK jmpK) jmpK := by
  induction xs generalizing s pc with
  | nil => rfl
  | cons c xs ih => simp only [List.cons_append, interpK, ih]

private theorem interpK_rel [Labels] {L : MachineState → Effects → Prop} (xs : List (Kraken.Sized Directive))
    (s : MachineData) (pc : Int64) {e₁ e₂ j₁ j₂ : Int64 → MachineData → Effects}
    (he : ∀ d, TreeRel L (e₁ (endPc xs pc) d) (e₂ (endPc xs pc) d))
    (hj : ∀ q d, TreeRel L (j₁ q d) (j₂ q d)) :
    TreeRel L (interpK xs s pc e₁ j₁) (interpK xs s pc e₂ j₂) := by
  induction xs generalizing s pc with
  | nil => exact he s
  | cons c xs ih => exact directive_interp_rel _ _ _ (fun d => ih _ _ he) hj

section Exe
variable (e : Executable)

private theorem map_toSized_withAddresses : e.withAddresses.map (·.toSized) = e.program :=
  Kraken.Executable.withAddresses_map_snd e.program e.startAddr

private theorem length_withAddresses : e.withAddresses.length = e.program.length := by
  rw [← List.length_map (f := (·.toSized)), map_toSized_withAddresses]

private theorem getElem_withAddresses_addr (k : Nat) (hk : k < e.withAddresses.length) :
    e.withAddresses[k].addr = e.addrOf k := by
  have h := Kraken.Executable.getElem?_withAddresses_eq e k
  rw [List.getElem?_eq_getElem hk] at h
  obtain ⟨c, _, hc⟩ := Option.map_eq_some_iff.mp h.symm
  rw [← hc]

private theorem endPc_take_drop {i n : Nat} (h : i + n ≤ e.program.length) :
    endPc ((e.program.drop i).take n) (e.addrOf i) = e.addrOf (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i < e.program.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, endPc,
      ← Kraken.Executable.addrOf_succ e (List.getElem?_eq_getElem hi),
      ih (i := i + 1) (by omega), Nat.add_right_comm, Nat.add_assoc]

/-- The suffix from `i` is its first `r` elements followed by the suffix from `i + r`. -/
private theorem drop_eq_take_append_drop {α : Type _} (l : List α) (i r : Nat) :
    l.drop i = (l.drop i).take r ++ l.drop (i + r) := by
  rw [← List.drop_drop, List.take_append_drop]

/-- Minimal element of a nonempty set of naturals (no Mathlib here). -/
private theorem exists_least {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, P j ∧ ∀ k, k < j → ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hpk⟩ := hm
      exact ih k hk hpk
    · exact ⟨n, h, fun k hk hpk => hm ⟨k, hk, hpk⟩⟩

variable {e}

/-- Under `AddrDeterminesOffset`, equal addresses are equal offsets. -/
private theorem addrOf_eq_iff (hado : AddrDeterminesOffset e) (j k : Nat) :
    e.addrOf j = e.addrOf k ↔ e.sizeBefore j = e.sizeBefore k :=
  ⟨hado j k, fun h => by simp only [Kraken.Executable.addrOf, h]⟩

/-- The decomposition of the directives from address `addrOf i`, when no earlier directive sits at
that address: the run at `addrOf i` (`directivesAtAddress`) followed by the directives from index
`i + r`, where `i + r` is the first index after `i` at a different address. -/
private theorem split_from (hado : AddrDeterminesOffset e) {i : Nat} (hi : i < e.program.length)
    (hfirst : ∀ k, k < i → e.addrOf k ≠ e.addrOf i) :
    ∃ r, 0 < r ∧ i + r ≤ e.program.length ∧
      e.directivesAtAddress (e.addrOf i) = (e.program.drop i).take r ∧
      e.directivesFromAddress (e.addrOf i) = (e.program.drop i).take r ++ e.program.drop (i + r) ∧
      (i + r < e.program.length → ∀ k, k < i + r → e.addrOf k ≠ e.addrOf (i + r)) := by
  have hdrop := Kraken.Executable.withAddresses_dropWhile_addrOf e i i rfl hfirst
  have hlenW := length_withAddresses e
  obtain ⟨ws, hws_def⟩ : ∃ ws, ws = e.withAddresses.drop i := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = ws.findIdx (fun x => !decide (x.addr = e.addrOf i)) := ⟨_, rfl⟩
  have hws : ∀ j (hj : j < ws.length), ws[j].addr = e.addrOf (i + j) := fun j hj => by
    subst hws_def
    simp only [List.getElem_drop]
    exact getElem_withAddresses_addr e _ _
  have hwslen : ws.length = e.program.length - i := by simp [hws_def, hlenW]
  have hr_le : r ≤ ws.length := hr_def ▸ List.findIdx_le_length
  -- inside the run every address is `addrOf i`
  have hrun : ∀ j, j < r → e.addrOf (i + j) = e.addrOf i := fun j hj => by
    have h := List.not_of_lt_findIdx (hr_def ▸ hj)
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h
    rwa [hws] at h
  -- the first index after the run (if any) has another address
  have hend : ∀ hlt : r < ws.length, e.addrOf (i + r) ≠ e.addrOf i := fun hlt => by
    have h := List.findIdx_getElem (w := hr_def ▸ hlt)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
    rw [hws] at h
    rwa [← hr_def] at h
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exact absurd (by rw [h0, Nat.add_zero]) (hend (by omega))
    · exact h0
  have hmap : ws.map (·.toSized) = e.program.drop i := by
    rw [hws_def, List.map_drop, map_toSized_withAddresses]
  refine ⟨r, hr_pos, by omega, ?_, ?_, ?_⟩
  · show ((e.withAddresses.dropWhile _).takeWhile _).map _ = _
    rw [hdrop, List.takeWhile_eq_take_findIdx_not, List.map_take, ← hws_def, hmap]
    rw [← hr_def]
  · show (e.withAddresses.dropWhile _).map _ = _
    rw [hdrop, ← hws_def, hmap, ← drop_eq_take_append_drop]
  · intro hlt k hk heq
    apply hend (by omega)
    have hsb := hado k (i + r) heq
    rw [addrOf_eq_iff hado]
    by_cases hki : k ≤ i
    · have h1 := e.sizeBefore_mono hki
      have h2 := e.sizeBefore_mono (Nat.le_add_right i r)
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_le hki))
      have := hado _ _ (hrun j (by omega))
      omega

end Exe

/-! ## A sufficient condition: no address wrap-around -/

theorem sizeBefore_le_total (e : Executable) (j : Nat) :
    e.sizeBefore j ≤ e.sizeBefore e.program.length := by
  by_cases h : j ≤ e.program.length
  · exact e.sizeBefore_mono h
  · simp only [Kraken.Executable.sizeBefore,
      List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_le h)), List.take_length, Nat.le_refl]

/-- A program whose bytes end below `2^64` (as an unsigned address) satisfies
`AddrDeterminesOffset`. -/
theorem addrDeterminesOffset_of_lt (e : Executable)
    (h : e.startAddr.toBitVec.toNat + e.sizeBefore e.program.length < 2 ^ 64) :
    AddrDeterminesOffset e := by
  intro j k hjk
  have hj := sizeBefore_le_total e j
  have hk := sizeBefore_le_total e k
  have := congrArg (fun a : Int64 => a.toBitVec.toNat) hjk
  simp only [Kraken.Executable.addrOf, Int64.toBitVec_add, BitVec.toNat_add,
    Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := e.sizeBefore j) (by omega),
    Nat.mod_eq_of_lt (a := e.sizeBefore k) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

/-! ## The straightline/step correspondence -/

section Main
variable {e : Executable} [labels : Labels]

/-- `Executable.step` is the run at `s.pc`, in `interpK` form. -/
private theorem step_eq (s : MachineState) :
    e.step s .done labels =
      interpK (e.directivesAtAddress s.pc) s.data s.pc (fun pc s => .done ⟨s, pc⟩)
        (fun pc s => .done ⟨s, pc⟩) :=
  interp_eq_interpK _ _ _ _

/-- The relation between leaves of one step's run and what `straightline` substitutes for them. -/
private def SubstRel (rest : List (Kraken.Sized Directive)) (pc' : Int64) (y : MachineState)
    (u : Effects) : Prop :=
  u = .done y ∨ ∃ d, y = ⟨d, pc'⟩ ∧ u = interpK rest d pc' (fun pc s => .done ⟨s, pc⟩)
    (fun pc s => .done ⟨s, pc⟩)

/-- The induction behind both main lemmas: the tree of the directives from index `i` on, started at
`addrOf i`, compared with one step. -/
private theorem drop_rel (hado : AddrDeterminesOffset e) {i : Nat} (hi : i < e.program.length)
    (hfirst : ∀ k, k < i → e.addrOf k ≠ e.addrOf i) (d : MachineData) :
    ∃ r, 0 < r ∧ i + r ≤ e.program.length ∧
      (i + r < e.program.length → ∀ k, k < i + r → e.addrOf k ≠ e.addrOf (i + r)) ∧
      TreeRel (SubstRel (e.program.drop (i + r)) (e.addrOf (i + r)))
        (e.step ⟨d, e.addrOf i⟩ .done labels)
        (interpK (e.program.drop i) d (e.addrOf i) (fun pc s => .done ⟨s, pc⟩)
          (fun pc s => .done ⟨s, pc⟩)) := by
  obtain ⟨r, hr, hle, hat, hfrom, hnext⟩ := split_from hado hi hfirst
  refine ⟨r, hr, hle, hnext, ?_⟩
  rw [step_eq, hat]
  conv => rhs; rw [drop_eq_take_append_drop _ i r, interpK_append]
  refine interpK_rel _ _ _ (fun d' => ?_) (fun q d' => .done (.inl rfl))
  simp only
  rw [endPc_take_drop e hle]
  exact .done (.inr ⟨d', rfl, rfl⟩)

private theorem drop_leaf (hado : AddrDeterminesOffset e) :
    ∀ (n i : Nat), e.program.length - i = n →
      (i < e.program.length → ∀ k, k < i → e.addrOf k ≠ e.addrOf i) →
      ∀ (d : MachineData) (x : MachineState),
      Leaf (interpK (e.program.drop i) d (e.addrOf i) (fun pc s => .done ⟨s, pc⟩)
        (fun pc s => .done ⟨s, pc⟩)) x →
      Steps (Step1Leaf e labels) ⟨d, e.addrOf i⟩ x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hn hfirst d x hx
    by_cases hi : i < e.program.length
    · obtain ⟨r, hr, hle, hnext, hrel⟩ := drop_rel hado hi (hfirst hi) d
      obtain ⟨y, u, hy, hu, hux⟩ := hrel.leaf hx
      rcases hu with rfl | ⟨d', rfl, rfl⟩
      · cases hux
        exact .single hy
      · exact .head hy (ih (e.program.length - (i + r)) (by omega) (i + r) rfl hnext d' x hux)
    · rw [List.drop_eq_nil_of_le (by omega)] at hx
      cases hx
      exact .refl _

private theorem drop_fails (hado : AddrDeterminesOffset e) :
    ∀ (n i : Nat), e.program.length - i = n →
      (i < e.program.length → ∀ k, k < i → e.addrOf k ≠ e.addrOf i) →
      ∀ (d : MachineData),
      Fails (interpK (e.program.drop i) d (e.addrOf i) (fun pc s => .done ⟨s, pc⟩)
        (fun pc s => .done ⟨s, pc⟩)) →
      ∃ t, Steps (Step1Leaf e labels) ⟨d, e.addrOf i⟩ t ∧ Fails (e.step t .done labels) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hn hfirst d hf
    by_cases hi : i < e.program.length
    · obtain ⟨r, hr, hle, hnext, hrel⟩ := drop_rel hado hi (hfirst hi) d
      rcases hrel.fails hf with h | ⟨y, u, hy, hu, hfu⟩
      · exact ⟨_, .refl _, h⟩
      · rcases hu with rfl | ⟨d', rfl, rfl⟩
        · cases hfu
        · obtain ⟨t, ht, htf⟩ :=
            ih (e.program.length - (i + r)) (by omega) (i + r) rfl hnext d' hfu
          exact ⟨t, .head hy ht, htf⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at hf
      cases hf

/-- The straightline tree from `s` is the tree of the directives from the first index at `s.pc`,
or the leaf `s` if no directive starts at `s.pc`. -/
private theorem straightline_cases (s : MachineState) :
    (∃ i, i < e.program.length ∧ e.addrOf i = s.pc ∧ (∀ k, k < i → e.addrOf k ≠ e.addrOf i) ∧
      e.straightline s .done labels =
        interpK (e.program.drop i) s.data (e.addrOf i) (fun pc s => .done ⟨s, pc⟩)
          (fun pc s => .done ⟨s, pc⟩)) ∨
    e.straightline s .done labels = .done s := by
  by_cases hex : ∃ i, i < e.program.length ∧ e.addrOf i = s.pc
  · obtain ⟨i, ⟨hi, hia⟩, hmin⟩ := exists_least (P := fun i => i < e.program.length ∧
      e.addrOf i = s.pc) hex.choose_spec
    have hfirst : ∀ k, k < i → e.addrOf k ≠ e.addrOf i := fun k hk hka =>
      hmin k hk ⟨by omega, hka.trans hia⟩
    refine .inl ⟨i, hi, hia, hfirst, ?_⟩
    show Directives.interp (e.directivesFromAddress s.pc) s.data s.pc _ = _
    rw [interp_eq_interpK, ← hia]
    congr 1
    show (e.withAddresses.dropWhile _).map _ = _
    rw [Kraken.Executable.withAddresses_dropWhile_addrOf e i i rfl hfirst, List.map_drop,
      map_toSized_withAddresses]
  · refine .inr ?_
    show Directives.interp (e.directivesFromAddress s.pc) s.data s.pc _ = _
    have hnil : e.directivesFromAddress s.pc = [] := by
      show (e.withAddresses.dropWhile _).map _ = _
      have hall : ∀ x ∈ e.withAddresses, (!decide (x.addr ≠ s.pc)) = false := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        rw [getElem_withAddresses_addr e k hk]
        have := length_withAddresses e
        simp only [ne_eq, decide_not, Bool.not_not, decide_eq_false_iff_not]
        exact fun h => hex ⟨k, by omega, h⟩
      rw [List.dropWhile_eq_drop_findIdx_not, List.findIdx_eq_length.mpr hall, List.drop_length,
        List.map_nil]
    rw [hnil]
    rfl

/-- **Straightline leaves are step chains.** Every leaf of the tree `eval` evaluates from `s`
(`Executable.straightline`) is reached from `s` by finitely many `Step1Leaf` transitions. -/
theorem straightline_leaf (hado : AddrDeterminesOffset e) {s x : MachineState}
    (h : Leaf (e.straightline s .done labels) x) : Steps (Step1Leaf e labels) s x := by
  rcases straightline_cases (labels := labels) s with ⟨i, hi, hia, hfirst, heq⟩ | heq
  · rw [heq] at h
    have := drop_leaf hado _ i rfl (fun _ => hfirst) s.data x h
    rwa [hia] at this
  · rw [heq] at h
    cases h
    exact .refl _

/-- **Straightline failures are step failures.** A reachable failure of the straightline tree
from `s` is a reachable failure of the step tree of some state reached from `s` by `Step1Leaf`
transitions. -/
theorem straightline_fails (hado : AddrDeterminesOffset e) {s : MachineState}
    (h : Fails (e.straightline s .done labels)) :
    ∃ t, Steps (Step1Leaf e labels) s t ∧ Fails (e.step t .done labels) := by
  rcases straightline_cases (labels := labels) s with ⟨i, hi, hia, hfirst, heq⟩ | heq
  · rw [heq] at h
    have := drop_fails hado _ i rfl (fun _ => hfirst) s.data h
    rwa [hia] at this
  · rw [heq] at h
    cases h

end Main

end KrakenRefinement.Exec
