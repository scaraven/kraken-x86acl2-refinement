import KrakenRefinement.Lift.Step1

/-!
# Deciding `StackDiscipline` on a concrete program

`stackCheck p` is a Boolean reading of `StackDiscipline p`, evaluated by `decide +kernel` on the
vendored programs (`Headline/Step1.lean`); `stackDiscipline_of_check` is its soundness.
-/

namespace KrakenRefinement.Lift

/-- `Establishes`, as a Boolean. -/
def establishesB (i : Instr) : Bool :=
  match rspKind i with
  | .push | .pop => true
  | .access j => decide (j.toBitVec.toNat ≤ 2 ^ 12)
  | _ => false

/-- Directive `k` of `p` is an instruction satisfying `f`. -/
def instrAt (p : Program) (k : Nat) (f : Instr → Bool) : Bool :=
  match p[k]? with
  | some (.instr i) => f i
  | _ => false

/-- The obligations of `StackDiscipline` for instruction `i` at directive `k`. -/
def instrOk (p : Program) (k : Nat) (i : Instr) : Bool :=
  match rspKind i with
  | .other => false
  | .subRsp n => decide (n.toBitVec.toNat ≤ 2 ^ 12) &&
      (match k with
       | 0 => false
       | k' + 1 => instrAt p k' establishesB)
  | .addRsp _ => instrAt p (k + 1) fun i' => establishesB i' || rspKind i' == .ret
  | .branch l | .jmp l => p.any fun d => decide (d = (.label l : Directive))
  | _ => true

/-- `StackDiscipline`, as a Boolean. -/
def stackCheck (p : Program) : Bool :=
  (List.range p.length).all fun k =>
    match p[k]? with
    | some (.instr i) => instrOk p k i
    | _ => true

theorem establishes_of_B {i : Instr} (h : establishesB i = true) : Establishes i := by
  unfold establishesB at h
  unfold Establishes
  split at h
  · next h' => exact Or.inl h'
  · next h' => exact Or.inr (Or.inl h')
  · next j h' => exact Or.inr (Or.inr ⟨j, h', of_decide_eq_true h⟩)
  · exact absurd h (by simp)

theorem instrAt_spec {p : Program} {k : Nat} {f : Instr → Bool} (h : instrAt p k f = true) :
    ∃ i, p[k]? = some (.instr i : Directive) ∧ f i = true := by
  unfold instrAt at h
  split at h
  · next i hk => exact ⟨i, hk, h⟩
  · exact absurd h (by simp)

theorem label_of_contains {p : Program} {l : Kraken.Label}
    (h : (p.any fun d => decide (d = (.label l : Directive))) = true) :
    ∃ j : Nat, p[j]? = some (.label l : Directive) := by
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
  obtain rfl := of_decide_eq_true he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  exact ⟨j, hj⟩

/-- Soundness of the checker. -/
theorem stackDiscipline_of_check {p : Program} (h : stackCheck p = true) : StackDiscipline p := by
  intro k i hk
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  have hok : instrOk p k i = true := by
    have := List.all_eq_true.mp h k (List.mem_range.mpr hlt)
    simpa [hk] using this
  unfold instrOk at hok
  generalize hκ : rspKind i = κ at hok
  cases κ with
  | other => exact absurd hok (by simp)
  | subRsp n =>
    refine ⟨nofun, fun n' hn => ?_, nofun, fun l hl => by rcases hl with hl | hl <;> cases hl⟩
    cases hn
    obtain ⟨hb, hk'⟩ := Bool.and_eq_true_iff.mp hok
    refine ⟨of_decide_eq_true hb, ?_⟩
    cases k with
    | zero => exact absurd hk' (by simp)
    | succ k' =>
      obtain ⟨i', hi', he⟩ := instrAt_spec hk'
      exact ⟨k', i', rfl, hi', establishes_of_B he⟩
  | addRsp n =>
    refine ⟨nofun, nofun, fun n' hn => ?_, fun l hl => by rcases hl with hl | hl <;> cases hl⟩
    obtain ⟨i', hi', hf⟩ := instrAt_spec hok
    refine ⟨i', hi', ?_⟩
    rcases Bool.or_eq_true_iff.mp hf with h | h
    · exact Or.inl (establishes_of_B h)
    · exact Or.inr (by simpa using h)
  | branch l =>
    refine ⟨nofun, nofun, nofun, fun l' hl => ?_⟩
    rcases hl with hl | hl <;> cases hl
    exact label_of_contains hok
  | jmp l =>
    refine ⟨nofun, nofun, nofun, fun l' hl => ?_⟩
    rcases hl with hl | hl <;> cases hl
    exact label_of_contains hok
  | keep | push | pop | call | ret | access =>
    exact ⟨nofun, nofun, nofun, fun l hl => by rcases hl with hl | hl <;> cases hl⟩

end KrakenRefinement.Lift
