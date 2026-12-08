import KrakenRefinement.Exec.Tree

/-!
# Searching the leaves of an `Effects` tree

Kraken's `undefined` is demonic: `step1` holds only if every resolution works. A lockstep test
therefore resolves `undefined` by search, not by Kraken's hash (DESIGN §5.3). Booleans and status
flags are enumerated completely; a word is tried at each value of a candidate list (the lockstep
harness passes 0, all-ones and every register value of the model's successor state; for check (a)
and for the failure search `anyFail` it adds the hashes Kraken's interpreters use).

`findLeaf ws p es` returns the first leaf accepted by `p`, `anyFail ws es` reports a reachable
failure constructor, and `leafList ws es` lists the leaves, all under the same candidate values.
Soundness, in terms of `Exec.Leaf` and `Exec.Fails` (`Exec/Tree.lean`): `findLeaf_sound`,
`leaf_of_mem_leafList`, `fails_of_anyFail`. The search is incomplete for words (finitely many
candidates), so `anyFail ws es = false` does not show that `es` cannot fail.
-/

namespace KrakenRefinement.Check

open KrakenRefinement.Exec

/-- The six status flags with bit `i` of `n` as the `i`-th flag (cf, pf, af, zf, sf, of). -/
def flagsOfNat (n : Nat) : StatusFlags :=
  let h := BitVec.ofNat 6 n
  ⟨h[0], h[1], h[2], h[3], h[4], h[5]⟩

/-- Candidate values of an `undefined` of type `α`: every Boolean, all 64 flag vectors, and the
words `ws` (truncated to the width). -/
def candVals : {α : Type} → NondetSupportingType α → List Nat → List α
  | _, .bool, _ => [false, true]
  | _, .statusFlags, _ => (List.range 64).map flagsOfNat
  | _, .bitvec _, ws => ws.map fun n => BitVec.ofNat _ n
  | _, .avx_bitvec _, ws => ws.map fun n => BitVec.ofNat _ n

/-- The first leaf (depth first, candidates in order) accepted by `p`. -/
def findLeaf (ws : List Nat) (p : MachineState → Bool) : Effects → Option MachineState
  | .done x => if p x then some x else none
  | @Effects.undefined _ t k => (candVals t ws).attach.findSome? fun v => findLeaf ws p (k v.1)
  | .require_read_access _ k => findLeaf ws p (k ())
  | .require_write_access _ k => findLeaf ws p (k ())
  | .require_exec_access _ k => findLeaf ws p (k ())
  | _ => none

/-- **Soundness of `findLeaf`**: a found state is a leaf and is accepted. -/
theorem findLeaf_sound {ws : List Nat} {p : MachineState → Bool} :
    ∀ {es : Effects} {x : MachineState}, findLeaf ws p es = some x → Leaf es x ∧ p x = true := by
  intro es
  induction es with
  | done a =>
    intro x h
    simp only [findLeaf] at h
    split at h
    · next hp => cases h; exact ⟨.done a, hp⟩
    · cases h
  | undefined k ih =>
    intro x h
    simp only [findLeaf] at h
    obtain ⟨v, _, hv⟩ := List.exists_of_findSome?_eq_some h
    have := ih v.1 hv
    exact ⟨.undefined v.1 this.1, this.2⟩
  | require_read_access _ k ih =>
    intro x h; have := ih () h; exact ⟨.read this.1, this.2⟩
  | require_write_access _ k ih =>
    intro x h; have := ih () h; exact ⟨.write this.1, this.2⟩
  | require_exec_access _ k ih =>
    intro x h; have := ih () h; exact ⟨.exec this.1, this.2⟩
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => intro x h; cases h

/-- Every leaf under the candidate values (with multiplicity). -/
def leafList (ws : List Nat) : Effects → List MachineState
  | .done x => [x]
  | @Effects.undefined _ t k => (candVals t ws).attach.flatMap fun v => leafList ws (k v.1)
  | .require_read_access _ k => leafList ws (k ())
  | .require_write_access _ k => leafList ws (k ())
  | .require_exec_access _ k => leafList ws (k ())
  | _ => []

theorem leaf_of_mem_leafList {ws : List Nat} :
    ∀ {es : Effects} {x : MachineState}, x ∈ leafList ws es → Leaf es x := by
  intro es
  induction es with
  | done a => intro x h; simp only [leafList, List.mem_singleton] at h; subst h; exact .done _
  | undefined k ih =>
    intro x h
    simp only [leafList, List.mem_flatMap] at h
    obtain ⟨v, _, hv⟩ := h
    exact .undefined v.1 (ih v.1 hv)
  | require_read_access _ k ih => intro x h; exact .read (ih () h)
  | require_write_access _ k ih => intro x h; exact .write (ih () h)
  | require_exec_access _ k ih => intro x h; exact .exec (ih () h)
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => intro x h; cases h

/-- A failure constructor is reachable under the candidate values. -/
def anyFail (ws : List Nat) : Effects → Bool
  | .done _ => false
  | @Effects.undefined _ t k => (candVals t ws).attach.any fun v => anyFail ws (k v.1)
  | .require_read_access _ k => anyFail ws (k ())
  | .require_write_access _ k => anyFail ws (k ())
  | .require_exec_access _ k => anyFail ws (k ())
  | _ => true

/-- **Soundness of `anyFail`**: then `step1`'s `Effects.All` is false for every postcondition. -/
theorem fails_of_anyFail {ws : List Nat} : ∀ {es : Effects}, anyFail ws es = true → Fails es := by
  intro es
  induction es with
  | done a => intro h; cases h
  | undefined k ih =>
    intro h
    simp only [anyFail, List.any_eq_true] at h
    obtain ⟨v, _, hv⟩ := h
    exact .undefined v.1 (ih v.1 hv)
  | require_read_access _ k ih => intro h; exact .read (ih () h)
  | require_write_access _ k ih => intro h; exact .write (ih () h)
  | require_exec_access _ k ih => intro h; exact .exec (ih () h)
  | unimplemented m => intro _; exact .unimplemented m
  | gp_unaligned a w => intro _; exact .gp_unaligned a w
  | nonmem_load d a w r => intro _; exact .nonmem_load d a w r
  | nonmem_store d a v r => intro _; exact .nonmem_store d a v r

end KrakenRefinement.Check
