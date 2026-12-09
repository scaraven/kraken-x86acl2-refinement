import KrakenRefinement.Statement.Witness

/-!
# One instance of the lifting lemma `eventually_step1C_of_inv_until`

leanVM's theorems are `Eventually (step1 Host.exe Host.gotSlot) post s` proofs; the headline needs
`Eventually step1C post s`. `eventually_step1C_of_inv_until` (`Statement/Main.lean`) lifts the
first to the second, given an invariant that every step taken before `post` holds preserves and
that gives canonical successors. This file instantiates it once, on the leaf
`push %rbx; pop %rbx; ret` of `Statement/Witness.lean` (one byte per instruction at `0x401000`,
under `leafHost`), whose run has stack traffic and ends in a `ret` to `0x401100`:

* `leaf_eventually_step1`: Kraken's own `Eventually (step1 Host.exe Host.gotSlot) leafPost` from the entry
  state, proved without any canonicity side condition;
* `leaf_hinv`: the invariant `leafInv` (the state is one of the three states of the run before
  `ret`, or satisfies `leafPost`) meets the lemma's hypothesis;
* `leaf_eventually_step1C_lifted`: the lemma's conclusion, `Eventually step1C leafPost`.

The invariant is the concrete run itself, so this shows that the lemma's hypotheses can be met at
a `ret` (where the return address read from the stack must be canonical), not that a symbolic
leanVM proof over all inputs can supply its invariant (DESIGN §5.1, guard G4a, not delivered).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Witness

section
attribute [local instance] leafHost

theorem step1_push : step1 Host.exe Host.gotSlot ⟨d0, 0x401000⟩ (· = ⟨d1, 0x401001⟩) := by
  rw [push_step_eq]
  simp only [MachineData.store, Effects.All_require_write_access]
  rw [load0]
  rfl

theorem step1_pop : step1 Host.exe Host.gotSlot ⟨d1, 0x401001⟩ (· = ⟨d2, 0x401002⟩) := by
  rw [pop_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [load1]
  rfl

theorem step1_ret : step1 Host.exe Host.gotSlot ⟨d2, 0x401002⟩ leafPost := by
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [load2]
  exact (by unfold leafPost; decide : leafPost
    ⟨{ d2 with regs := (d2.regs.set64 .rsp (d2.regs.get64 .rsp + 8)) },
      .ofBitVec (BitVec.ofInt 64 0x401100)⟩)

/-- Kraken's own statement for the leaf: plain `step1`, no canonicity. -/
theorem leaf_eventually_step1 : Eventually (step1 Host.exe Host.gotSlot) leafPost ⟨d0, 0x401000⟩ :=
  .step _ _ step1_push fun _ e => e ▸ .step _ _ step1_pop fun _ e => e ▸
    .step _ _ step1_ret fun _ h => .done _ h

/-- The run's states before `ret`, or a state that has returned. -/
def leafInv (s : MachineState) : Prop :=
  s = ⟨d0, 0x401000⟩ ∨ s = ⟨d1, 0x401001⟩ ∨ s = ⟨d2, 0x401002⟩ ∨ leafPost s

/-- The hypothesis of `eventually_step1C_of_inv_until` for `leafInv`: every step from an
invariant state that has not returned leads to invariant states with canonical pc and rsp. -/
theorem leaf_hinv : ∀ s Q, leafInv s → ¬ leafPost s → step1 Host.exe Host.gotSlot s Q →
    step1 Host.exe Host.gotSlot s (fun s' => leafInv s' ∧ CanonSucc s') := by
  rintro s Q (rfl | rfl | rfl | h) hn -
  · exact Effects.all_imp (fun x h => ⟨Or.inr (Or.inl h.1), h.2⟩) _ step_push
  · exact Effects.all_imp (fun x h => ⟨Or.inr (Or.inr (Or.inl h.1)), h.2⟩) _ step_pop
  · exact Effects.all_imp (fun x h => ⟨Or.inr (Or.inr (Or.inr h.1)), h.2⟩) _ step_ret
  · exact absurd h hn

/-- The lifting lemma applied: `Eventually step1C` for the leaf, from Kraken's `step1` proof. -/
theorem leaf_eventually_step1C_lifted : Eventually step1C leafPost ⟨d0, 0x401000⟩ :=
  eventually_step1C_of_inv_until leafInv leaf_hinv leaf_eventually_step1 (Or.inl rfl)

end

end KrakenRefinement.Witness
