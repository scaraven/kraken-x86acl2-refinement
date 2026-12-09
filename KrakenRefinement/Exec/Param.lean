import KrakenRefinement.Exec.Tree

/-!
# Instruction semantics is parametric in its continuations

Kraken's `Directive.interp d s p next jmp` is written in continuation-passing style. The two
interpreters we compare call it with different continuations: `Executable.step` passes
`next d = .done ⟨d, pc'⟩`, while `Executable.straightline` passes "continue with the following
directives". Lean cannot derive a free theorem, so `directive_interp_rel` proves the needed
parametricity by unfolding every operation: if the continuations are pointwise `TreeRel L`-related,
so are the two trees.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Exec

variable {L : MachineState → Effects → Prop}

/-! ## Proof helpers: one lemma per CPS combinator of `Kraken/X64/Semantics.lean` -/

private theorem ite_rel {c : Prop} [Decidable c] {a₁ a₂ b₁ b₂ : Effects}
    (ha : c → TreeRel L a₁ a₂) (hb : ¬ c → TreeRel L b₁ b₂) :
    TreeRel L (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

private theorem require_access_read_rel {addr : BitVec 64} {bytes : UInt64} {o₁ o₂ : Unit → Effects}
    (h : TreeRel L (o₁ ()) (o₂ ())) :
    TreeRel L (require_access require_read_access addr bytes o₁)
      (require_access require_read_access addr bytes o₂) := by
  unfold require_access
  dsimp only
  split
  · exact .read h
  · exact .read (.read h)

private theorem require_access_write_rel {addr : BitVec 64} {bytes : UInt64} {o₁ o₂ : Unit → Effects}
    (h : TreeRel L (o₁ ()) (o₂ ())) :
    TreeRel L (require_access require_write_access addr bytes o₁)
      (require_access require_write_access addr bytes o₂) := by
  unfold require_access
  dsimp only
  split
  · exact .write h
  · exact .write (.write h)

private theorem load_rel {s : MachineData} {addr : BitVec 64} {w : Width}
    {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (s.load addr w k₁) (s.load addr w k₂) := by
  unfold MachineData.load
  refine require_access_read_rel ?_
  split
  · exact h _ _
  · exact .nonmem_load fun v m => h _ _

private theorem loadAvx_rel {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {c : Bool}
    {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (s.loadAvx addr w k₁ c) (s.loadAvx addr w k₂ c) := by
  unfold MachineData.loadAvx
  refine ite_rel (fun _ => .gp_unaligned _ _) fun _ => require_access_read_rel ?_
  split
  · exact h _ _
  · exact .unimplemented _

private theorem store_rel {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (s.store addr v k₁) (s.store addr v k₂) := by
  unfold MachineData.store
  refine require_access_write_rel ?_
  split
  · exact h _
  · exact .nonmem_store fun m => h _

private theorem storeAvx_rel {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {v : w.type} {c : Bool}
    {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (s.storeAvx addr v k₁ c) (s.storeAvx addr v k₂ c) := by
  unfold MachineData.storeAvx
  refine ite_rel (fun _ => .gp_unaligned _ _) fun _ => require_access_write_rel ?_
  split
  · exact h _
  · exact .unimplemented _

section Operands
variable [Labels] [AddressSize]

private theorem set_rel {w} {s : MachineData} {d : Dst w} {v : w.type} {p : Std.Rco Int64}
    {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (s.set d v p k₁) (s.set d v p k₂) := by
  unfold MachineData.set
  split
  · exact h _
  · exact store_rel h

private theorem setAvx_rel {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {c : Bool} {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (s.setAvx d v p k₁ c) (s.setAvx d v p k₂ c) := by
  unfold MachineData.setAvx
  split
  · exact h _
  · exact storeAvx_rel h

private theorem setAvxLegacy_rel {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {c : Bool} {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (s.setAvxLegacy d v p k₁ c) (s.setAvxLegacy d v p k₂ c) := by
  unfold MachineData.setAvxLegacy
  split
  · exact h _
  · exact storeAvx_rel h

omit [Labels] [AddressSize] in
private theorem reg_rel {w} {r : Reg w} {s : MachineData} {p : Std.Rco Int64}
    {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (r.interp s p k₁) (r.interp s p k₂) := h _ _

private theorem regOrMem_rel {w} {o : RegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (o.interp s p k₁) (o.interp s p k₂) := by
  unfold RegOrMem.interp
  split
  · exact h _ _
  · exact load_rel h

private theorem avxRegOrMem_rel {w} {o : AvxRegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {c : Bool} {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (o.interp s p k₁ c) (o.interp s p k₂ c) := by
  unfold AvxRegOrMem.interp
  split
  · exact h _ _
  · exact loadAvx_rel h

private theorem operand_rel {w} {o : Operand w} {s : MachineData} {p : Std.Rco Int64}
    {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (o.interp s p k₁) (o.interp s p k₂) := by
  unfold Operand.interp
  split
  · exact regOrMem_rel h
  · exact h _ _

private theorem avxOperand_rel {w} {o : AvxOperand w} {s : MachineData} {p : Std.Rco Int64}
    {c : Bool} {k₁ k₂ : w.type → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (o.interp s p k₁ c) (o.interp s p k₂ c) := by
  unfold AvxOperand.interp
  split
  exact avxRegOrMem_rel h

omit [AddressSize] in
private theorem bitOffset_rel {w} {o : BitOffset w} {s : MachineData} {p : Std.Rco Int64}
    {k₁ k₂ : Nat → Effects} (h : ∀ v, TreeRel L (k₁ v) (k₂ v)) :
    TreeRel L (o.interp s p k₁) (o.interp s p k₂) := by
  unfold BitOffset.interp
  split <;> exact h _

private theorem relRegOrMem_rel {o : RelRegOrMem} {s : MachineData} {p : Std.Rco Int64}
    {k₁ k₂ : BitVec 64 → MachineData → Effects} (h : ∀ v d, TreeRel L (k₁ v d) (k₂ v d)) :
    TreeRel L (o.interp s p k₁) (o.interp s p k₂) := by
  unfold RelRegOrMem.interp
  split
  · exact h _ _
  · exact h _ _
  · exact load_rel h

omit [Labels] in
private theorem repeatString_rel {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s (k₁ k₂ : MachineData → Effects), (∀ d, TreeRel L (k₁ d) (k₂ d)) →
      TreeRel L (step s k₁) (step s k₂)) :
    ∀ (n : Nat) (s : MachineData) {k₁ k₂ : MachineData → Effects},
      (∀ d, TreeRel L (k₁ d) (k₂ d)) →
      TreeRel L (MachineData.repeatString step n s k₁) (MachineData.repeatString step n s k₂)
  | 0, _, _, _, h => h _
  | n + 1, s, _, _, h => hstep s _ _ fun _ => repeatString_rel hstep n _ h

omit [Labels] in
private theorem repString_rel {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {s : MachineData}
    (hstep : ∀ s (k₁ k₂ : MachineData → Effects), (∀ d, TreeRel L (k₁ d) (k₂ d)) →
      TreeRel L (step s k₁) (step s k₂))
    {k₁ k₂ : MachineData → Effects} (h : ∀ d, TreeRel L (k₁ d) (k₂ d)) :
    TreeRel L (MachineData.repString step rs s k₁) (MachineData.repString step rs s k₂) := by
  unfold MachineData.repString
  exact ite_rel (fun _ => .undefined fun _ => h _) fun _ => repeatString_rel hstep _ _ h

end Operands

/-- The CPS congruence tactic: closes `TreeRel L (F k₁) (F k₂)` from hypotheses relating the
continuations, by peeling one combinator at a time. -/
macro "rel_tac" : tactic => `(tactic| repeat' (first
  | (intro)
  | with_reducible exact TreeRel.unimplemented _
  | with_reducible exact TreeRel.gp_unaligned _ _
  | with_reducible apply set_rel | with_reducible apply setAvx_rel
  | with_reducible apply setAvxLegacy_rel
  | with_reducible apply store_rel | with_reducible apply storeAvx_rel
  | with_reducible apply load_rel | with_reducible apply loadAvx_rel
  | with_reducible apply reg_rel | with_reducible apply regOrMem_rel | with_reducible apply avxRegOrMem_rel
  | with_reducible apply operand_rel | with_reducible apply avxOperand_rel
  | with_reducible apply bitOffset_rel | with_reducible apply relRegOrMem_rel
  | with_reducible apply repString_rel
  | with_reducible apply ite_rel
  | with_reducible apply TreeRel.undefined
  | with_reducible apply TreeRel.exec
  | (with_reducible apply_assumption)
  | (split)))

section Ops
variable [Labels] [AddressSize]

private theorem operation_rel {w} (op : Operation w) (p : Std.Rco Int64) (s : MachineData)
    {n₁ n₂ : MachineData → Effects} {j₁ j₂ : Int64 → MachineData → Effects}
    (hn : ∀ d, TreeRel L (n₁ d) (n₂ d)) (hj : ∀ q d, TreeRel L (j₁ q d) (j₂ q d)) :
    TreeRel L (op.interp p s n₁ j₁) (op.interp p s n₂ j₂) := by
  cases op <;> simp only [Operation.interp] <;> rel_tac

private theorem avxOperation_rel {w} (op : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
    {n₁ n₂ : MachineData → Effects} (hn : ∀ d, TreeRel L (n₁ d) (n₂ d)) :
    TreeRel L (op.interp p s n₁) (op.interp p s n₂) := by
  cases op <;> simp only [AvxOperation.interp] <;> rel_tac

end Ops

/-! ## Parametricity -/

/-- **Parametricity of a directive's semantics** (all of `Operation.interp` and
`AvxOperation.interp`, data directives, labels): pointwise related `next` and `jmp`
continuations give related trees. -/
theorem directive_interp_rel [Labels] (dir : Directive) (s : MachineData) (p : Std.Rco Int64)
    {n₁ n₂ : MachineData → Effects} {j₁ j₂ : Int64 → MachineData → Effects}
    (hn : ∀ d, TreeRel L (n₁ d) (n₂ d)) (hj : ∀ q d, TreeRel L (j₁ q d) (j₂ q d)) :
    TreeRel L (dir.interp s p n₁ j₁) (dir.interp s p n₂ j₂) := by
  unfold Directive.interp
  split
  · exact hn _
  · unfold Instr.interp
    refine .exec ?_
    split
    · exact @operation_rel _ _ (.mk _) _ _ _ _ _ _ _ _ hn hj
    · exact @avxOperation_rel _ _ (.mk _) _ _ _ _ _ _ hn
  · exact ite_rel (fun _ => hn _) fun _ => .unimplemented _
  · exact hn _
  · exact .unimplemented _

end KrakenRefinement.Exec
