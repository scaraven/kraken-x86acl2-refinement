import KrakenRefinement.Glue.Reduction

/-!
# Unfolding `instrEffect` for per-form proofs

* `instrEffect_regular_all` / `instrEffect_avx_all`: `instrEffect` under `Effects.All` is the
  instruction's `Operation.interp` (resp. `AvxOperation.interp`) with the `next`/`jmp`
  continuations of `Executable.step` (the `require_exec_access` wrapper passes through).
* `label_eq_addrOf`: under `Host`, a label resolves to the address of its first `.label`
  directive; `label_eq_unresolved`: a label with no `.label` directive evaluates to Kraken's
  opaque `unresolvedLabel`.
-/

namespace KrakenRefinement

variable [Host]

/-- `instrEffect` of a regular instruction under `Effects.All` is its `Operation.interp` with the
`next`/`jmp` continuations of `Executable.step` (definitional). -/
theorem instrEffect_regular_all (k : Nat) (a w : Width) (op : Operation w) (d : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular a w op) d).All P =
      (Operation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ d
        (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
        (fun pc d' => .done ⟨d', pc⟩)).All P := rfl

/-- `instrEffect` of an AVX instruction under `Effects.All` is its `AvxOperation.interp` with the
`next` continuation of `Executable.step` (definitional; AVX operations have no `jmp`). -/
theorem instrEffect_avx_all (k : Nat) (a : Width) (w : AvxWidth) (op : AvxOperation w)
    (d : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx a w op) d).All P =
      (AvxOperation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ d
        (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := rfl

/-- Under `Host`, label `l` resolves to the address of the first `.label l` directive. -/
theorem label?_eq_addrOf {k : Nat} {l : Kraken.Label}
    (hk : Host.prog[k]? = some (.label l : Directive))
    (hfirst : ∀ j < k, Host.prog[j]? ≠ some (.label l : Directive)) :
    Kraken.label? l = some (Host.addrOf k) := by
  have hidx : Host.prog.findIdx? (·.isLabel l) = some k := by
    have hlt : k < Host.prog.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hlt, ?_, fun j hj => ?_⟩
    · simp [(List.getElem?_eq_some_iff.mp hk).2]
    · have := hfirst j hj
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using fun h => this (congrArg some h)
  exact Kraken.label?_eq_some_addrOf hidx Host.gotSlot

/-- Under `Host`, label `l` evaluates to the address of the first `.label l` directive. -/
theorem label_eq_addrOf {k : Nat} {l : Kraken.Label}
    (hk : Host.prog[k]? = some (.label l : Directive))
    (hfirst : ∀ j < k, Host.prog[j]? ≠ some (.label l : Directive)) :
    Kraken.label! l = Host.addrOf k :=
  Kraken.Labels.label!_of_label? (label?_eq_addrOf hk hfirst)

/-- A label with no `.label` directive does not resolve: it evaluates to Kraken's opaque
`unresolvedLabel l` (the fork evaluated it to `-1`). -/
theorem label_eq_unresolved {l : Kraken.Label}
    (h : ∀ j : Nat, Host.prog[j]? ≠ some (.label l : Directive)) :
    Kraken.label! l = Kraken.unresolvedLabel l := by
  have hnone : Kraken.label? l = none := by
    cases hl : Kraken.label? l with
    | none => rfl
    | some a =>
      have hmem := Kraken.label?_eq_some_mem (p := Host.prog) (gotSlot := Host.gotSlot) hl
      obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hmem
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      cases d <;> simp_all
  simp [Kraken.label!, hnone]

end KrakenRefinement
