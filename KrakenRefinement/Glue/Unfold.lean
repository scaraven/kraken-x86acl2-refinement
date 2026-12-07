import KrakenRefinement.Glue.Reduction

/-!
# Unfolding `instrEffect` for per-form proofs

* `instrEffect_regular_all` / `instrEffect_avx_all`: `instrEffect` under `Effects.All` is the
  instruction's `Operation.interp` (resp. `AvxOperation.interp`) with the `next`/`jmp`
  continuations of `Executable.step` (the `require_exec_access` wrapper passes through).
* `label_eq_addrOf`: under `Host`, a label resolves to the address of its first `.label`
  directive.
-/

namespace KrakenRefinement

private theorem findSome?_eq_of_getElem? {α β : Type _} {f : α → Option β} :
    ∀ {L : List α} {k : Nat} {x : α} {b : β}, L[k]? = some x → f x = some b →
      (∀ j < k, ∀ y, L[j]? = some y → f y = none) → L.findSome? f = some b
  | [], _, _, _, h, _, _ => by simp at h
  | y :: L, 0, x, b, h, hf, _ => by
    cases h
    simp [hf]
  | y :: L, k + 1, x, b, h, hf, hpre => by
    rw [List.findSome?_cons, hpre 0 (Nat.zero_lt_succ k) y rfl]
    exact findSome?_eq_of_getElem? h hf fun j hj z hz => hpre (j + 1) (by omega) z hz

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

/-- An address-annotated directive whose index does not hold `.label l` is skipped by the label
search. -/
private theorem labelSearch_eq_none {l : Kraken.Label} {j : Nat}
    {y : Kraken.Addressable Directive} (hy : Host.exe.withAddresses[j]? = some y)
    (h : Host.prog[j]? ≠ some (.label l : Directive)) :
    (if y.directive = .label l then some y.addr else none) = none := by
  rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hy
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
  rintro rfl
  exact h hd

/-- Under `Host`, label `l` resolves to the address of the first `.label l` directive. -/
theorem label_eq_addrOf {k : Nat} {l : Kraken.Label}
    (hk : Host.prog[k]? = some (.label l : Directive))
    (hfirst : ∀ j < k, Host.prog[j]? ≠ some (.label l : Directive)) :
    Labels.label l = Host.addrOf k := by
  show (Host.exe.withAddresses.findSome? _).getD (-1) = _
  rw [findSome?_eq_of_getElem? (k := k) (x := ⟨⟨.label l, 0⟩, Host.addrOf k⟩)
    (b := Host.addrOf k)]
  · rfl
  · rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?, hk]
    rfl
  · simp
  · exact fun j hj y hy => labelSearch_eq_none hy (hfirst j hj)

/-- A label with no `.label` directive resolves to `-1`. -/
theorem label_eq_neg_one {l : Kraken.Label}
    (h : ∀ j : Nat, Host.prog[j]? ≠ some (.label l : Directive)) :
    Labels.label l = -1 := by
  show (Host.exe.withAddresses.findSome? _).getD (-1) = _
  rw [List.findSome?_eq_none_iff.mpr]
  · rfl
  · intro y hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    exact labelSearch_eq_none hj (h j)

end KrakenRefinement
