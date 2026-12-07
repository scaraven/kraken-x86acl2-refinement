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
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hf]
  | y :: L, k + 1, x, b, h, hf, hpre => by
    rw [List.findSome?_cons, hpre 0 (Nat.zero_lt_succ k) y rfl]
    exact findSome?_eq_of_getElem? h hf fun j hj z hz => hpre (j + 1) (by omega) z hz

variable [Host]

theorem instrEffect_regular_all (k : Nat) (a w : Width) (op : Operation w) (d : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular a w op) d).All P =
      (Operation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ d
        (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
        (fun pc d' => .done ⟨d', pc⟩)).All P := rfl

theorem instrEffect_avx_all (k : Nat) (a : Width) (w : AvxWidth) (op : AvxOperation w)
    (d : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx a w op) d).All P =
      (AvxOperation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ d
        (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := rfl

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
  · intro j hj y hy
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hy
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    rintro rfl
    exact hfirst j hj hd

/-- A label with no `.label` directive resolves to `-1`. -/
theorem label_eq_neg_one {l : Kraken.Label}
    (h : ∀ j : Nat, Host.prog[j]? ≠ some (.label l : Directive)) :
    Labels.label l = -1 := by
  show (Host.exe.withAddresses.findSome? _).getD (-1) = _
  rw [List.findSome?_eq_none_iff.mpr]
  · rfl
  · intro y hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hj
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    rintro rfl
    exact h j hd

end KrakenRefinement
