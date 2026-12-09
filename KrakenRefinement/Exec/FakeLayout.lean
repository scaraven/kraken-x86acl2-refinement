import KrakenRefinement.Exec.Eval
import KrakenRefinement.Exec.SizeBound

/-!
# The theorems apply to the executables Kraken's hardware testing runs

Kraken's runner (`KrakenRunnerX64.lean`: `runKraken`, `fuzzConfig.parseSteps`) lays programs out
with `Program.fakeLayout` (`Kraken/X64/Semantics.lean:1168-1180` at scaraven/kraken@f714b538):
start address `(hash prog).toInt64 <<< 16`, instruction sizes `1 + hash (h, i) % 15` (or the
`nop` size). The hash is opaque, but every directive's size is at most `fakeSizeBound d`, which
does not depend on it.

So `fakeLayout_size_lt`: a program whose `fakeSizeBound`s sum to less than `2^16` is shorter than
`2^16` bytes under `fakeLayout`, and `fakeHost` (for such a program with distinct labels) is a
`Host` whose `exe` is exactly `prog.fakeLayout` and whose labels are the default labels
`Executable.eval` uses (no GOT slots), so the `Host` theorems (`evalT_ok_host`,
`evalT_none_ok_host`, `evalT_none_error_host`, `fuzzStep_leaf`, `fuzzStep_unique`) apply to the
runner's programs that define no label twice. Upstream's `WellFormedLayout` forces the
distinct-labels condition (`unique_labels`), and many random programs fail it (804 of the 2000 of
the exec-diff corpus 3, which counts them). For those only the Host-free `evalT_ok`/`evalT_error`
with `Step1Leaf.post` link `eval` to `step1`.
-/

namespace KrakenRefinement.Exec

/-! ## Specification -/

-- `instrFakeSizeBound`, `fakeSizeBound`: `KrakenRefinement/Exec/SizeBound.lean`.

/-- The `Layout` that `Program.fakeLayout prog` builds (copied from it; `fakeLayout_eq`). -/
@[instance_reducible] def fakeLayoutOf (prog : Program) : Kraken.Layout prog :=
  let h := hash prog
  { start := h.toInt64 <<< 16
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize h
      | _ => 1
    instrSize_pos i := by
      split
      · unfold Instr.fakeSize; split <;> omega
      · omega }

theorem fakeLayout_eq (prog : Program) : (fakeLayoutOf prog).apply prog = prog.fakeLayout := rfl

/-! ## Proof helpers -/

private theorem fakeSize_le (h : UInt64) (i : Instr) : i.fakeSize h ≤ instrFakeSizeBound i := by
  unfold Instr.fakeSize instrFakeSizeBound
  split
  · exact Nat.le_refl _
  · split
    · rename_i hne; exact absurd rfl (hne _ _ _)
    · have : (hash (h, i) % 15).toNat < 15 := by
        rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
      omega

private theorem sizeBefore_le (prog : Program) :
    ∀ n, n ≤ prog.length →
      prog.fakeLayout.sizeBefore n ≤ ((prog.take n).map fakeSizeBound).sum := by
  intro n
  induction n with
  | zero => intro; simp [Kraken.Executable.sizeBefore]
  | succ n ih =>
    intro hn
    obtain ⟨d, hd⟩ : ∃ d, prog[n]? = some d := ⟨prog[n], List.getElem?_eq_getElem (by omega)⟩
    have hc := @Kraken.Layout.apply_getElem? _ _ prog (fakeLayoutOf prog) n
    rw [hd] at hc
    change prog.fakeLayout.program[n]? = _ at hc
    rw [Kraken.Executable.sizeBefore_succ _ hc, List.take_add_one, hd]
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hle : @Kraken.Layout.size _ _ prog (fakeLayoutOf prog) n ≤ fakeSizeBound d := by
      unfold Kraken.Layout.size
      rw [hd]
      cases d with
      | instr i =>
        show (match prog[n]? with
          | some (.instr instr) => instr.fakeSize (hash prog)
          | _ => 1) ≤ instrFakeSizeBound i
        rw [hd]
        exact fakeSize_le _ i
      | label _ => exact Nat.le_refl _
      | byteArray _ => exact Nat.le_refl _
      | word _ _ => exact Nat.le_refl _
    have := ih (by omega)
    omega

/-! ## Load-bearing lemmas -/

/-- **The runner's layout keeps the program short** when the hash-independent size bounds sum to
less than `2^16`. -/
theorem fakeLayout_size_lt (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) :
    @Kraken.Program.size _ _ prog (fakeLayoutOf prog) < 2 ^ 16 := by
  rw [← @Kraken.Program.map_size_toExecutable_eq _ _ prog (fakeLayoutOf prog)]
  have := sizeBefore_le prog prog.length (Nat.le_refl _)
  rw [List.take_length] at this
  have hlen : prog.fakeLayout.program.length = prog.length := by
    simp [← fakeLayout_eq, Kraken.Layout.apply]
  simp only [Kraken.Executable.sizeBefore, ← hlen, List.take_length] at this
  exact Nat.lt_of_le_of_lt this hsize

/-- **A `Host` for a program laid out by the runner**: `Host.exe = prog.fakeLayout`
(`fakeHost_exe`), no GOT slots (the labels `Executable.eval` uses by default). -/
@[instance_reducible] def fakeHost (prog : Program)
    (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) (hlab : (Kraken.Program.labels prog).Nodup) : Host where
  prog := prog
  layout :=
    { fakeLayoutOf prog with
      no_overflow := Nat.lt_trans (fakeLayout_size_lt prog hsize) (by decide)
      unique_labels := hlab }

theorem fakeHost_exe (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16)
    (hlab : (Kraken.Program.labels prog).Nodup) : @Host.exe (fakeHost prog hsize hlab) = prog.fakeLayout := rfl

/-- The labels of `fakeHost` are the ones `Executable.eval` uses by default. -/
theorem fakeHost_labels (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16)
    (hlab : (Kraken.Program.labels prog).Nodup) :
    (@instLabelsOfHost (fakeHost prog hsize hlab)) = prog.fakeLayout.labels := rfl

end KrakenRefinement.Exec
