import KrakenRefinement.Exec.Eval

/-!
# The theorems apply to the executables Kraken's hardware testing runs

Kraken's runner (`KrakenRunnerX64.lean`: `runKraken`, `fuzzConfig.parseSteps`) lays programs out
with `Program.fakeLayout` (fork `Kraken/X64/Semantics.lean:1136-1148`): start address
`(hash prog).toInt64 <<< 16`, instruction sizes `1 + hash (h, i) % 15` (or the `nop` size). The
hash is opaque, but neither value matters for `AddrDeterminesOffset`:

* the start address has its low 16 bits clear, so its unsigned value is at most `2^64 - 2^16`;
* every directive's size is at most `fakeSizeBound d`, which does not depend on the hash.

So `fakeLayout_addrDeterminesOffset`: a program whose `fakeSizeBound`s sum to less than `2^16`
satisfies `AddrDeterminesOffset prog.fakeLayout` (`evalT_ok`/`evalT_error` apply), and `fakeHost`
is a `Host` whose `exe` is exactly `prog.fakeLayout` and whose GOT-slot function is the one `eval`
installs without labels (`panicSlots`), so the `Host` theorems (`evalT_ok_host`,
`evalT_none_host`, `fuzzStep_leaf`, `fuzzStep_unique`) apply to the runner's programs.
-/

namespace KrakenRefinement.Exec

/-! ## Specification -/

/-- An upper bound on `Instr.fakeSize h i` for every hash `h`. -/
def instrFakeSizeBound (i : Instr) : Nat :=
  match i with
  | .regular _ _ (.nop sz) => max 1 sz
  | _ => 15

/-- An upper bound on a directive's size in `Program.fakeLayout`, for every program hash. -/
def fakeSizeBound : Directive → Nat
  | .instr i => instrFakeSizeBound i
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes

/-- The `Layout` that `Program.fakeLayout prog` builds (copied from it; `fakeLayout_eq`). -/
@[instance_reducible] def fakeLayoutOf (prog : Program) : Layout :=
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

private theorem start_le (prog : Program) :
    prog.fakeLayout.startAddr.toBitVec.toNat ≤ 2 ^ 64 - 2 ^ 16 := by
  show ((hash prog).toInt64 <<< 16).toBitVec.toNat ≤ _
  simp only [Int64.toBitVec_shiftLeft]
  simp
  rw [Nat.shiftLeft_eq, show 18446744073709551616 = 2 ^ 48 * 2 ^ 16 by rfl,
    Nat.mul_mod_mul_right]
  have := Nat.mod_lt (hash prog).toNat (show 0 < 2 ^ 48 by decide)
  have : (hash prog).toNat % 2 ^ 48 * 2 ^ 16 ≤ (2 ^ 48 - 1) * 2 ^ 16 :=
    Nat.mul_le_mul_right _ (by omega)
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
    have hc := Layout.apply_getElem? (layout := fakeLayoutOf prog) prog n
    rw [hd, fakeLayout_eq] at hc
    rw [Kraken.Executable.sizeBefore_succ _ hc, List.take_add_one, hd]
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hle : (fakeLayoutOf prog).size d n ≤ fakeSizeBound d := by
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

/-- **The runner's layout satisfies the layout condition** when the program is shorter than
`2^16` bytes for every hash. -/
theorem fakeLayout_addrDeterminesOffset (prog : Program)
    (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) :
    AddrDeterminesOffset prog.fakeLayout := by
  apply addrDeterminesOffset_of_lt
  have hlen : prog.fakeLayout.program.length = prog.length := by
    simp [← fakeLayout_eq, Kraken.Layout.apply]
  have := sizeBefore_le prog prog.length (Nat.le_refl _)
  rw [List.take_length] at this
  have := start_le prog
  rw [hlen]
  omega

/-- **A `Host` for a program laid out by the runner**: `Host.exe = prog.fakeLayout`
(`fakeHost_exe`), GOT slots as `eval` installs them without labels. -/
@[instance_reducible] def fakeHost (prog : Program)
    (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) : Host where
  prog := prog
  layout := fakeLayoutOf prog
  gotSlot := panicSlots
  addr_determines_offset := fakeLayout_addrDeterminesOffset prog hsize

theorem fakeHost_exe (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) :
    @Host.exe (fakeHost prog hsize) = prog.fakeLayout := rfl

/-- The labels of `fakeHost` are the ones `Executable.eval` computes without labels. -/
theorem fakeHost_labels (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) :
    (@instLabelsOfHost (fakeHost prog hsize)) = prog.fakeLayout.labels panicSlots := rfl

end KrakenRefinement.Exec
