import KrakenRefinement.Model.Forms.NopAlign.Nop1
import KrakenRefinement.Model.Preserve

/-!
# B6 `NopAlign`, model side: a run over a list of NOPs

`nopList_run`: with the bytes of `(ls.map Enc.nop1).flatten` at `pc` (each length at most 11;
a length 0 contributes no bytes and no step), some number of model steps only moves `rip` to
`pc + ls.sum`. `nops_run` instantiates it at the encoder's padding `Enc.nops s n`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.NopAlign

variable [SailChoice]

omit [SailChoice] in
theorem length_flatten_nop1 (ls : List Nat) (hls : ∀ L ∈ ls, L ≤ 11) :
    (ls.map Enc.nop1).flatten.length = ls.sum := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      Enc.length_nop1 (hls L (by simp)), ih (fun L' h => hls L' (by simp [h]))]

theorem insert_rip_self {σ : XState} {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) :
    { σ with regs := σ.regs.insert .rip pc } = σ := by
  have e : σ.regs.insert .rip pc = σ.regs := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases hk : Register.rip = k
    · subst hk; rw [get?_insert_self', hrip]
    · rw [get?_insert_ne hk]
  rw [e]

theorem runN_succ_of_run {σ σ' : XState} (n : Nat)
    (h : (x86_fetch_decode_execute ()).run σ = .ok () σ') : runN (n + 1) σ = runN n σ' := by
  simp [runN, xstep, h]

/-- **The NOP loop.** -/
theorem nopList_run (ls : List Nat) (hls : ∀ L ∈ ls, L ≤ 11) {σ : XState} (h : UserMode64 σ)
    {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {v : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some v)
    (hc : ∀ k ≤ ls.sum, Canonical (pc + BitVec.ofNat 64 k))
    (hb : ∀ j < ls.sum, σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (((ls.map Enc.nop1).flatten)[j]?.getD 0).toBitVec) :
    ∃ n, runN n σ = some { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 ls.sum) } := by
  induction ls generalizing σ pc with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [List.sum_nil, BitVec.add_zero, insert_rip_self hrip]
    rfl
  | cons L ls ih =>
    have hL : L ≤ 11 := hls L (by simp)
    have hls' : ∀ L' ∈ ls, L' ≤ 11 := fun L' h => hls L' (by simp [h])
    have hlen : (Enc.nop1 L).length = L := Enc.length_nop1 hL
    -- the bytes after the first NOP
    have hrest : ∀ j < ls.sum, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some (((ls.map Enc.nop1).flatten)[j]?.getD 0).toBitVec := by
      intro j hj
      have := hb (L + j) (by simp; omega)
      rwa [List.map_cons, List.flatten_cons, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have hcrest : ∀ k ≤ ls.sum, Canonical (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 k) := by
      intro k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ (by simp; omega)
    have hsum : pc + BitVec.ofNat 64 L + BitVec.ofNat 64 ls.sum =
        pc + BitVec.ofNat 64 (L :: ls).sum := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.sum_cons]
    rcases Nat.eq_zero_or_pos L with rfl | hL1
    · obtain ⟨n, hn⟩ := ih hls' h hrip hrax
        (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hcrest)
        (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hrest)
      refine ⟨n, ?_⟩
      rw [← hsum, hn]
      simp only [BitVec.add_zero]
    · have hstep := nop1_step h hrip hrax hL1 hL (fun k hk => hc k (by simp; omega))
        (fun j hj => by
          have := hb j (by simp; omega)
          rwa [List.map_cons, List.flatten_cons,
            List.getElem?_append_left (by omega)] at this)
      have h1 : UserMode64 { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 L) } :=
        userMode64_rip h _ rfl
      obtain ⟨n, hn⟩ := ih hls' h1 get?_insert_self'
        (by rw [gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide)]; exact hrax)
        hcrest hrest
      refine ⟨n + 1, ?_⟩
      rw [runN_succ_of_run n hstep, hn, ← hsum]
      simp only [insert_insert_same]

omit [SailChoice] in
/-- The encoder's padding is a list of NOPs: `n / m` of length `m`, then one of length `n % m`. -/
theorem nops_eq_flatten (s : Enc.NopStyle) (n : Nat) :
    Enc.nops s n =
      ((List.replicate (n / s.maxLen) s.maxLen ++ [n % s.maxLen]).map Enc.nop1).flatten := by
  simp [Enc.nops, List.map_replicate]

omit [SailChoice] in
theorem sum_nopLengths (s : Enc.NopStyle) (n : Nat) :
    (List.replicate (n / s.maxLen) s.maxLen ++ [n % s.maxLen]).sum = n := by
  simp only [List.sum_append, List.sum_replicate_nat, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact Nat.div_add_mod' n s.maxLen

/-- **The padding run**: the bytes `Enc.nops s n` at `pc` execute as NOPs that only move `rip`
to `pc + n`. -/
theorem nops_run (s : Enc.NopStyle) (n : Nat) {σ : XState} (h : UserMode64 σ)
    {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {v : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some v)
    (hc : ∀ k ≤ n, Canonical (pc + BitVec.ofNat 64 k))
    (hb : ∀ j < n, σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((Enc.nops s n)[j]?.getD 0).toBitVec) :
    ∃ k, runN k σ = some { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 n) } := by
  have hls : ∀ L ∈ List.replicate (n / s.maxLen) s.maxLen ++ [n % s.maxLen], L ≤ 11 := by
    intro L hL
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hL
    rcases hL with ⟨-, rfl⟩ | rfl
    · exact s.maxLen_le
    · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt n s.maxLen_pos)) s.maxLen_le
  have hsum := sum_nopLengths s n
  have := nopList_run _ hls h hrip hrax (fun k hk => hc k (by omega)) (fun j hj => by
    rw [← nops_eq_flatten]; exact hb j (by omega))
  rwa [hsum] at this

end KrakenRefinement.Model.NopAlign
