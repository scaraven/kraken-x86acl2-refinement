import KrakenRefinement.Sim.Bridge.MovIdx

/-!
# Encoder side of B3 `MemAlu`

The encoder emits `xor` with a memory operand (`aluOp 6`, opcodes `31`/`33`) and `lea` (`8d`)
exactly like the pilot's `mov` with a memory operand (`89`/`8b`): `withModRM [] true (regCode r)
(memMod .W64 h.disp m) [opcode] [[]]`. `enc_memShape` and `enc_memShapeIdx` derive the pilot's
`MemShape`/`MemShapeIdx` from that one fact for any opcode byte, so each form needs only the
`rfl` unfolding of its `encodeAt` (`enc_xor_mr`, `enc_xor_rm`, `enc_xor_rm_idx`, `enc_lea`,
`enc_lea_idx`). Every hint is covered.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.MemAlu

/-- An instruction whose candidate forms are `REX.W(R,B) o ModRM [SIB] [disp]` with `reg = r` and
the memory operand `[b + e]`. -/
theorem enc_memShape {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {o : UInt8}
    {r b : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W64 h.disp ⟨some (.reg b), none, e⟩ >>= fun m =>
      Enc.withModRM [] true (Enc.regCode (.low r .W64)) m [o] [[]]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ MemShape L a [rexRB r b, o] r b e bs := by
  simp only [Enc.encode, hop, Enc.memMod, Enc.withModRM, Enc.regCode, Enc.lits,
    Enc.dispCands, Bool.false_or] at he
  simp at he
  rw [rex_eq] at he
  unfold MemShape sibOf rmOf
  by_cases h4 : Enc.regNum b % 8 = 4
  · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
    by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h4, c0, c8, c32, rexRB] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · by_cases h5 : Enc.regNum b % 8 = 5
    · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h5, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl
    · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, h5, c0, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl

/-- The same with the memory operand `[b + x*s + e]`; the encoder rejects index `rsp`. -/
theorem enc_memShapeIdx {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {o : UInt8} {r b x : Reg64} {s : Width} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), some ⟨x, s⟩, e⟩ >>= fun m =>
        Enc.withModRM [] true (Enc.regCode (.low r .W64)) m [o] [[]]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    x ≠ .rsp ∧ n = bs.length ∧ MemShapeIdx L a [rexRXB r x b, o] r b x s e bs := by
  by_cases hx : x = .rsp
  · subst hx
    simp [Enc.encode, hop, Enc.memMod] at he
  refine ⟨hx, ?_⟩
  simp only [Enc.encode, hop, Enc.memMod, Enc.withModRM, Enc.regCode, Enc.lits,
    Enc.dispCands, Bool.false_or] at he
  simp [hx] at he
  rw [rex_eq] at he
  unfold MemShapeIdx sibIdx
  by_cases h5 : Enc.regNum b % 8 = 5
  · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c8, c32] <;>
    first | exact Or.inl rfl | exact Or.inr rfl
  · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c0, c8, c32] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact Or.inl rfl | exact Or.inr rfl

/-! ## The B3 instructions -/

theorem enc_xor_mr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.xor (.mem ⟨some (.reg b), none, e⟩) (.regOrMem (.reg (.low r .W64))))) = some bs) :
    n = bs.length ∧ MemShape L a [rexRB r b, 0x31] r b e bs :=
  enc_memShape rfl he

theorem enc_xor_rm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.xor (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))) = some bs) :
    n = bs.length ∧ MemShape L a [rexRB d b, 0x33] d b e bs :=
  enc_memShape rfl he

theorem enc_xor_rm_idx {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b x : Reg64}
    {s : Width} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.xor (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))) =
        some bs) :
    x ≠ .rsp ∧ n = bs.length ∧ MemShapeIdx L a [rexRXB d x b, 0x33] d b x s e bs :=
  enc_memShapeIdx rfl he

theorem enc_lea {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, e⟩)) =
      some bs) :
    n = bs.length ∧ MemShape L a [rexRB d b, 0x8d] d b e bs :=
  enc_memShape rfl he

theorem enc_lea_idx {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b x : Reg64}
    {s : Width} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.lea (.low d .W64) ⟨some (.reg b), some ⟨x, s⟩, e⟩)) = some bs) :
    x ≠ .rsp ∧ n = bs.length ∧ MemShapeIdx L a [rexRXB d x b, 0x8d] d b x s e bs :=
  enc_memShapeIdx rfl he

end KrakenRefinement.Sim.MemAlu
