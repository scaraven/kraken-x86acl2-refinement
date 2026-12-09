import KrakenRefinement.Sim.Forms.AluImm.Unary64

/-!
# Stage C2 (B2 `AluImm`): the encoder's bytes for group 2 on a 64-bit register

* `enc_shift64_imm`: `shiftOp k` with an immediate count: `REX.W D1 /k` when the count's value is
  1 (under `imm := auto` or `short`), otherwise `REX.W C1 /k ib` (`auto` or `long`), the value in
  `[-128, 256)`;
* `enc_shift64_cl`: `shiftOp k` with count `cl`: `REX.W D3 /k`.
The value is the count expression over the instruction's own extent, as Kraken reads it.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

theorem enc_shift64_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : ∀ L a h, Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W64)) (.imm8 e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB .rax d, 0xD1, Enc.modrm 3 k (Enc.regNum d)] ∧ v = 1) ∨
    (bs = [rexRB .rax d, 0xC1, Enc.modrm 3 k (Enc.regNum d)] ++ Enc.leBytes v 1 ∧
      Enc.inSU 8 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop L a h, Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, hk8, decide_false] at he
  have e1 : @decide (8 ≤ Enc.regNum d) (Nat.decLe 8 (Enc.regCode (Reg.low d .W64)).num)
      = decide (8 ≤ Enc.regNum d) := rfl
  simp only [e1] at he
  rcases hc : h.imm <;>
    by_cases c3 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 1 <;>
    by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
    simp [hc, c3, c4, Enc.immChoice, Enc.imm8, Enc.firstFit, Enc.resolve, Enc.Piece.len,
      rex_eq] at he ⊢
  all_goals
    obtain ⟨-, rfl⟩ := he
    simp only [List.length_cons, leBytes_length, Nat.reduceAdd,
      show Int64.ofNat 3 = 3 from rfl, show Int64.ofNat 4 = 4 from rfl, c3, c4]
    simp [Enc.leBytes, rexB, show Enc.regNum .rax = 0 from rfl]

theorem enc_shift64_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {bs : List UInt8}
    (hop : ∀ L a h, Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W64)) .cl >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = [rexRB .rax d, 0xD3, Enc.modrm 3 k (Enc.regNum d)] := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop L a h, Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode,
    Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, hk8, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    obtain ⟨-, rfl⟩ := he
    simp [rexB, Enc.regNum]

end KrakenRefinement.Sim.AluImm
