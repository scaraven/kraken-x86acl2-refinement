import KrakenRefinement.Sim.Forms.AluImm.Shift32
import KrakenRefinement.Sim.Forms.AluImm.Shrd64

/-!
# Stage E3 (`S_shift2`): the encoder's bytes

* `enc_shift32_cl`: `shiftOp k` on a 32-bit register with count `cl`: `[REX.B] D3 /k`;
* `enc_shxd64_imm`, `enc_shxd64_cl`: `shld`/`shrd r64, r64, imm8|cl`:
  `REX.W 0F op /r [ib]` with the source in ModRM `reg` (`op` = `A4`/`AC` with an imm8, `A5`/`AD`
  with `cl`);
* `enc_shxd32_imm`, `enc_shxd32_cl`: the 32-bit forms, `[REX] 0F op /r [ib]` (`rex32`).
The imm8 value is the count expression over the instruction's own extent, as Kraken reads it.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

theorem enc_shift32_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W32)) .cl >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = rex32 .rax d ++ [0xD3, Enc.modrm 3 k (Enc.regNum d)] := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h8 : 8 ≤ Enc.regNum d <;>
  · simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, Enc.byteOr, hk8, Enc.rex, h8, Enc.firstFit, Enc.resolve, Enc.Piece.len,
      rexOpt] at he ⊢
    obtain ⟨-, rfl⟩ := he
    simp [rexB, show Enc.regNum .rax = 0 from rfl]

/-- The opcode byte of `shld` (`l`) or `shrd` with an imm8 count; `+ 1` for `cl`. -/
def shxdImm (l : Bool) : UInt8 := if l then 0xa4 else 0xac

/-- The operation `shld` (`l`) or `shrd`. -/
def shxdOperation {w : Width} (l : Bool) (d : RegOrMem w) (r : Reg w) (c : ShiftCountExpr) :
    Operation w :=
  if l then .shld d r c else .shrd d r c

theorem enc_shxd64_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) .cl)) = some bs) :
    bs = [rexRB r d, 0x0F, shxdImm l + 1, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] := by
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rex_eq] at he
    simp [Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    exact he.2.symm

theorem enc_shxd64_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) (.imm8 e))) =
        some bs) :
    bs = [rexRB r d, 0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++
      Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1 := by
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rex_eq] at he
    simp [Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.imm8] at he
    by_cases c5 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
    simp [c5] at he
    obtain ⟨-, rfl⟩ := he
    simp [Enc.leBytes, shxdImm, show Int64.ofNat 5 = 5 from rfl]
    rfl

theorem enc_shxd32_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) .cl)) = some bs) :
    bs = rex32 r d ++ [0x0F, shxdImm l + 1, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] := by
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rexOpt_eq, e1] at he
    rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hx] at he ⊢
      simp [Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
      rw [← he.2]; rfl

theorem enc_shxd32_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) (.imm8 e))) =
        some bs) :
    bs = rex32 r d ++ [0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++
      Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1 := by
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rexOpt_eq, e1] at he
    rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hx] at he ⊢
      simp [Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.imm8] at he
      by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c5 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      simp [c4, c5] at he <;>
      obtain ⟨-, rfl⟩ := he <;>
      simp [Enc.leBytes, shxdImm, show Int64.ofNat 4 = 4 from rfl,
        show Int64.ofNat 5 = 5 from rfl]

end KrakenRefinement.Sim.Shift2
