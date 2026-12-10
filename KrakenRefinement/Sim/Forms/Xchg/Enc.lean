import KrakenRefinement.Sim.Forms.Xchg.Kraken

/-!
# Stage T1 (`xchg`): the encoder's bytes

`Enc.xchgOp` (`Encoder/Core.lean`) for `xchg d, s` with two registers emits, with `pre`/REX.W from
`Enc.opsz w`:
* the accumulator form when `accReg h d s = some r` (widths 16 to 64, no `noAcc`, one operand the
  accumulator, not `xchg %eax, %eax`): `90` alone when REX.W is set and `r` is `rax`
  (`xchg %rax, %rax`), else `pre REX (90 + r)` (`enc_xchg_acc`);
* otherwise `pre REX 86|87 ModRM` with `s` in `reg` and `d` in `rm`, or under `swap` the other
  way round (`enc_xchg_modrm`).
`enc_xchg_mr`: `xchg [m], r` is `86`/`87 /r` over `memMod` (never the accumulator form).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Xchg

/-- `86` at width 8, `87` otherwise. -/
def xOpc (w : Width) : UInt8 := UInt8.ofNat (if w = .W8 then 0x86 else 0x87)

/-- The register the encoder puts in the opcode byte (`90+r`) for `xchg d, s`, if any. -/
def accReg {w : Width} (h : Enc.Hint) (d s : Reg w) : Option (Reg w) :=
  if w = .W8 || h.noAcc || (w = .W32 && Enc.isAcc d && Enc.isAcc s) then none
  else if Enc.isAcc d then some s else if Enc.isAcc s then some d else none

theorem xchgOp_reg (aw : Width) (h : Enc.Hint) {w : Width} (d s : Reg w) :
    Enc.xchgOp aw h (.reg d) s =
      match accReg h d s with
      | some r => if (Enc.opsz w).2 && Enc.isAcc r then some [Enc.lits [0x90]]
        else Enc.withOpReg (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) 0x90 [[]]
      | none => if h.swap then
          Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode d) (Enc.regMod s) [xOpc w] [[]]
        else Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode s) (Enc.regMod d) [xOpc w]
          [[]] := by
  simp only [Enc.xchgOp]
  split
  · next heq => simp only [accReg, heq]
  · next heq heq2 =>
    cases heq2; simp only [accReg, heq, xOpc, Enc.byteOr]
  · next heq2 => cases heq2

/-- `encode` of a form whose candidates are one list of literal bytes. -/
theorem enc_lits {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs l : List UInt8}
    (hop : Enc.encodeAt L a h i = some [Enc.lits l] >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) : bs = l := by
  simp only [Enc.encode, hop, Option.bind_eq_bind, Option.bind_some, Enc.firstFit] at he
  rw [resolve_eq, mapM_lits] at he
  simp only [Option.map_some, Option.some_or] at he
  split at he
  · cases he; exact flatten_map_singleton l
  · simp at he

/-- `encode` of a `withOpReg` form (register in the opcode byte, no tail). -/
theorem enc_opreg {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8}
    {pre : List UInt8} {W : Bool} {rc : Enc.RegCode} {opc : Nat}
    (hop : Enc.encodeAt L a h i = Enc.withOpReg pre W rc opc [[]] >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    ∃ rx, Enc.rex W false false (decide (8 ≤ rc.num)) rc.needRex rc.noRex = some rx ∧
      bs = pre ++ rx ++ [UInt8.ofNat (opc + rc.num % 8)] := by
  simp only [Enc.withOpReg] at hop
  cases hr : Enc.rex W false false (decide (8 ≤ rc.num)) rc.needRex rc.noRex with
  | none => simp [Enc.encode, hop, hr] at he
  | some rx =>
    refine ⟨rx, rfl, enc_lits (by rw [hop, hr]; simp) he⟩

/-- The bytes of `xchg d, s` with two registers. -/
theorem enc_xchg_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {w : Width}
    {d s : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.xchg (.reg d) s)) = some bs) :
    (accReg h d s = none ∧ ∃ rx, Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.regCode s).num)) false
        (decide (8 ≤ (Enc.regCode d).num)) ((Enc.regCode s).needRex || (Enc.regCode d).needRex)
        ((Enc.regCode s).noRex || (Enc.regCode d).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [xOpc w] ++
        [Enc.modrm 3 (Enc.regCode s).num (Enc.regCode d).num]) ∨
    (accReg h d s = none ∧ ∃ rx, Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.regCode d).num)) false
        (decide (8 ≤ (Enc.regCode s).num)) ((Enc.regCode d).needRex || (Enc.regCode s).needRex)
        ((Enc.regCode d).noRex || (Enc.regCode s).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [xOpc w] ++
        [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode s).num]) ∨
    (∃ r, accReg h d s = some r ∧ (Enc.opsz w).2 = true ∧ Enc.isAcc r = true ∧ bs = [0x90]) ∨
    (∃ r rx, accReg h d s = some r ∧ ((Enc.opsz w).2 && Enc.isAcc r) = false ∧
      Enc.rex (Enc.opsz w).2 false false (decide (8 ≤ (Enc.regCode r).num))
        (Enc.regCode r).needRex (Enc.regCode r).noRex = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [UInt8.ofNat (0x90 + (Enc.regCode r).num % 8)]) := by
  have hop : Enc.encodeAt L a h (.regular aw w (.xchg (.reg d) s)) =
      Enc.xchgOp aw h (.reg d) s >>= Enc.firstFit L a := by
    cases w <;> rfl
  rw [xchgOp_reg] at hop
  cases hacc : accReg h d s with
  | none =>
    simp only [hacc] at hop
    cases hsw : h.swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hop
      exact .inl ⟨rfl, enc_rr hop he⟩
    · simp only [hsw, ↓reduceIte] at hop
      exact .inr (.inl ⟨rfl, enc_rr hop he⟩)
  | some r =>
    simp only [hacc] at hop
    cases hz : ((Enc.opsz w).2 && Enc.isAcc r)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hop
      obtain ⟨rx, hrx, hbs⟩ := enc_opreg hop he
      exact .inr (.inr (.inr ⟨r, rx, rfl, hz, hrx, hbs⟩))
    · simp only [hz, ↓reduceIte] at hop
      simp only [Bool.and_eq_true] at hz
      exact .inr (.inr (.inl ⟨r, rfl, hz.1, hz.2, enc_lits hop he⟩))

end KrakenRefinement.Sim.Xchg
