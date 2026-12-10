import KrakenRefinement.Sim.Forms.AluImm.Shift8

/-!
# Batch B2 (`AluImm`): FINDING, `rol r8, imm8` (`ShiftI 8 rol`) at counts 9..31 (I-6, fixed)

Round 4 stage P4 fixed the translator's rotation primitive (REGEN-2026-NOTES item 20): the model now
rotates by the count modulo the width, and `model_rol8_9_fixed` checks that it gives Kraken's (and
the CPU's) value at the counterexample below. The text below describes the round-3 model; its
statement `model_rol8_9` (result `0x00`, CF = 0) is false for the fixed model and was removed.

Counterexample: `rol al, 9` (`C0 C0 09`) with `al = 0x80`.
* Both sides mask the count byte to 5 bits at operand size 1: the model's handler
  (`count_mask31`, mask 31 without REX.W) and Kraken (`interpMasked` at `.W8`, mask `0x1f`) both
  use the count 9 (`model_count_9`, `kraken_count_9`).
* Kraken rotates by the count modulo 8 (`BitVec.rotateLeft`): `al` becomes `0x01`, CF = 1
  (`kraken_rol8_eff_ge2`, `kraken_value_9`). This is the architectural result (Intel SDM, ROL:
  `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE`).
* The model's `rol_spec_8` computes `rotate_left_bits x 8 9 = (x <<< 9) ||| (x >>> (8 - 9))`;
  a right shift by the negative amount `-1` is a left shift, so the result is `x <<< 1 = 0x00`,
  CF = 0 (`model_rol8_9`).
So the model's spec value is `al = 0x00` and Kraken's step writes `al = 0x01`; no choice of the
model's undefined flags (OF only) closes the gap.
Checked here: the two ends (the model's count and `shiftSpec 0 1` value; Kraken's count, effect
and value). By inspection only, not stated here: that the model's step for `C0 C0 09` reaches
`rol_spec` at size 1 with the unreduced count (`vendor/x86isa/Out/RotateAndShift.lean:100-120`;
`shift8_ib_exec_run` admits only digits 4 and 5), hence that `InstrSimFor Enc.enc RolI8` is false.
Check: `lake env lean test/c2-aluImm/RolI8Finding.lean` in the worktree.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm.RolI8Finding

/-- The model's handler count for the count byte 9 at operand size 1. -/
theorem model_count_9 :
    Sail.BitVec.truncate (bits_of_int 31 256 &&& Sail.BitVec.zeroExtend (9#8) 256) 6 = 9#6 := by
  rw [count_mask31]; decide

/-- The fixed model's `rol` spec at size 1, count 9, on `0x80`: result 0x01, CF = 1, OF
undefined, Kraken's value (`kraken_value_9`). -/
theorem model_rol8_9_fixed [SailChoice] (f : BitVec 32) (σ : XState) :
    (shiftSpec 0 1 ((0x80#8).setWidth 64) 9#6 f).run σ =
      .ok (0x01#64, _update_rflagsbits_cf f 1#1, ofMask) σ := by
  simp only [shiftSpec_rol, rol_spec, rol_spec_8]
  rfl

/-- Kraken's count for `.imm8 9` at `.W8`. -/
theorem kraken_count_9 [Labels] (dat : MachineData) (p : Std.Rco Int64) :
    (ShiftCountExpr.imm8 (ConstExpr.int64 (9 : Int64))).interpMasked dat p .W8 = 9 := by
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]
  decide

/-- Kraken's `rol r8` for a masked count of at least 2: the low byte becomes the rotation, CF its
lsb, OF undefined. -/
theorem kraken_rol8_eff_ge2 [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr)
    (dat : MachineData) (P : MachineState → Prop) {n : Nat}
    (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = n) (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W8 (.rol (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ o : Bool, P (succK8 k d dat ⟨((dat.regs.get (.low d .W8)).rotateLeft n).getLsbD 0,
      dat.status.pf, dat.status.af, dat.status.zf, dat.status.sf, o⟩
      ((dat.regs.get (.low d .W8)).rotateLeft n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

/-- Kraken's value and CF at count 9 on `0x80`. -/
theorem kraken_value_9 :
    (0x80#8).rotateLeft 9 = 0x01#8 ∧ ((0x80#8).rotateLeft 9).getLsbD 0 = true := by
  decide

/-- The two results of the round-3 model and Kraken differed (that model's low byte of `0#64` was
`0x00`). -/
theorem results_differ : ((0#64 : BitVec 64).setWidth 8) ≠ (0x80#8).rotateLeft 9 := by
  decide

end KrakenRefinement.Sim.AluImm.RolI8Finding

#print axioms KrakenRefinement.Sim.AluImm.RolI8Finding.model_rol8_9_fixed
#print axioms KrakenRefinement.Sim.AluImm.RolI8Finding.kraken_rol8_eff_ge2
