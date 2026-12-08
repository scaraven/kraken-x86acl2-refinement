import KrakenRefinement.Sim.Forms.AluImm.WurPost
import KrakenRefinement.Model.Forms.AluImm.ShiftSpec

/-!
# Stage C2 (B2 `AluImm`): Kraken's `rol`/`shl`/`shr` on a 64-bit register, and flag bits

* `rol_eff_*`, `shl_eff_*`, `shr_eff_*`: Kraken's effect of the shift on register `d` with count
  expression `c`, for a masked count of 0, 1 and at least 2 (`succK`: the successor that writes
  `v` to `d` with status `st`). Flags Kraken leaves undefined are universally quantified.
* `wurBits_iff`: `WurBits` (WurPost) in terms of the bits of `out` and `undef`;
  `flagsAgree_bits`: the six status bits of rflags as Kraken's flags.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-! ## Kraken's effect, per count class -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W64 = n)

/-- Kraken's successor of instruction `k` writing `v` to `d` with status `st`. -/
abbrev succK (st : StatusFlags) (v : BitVec 64) : MachineState :=
  ⟨{ dat with status := st, regs := dat.regs.set64 d v },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

/-- The common unfolding of the three shift effects. -/
local macro "shift_eff" : tactic => `(tactic| (
  rw [← get_low64]
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set,
    apply_ite (Effects.All _), Effects.All]))

include hn in
theorem rol_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.rol (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.rol (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat ⟨((dat.regs.get64 d).rotateLeft 1).getLsbD 0, dat.status.pf, dat.status.af,
      dat.status.zf, dat.status.sf, ((dat.regs.get64 d).rotateLeft 1).msb != (dat.regs.get64 d).msb⟩
      ((dat.regs.get64 d).rotateLeft 1)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W64 (.rol (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ o : Bool, P (succK k d dat ⟨((dat.regs.get64 d).rotateLeft n).getLsbD 0, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf, o⟩ ((dat.regs.get64 d).rotateLeft n)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.shl (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.shl (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result (dat.regs.get64 d <<< 1)
      { cf := (dat.regs.get64 d).msb, af,
        of := (dat.regs.get64 d <<< 1).msb != (dat.regs.get64 d).msb })
      (dat.regs.get64 d <<< 1)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W64.bits by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shl_eff_ge2 (h2 : 2 ≤ n) (h64 : n < 64) :
    (instrEffect k (.regular aw .W64 (.shl (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat (.from_result (dat.regs.get64 d <<< n)
      { cf := (dat.regs.get64 d <<< (n - 1)).msb, af, of := o }) (dat.regs.get64 d <<< n)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W64.bits from h64, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.shr (.reg (.low d .W64)) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shift_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.shr (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result (dat.regs.get64 d >>> 1)
      { cf := (dat.regs.get64 d).getLsbD 0, af, of := (dat.regs.get64 d).msb })
      (dat.regs.get64 d >>> 1)) := by
  subst h1
  shift_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W64.bits by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shr_eff_ge2 (h2 : 2 ≤ n) (h64 : n < 64) :
    (instrEffect k (.regular aw .W64 (.shr (.reg (.low d .W64)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat (.from_result (dat.regs.get64 d >>> n)
      { cf := (dat.regs.get64 d).getLsbD (n - 1), af, of := o }) (dat.regs.get64 d >>> n)) := by
  shift_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W64.bits from h64, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

/-! ## Bits -/

theorem rotateLeft_one_lsb (a : BitVec 64) : (a.rotateLeft 1).getLsbD 0 = a.msb := by
  simp [BitVec.msb_eq_getLsbD_last]

theorem shiftLeft_pred_msb (a : BitVec 64) {n : Nat} (h1 : 1 ≤ n) (h64 : n < 64) :
    (a <<< (n - 1)).msb = a.getLsbD (64 - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show 64 - 1 - (n - 1) = 64 - n by omega]
  simp; omega

theorem extractLsb_bool (v : BitVec 32) (i : Nat) :
    Sail.BitVec.extractLsb v i i = bool_to_bits (v.getLsbD i) := by
  rw [extractLsb_eq_ofBool]; cases v.getLsbD i <;> rfl

theorem bool_to_bits_ne_one (b : Bool) : bool_to_bits b ≠ 1#1 ↔ b = false := by
  cases b <;> decide

theorem bool_to_bits_eq_iff (a b : Bool) : bool_to_bits a = bool_to_bits b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem wurBits_iff {out undef : BitVec 32} {c p a z sf o : Bool} :
    WurBits out undef c p a z sf o ↔
      (undef.getLsbD 0 = false → c = out.getLsbD 0) ∧
      (undef.getLsbD 2 = false → p = out.getLsbD 2) ∧
      (undef.getLsbD 4 = false → a = out.getLsbD 4) ∧
      (undef.getLsbD 6 = false → z = out.getLsbD 6) ∧
      (undef.getLsbD 7 = false → sf = out.getLsbD 7) ∧
      (undef.getLsbD 11 = false → o = out.getLsbD 11) := by
  simp only [WurBits, _get_rflagsbits_cf, _get_rflagsbits_pf, _get_rflagsbits_af,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, extractLsb_bool,
    BitVec.setWidth_eq, bool_to_bits_ne_one, bool_to_bits_eq_iff]

theorem flagsAgree_bits [SailChoice] {d : MachineData} {σ : XState} (h : FlagsAgree d σ)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    f.getLsbD 0 = d.status.cf ∧ f.getLsbD 2 = d.status.pf ∧ f.getLsbD 4 = d.status.af ∧
    f.getLsbD 6 = d.status.zf ∧ f.getLsbD 7 = d.status.sf ∧ f.getLsbD 11 = d.status.of := by
  obtain ⟨g, hg, h0, h2, h4, h6, h7, h11, -⟩ := h
  rw [hf] at hg; cases hg
  simp only [BitVec.getLsbD_eq_getElem (by decide : 0 < 32), BitVec.getLsbD_eq_getElem
    (by decide : 2 < 32), BitVec.getLsbD_eq_getElem (by decide : 4 < 32),
    BitVec.getLsbD_eq_getElem (by decide : 6 < 32), BitVec.getLsbD_eq_getElem (by decide : 7 < 32),
    BitVec.getLsbD_eq_getElem (by decide : 11 < 32)]
  exact ⟨h0, h2, h4, h6, h7, h11⟩

end KrakenRefinement.Sim.AluImm
