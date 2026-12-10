import KrakenRefinement.Sim.Forms.Rmw.Finish

/-!
# Stage T1 (`xchg`): the forms and Kraken's side

* `XchgRR w`: `xchg d, s` on two registers of width `w` (any address-size tag), every register of
  the width, `ah`..`bh` included; `XchgMR w`: `xchg [b + ix + e], r` at address size 64.
* Kraken (`Operation.interp`, `.xchg dst src`): it reads `dst` (`a`), reads `src` (`b`), writes
  `b` to `dst` (for memory: stores at the address it loaded from) and then `a` to `src`
  (`xchg_rr_instrEffect`, `xchg_mr_all`). For two registers the result is `xregs`.
* The model writes the `r/m` operand first and the `reg` operand second; under the encoder's
  `swap` hint (and for the accumulator form with the accumulator as `src`) that is the other
  order. `xregs_comm` shows that the two orders give the same registers: two writes to different
  base registers commute (`set_set_comm`), two writes to the same register of width 16 to 64 are
  writes of equal values (`d = s`), and at width 8 a low and a high byte of one register are
  disjoint (`set_low_high_comm`).
* `xregs_self`: `xchg r, r` at 16 and 64 bits changes nothing (the model's `66 90`/`90` is `nop`).
-/

open Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.Xchg

/-! ## The forms -/

/-- `xchg d, s` on two registers of width `w`. -/
def XchgRR (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg w), i = .regular aw w (.xchg (.reg d) s)

/-- `xchg [b + ix + e], r` at width `w`, address size 64. -/
def XchgMR (w : Width) (i : Instr) : Prop :=
  ∃ (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w),
    i = .regular .W64 w (.xchg (.mem ⟨some (.reg b), ix, e⟩) r)

/-- Kraken's registers after `xchg d, s`: `d := s`, then `s := d`'s old value. -/
def xregs {w : Width} (m : Reg64s) (d s : Reg w) : Reg64s :=
  (m.set d (m.get s)).set s (m.get d)

/-! ## Kraken's steps -/

section Kraken
variable [Host]

theorem xchg_rr_instrEffect (k : Nat) (aw : Width) {w : Width} (d s : Reg w) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.xchg (.reg d) s)) dat).All P ↔
      P ⟨{ dat with regs := xregs dat.regs d s }, nxt k⟩ := Iff.rfl

theorem xchg_mr_all (k : Nat) {w : Width} (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (r : Reg w) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (.xchg (.mem ⟨some (.reg b), ix, e⟩) r)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      (dat.store (kA k dat.regs b ix e) (w := w) (dat.regs.get r) fun d' =>
        .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P := by
  replace h := instrEffect_op h
  simp only [Operation.interp, RegOrMem.interp] at h
  exact loadW_all h

/-- The converse of `xchg_mr_all`, for a concrete run. -/
theorem xchg_mr_intro (k : Nat) {w : Width} (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (r : Reg w) (dat : MachineData) (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs)
    (h : (dat.store (kA k dat.regs b ix e) (w := w) (dat.regs.get r) fun d' =>
        .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P) :
    (instrEffect k (.regular .W64 w (.xchg (.mem ⟨some (.reg b), ix, e⟩) r)) dat).All P := by
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  exact loadW_intro hl h

end Kraken

/-! ## Kraken's register file -/

theorem set64_set64_comm (m : Reg64s) {r q : Reg64} (v u : BitVec 64) (h : r ≠ q) :
    (m.set64 r v).set64 q u = (m.set64 q u).set64 r v := by
  cases r <;> cases q <;> first | exact absurd rfl h | rfl

theorem set64_set64_self (m : Reg64s) (r : Reg64) (v u : BitVec 64) :
    (m.set64 r v).set64 r u = m.set64 r u := by
  cases r <;> rfl

theorem nmerge_set64_ne {w : Width} (m : Reg64s) {q : Reg64} (u : BitVec 64) (r : Reg w)
    (v : BitVec w.bits) (h : q ≠ r.base) : nmerge (m.set64 q u) r v = nmerge m r v := by
  have hq : (m.set64 q u).get64 r.base = m.get64 r.base := get64_set64_ne _ _ h
  cases w <;> cases r <;> simp only [Reg.base] at hq <;>
    simp [nmerge, Reg64s.set, Reg64s.get, Reg.base, get64_set64_self, hq]

/-- Two writes to registers with different base registers commute. -/
theorem set_set_comm {w : Width} (m : Reg64s) (d s : Reg w) (x y : BitVec w.bits)
    (h : d.base ≠ s.base) : (m.set d x).set s y = (m.set s y).set d x := by
  rw [set_all m d, set_all _ s, set_all m s, set_all _ d, nmerge_set64_ne _ _ _ _ h,
    nmerge_set64_ne _ _ _ _ (Ne.symm h), set64_set64_comm _ _ _ h]

theorem mergeHigh8_mergeLow8 (o : BitVec 64) (x y : BitVec 8) :
    mergeHigh8 (mergeLow8 o x) y = mergeLow8 (mergeHigh8 o y) x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mergeHigh8, mergeLow8, changeSlice_bits, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> simp [h8, hi] <;> omega

/-- A write to the low byte and a write to the high byte (`ah`..`bh`) of one register commute. -/
theorem set_low_high_comm (m : Reg64s) (b : Reg64) (hi : Reg .W8)
    (hh : hi = .ah ∨ hi = .ch ∨ hi = .dh ∨ hi = .bh) (hb : hi.base = b) (x y : BitVec 8) :
    (m.set (.low b .W8) x).set hi y = (m.set hi y).set (.low b .W8) x := by
  rw [set_all m (.low b .W8), set_all _ hi, set_all m hi, set_all _ (.low b .W8), nmerge_low8,
    nmerge_high _ _ hh, nmerge_high _ _ hh, nmerge_low8]
  rw [show (Reg.low b .W8).base = b from rfl, hb]
  simp only [get64_set64_self, set64_set64_self, mergeHigh8_mergeLow8]

/-- Two writes to different 8-bit registers of one base register (a low and a high byte) commute. -/
theorem set8_comm (m : Reg64s) : ∀ (d s : Reg .W8), d.base = s.base → d ≠ s →
    ∀ x y, (m.set d x).set s y = (m.set s y).set d x
  | .low _ _, .ah, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb; exact set_low_high_comm m _ .ah (.inl rfl) rfl x y
  | .low _ _, .ch, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact set_low_high_comm m _ .ch (.inr (.inl rfl)) rfl x y
  | .low _ _, .dh, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact set_low_high_comm m _ .dh (.inr (.inr (.inl rfl))) rfl x y
  | .low _ _, .bh, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact set_low_high_comm m _ .bh (.inr (.inr (.inr rfl))) rfl x y
  | .ah, .low _ _, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact (set_low_high_comm m _ .ah (.inl rfl) rfl y x).symm
  | .ch, .low _ _, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact (set_low_high_comm m _ .ch (.inr (.inl rfl)) rfl y x).symm
  | .dh, .low _ _, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact (set_low_high_comm m _ .dh (.inr (.inr (.inl rfl))) rfl y x).symm
  | .bh, .low _ _, hb, _, x, y => by
    simp only [Reg.base] at hb; subst hb
    exact (set_low_high_comm m _ .bh (.inr (.inr (.inr rfl))) rfl y x).symm
  | .low _ _, .low _ _, hb, hds, _, _ => by
    simp only [Reg.base] at hb; subst hb; exact absurd rfl hds
  | .ah, .ah, _, hds, _, _ => absurd rfl hds
  | .ah, .ch, hb, _, _, _ => absurd hb (by decide)
  | .ah, .dh, hb, _, _, _ => absurd hb (by decide)
  | .ah, .bh, hb, _, _, _ => absurd hb (by decide)
  | .ch, .ah, hb, _, _, _ => absurd hb (by decide)
  | .ch, .ch, _, hds, _, _ => absurd rfl hds
  | .ch, .dh, hb, _, _, _ => absurd hb (by decide)
  | .ch, .bh, hb, _, _, _ => absurd hb (by decide)
  | .dh, .ah, hb, _, _, _ => absurd hb (by decide)
  | .dh, .ch, hb, _, _, _ => absurd hb (by decide)
  | .dh, .dh, _, hds, _, _ => absurd rfl hds
  | .dh, .bh, hb, _, _, _ => absurd hb (by decide)
  | .bh, .ah, hb, _, _, _ => absurd hb (by decide)
  | .bh, .ch, hb, _, _, _ => absurd hb (by decide)
  | .bh, .dh, hb, _, _, _ => absurd hb (by decide)
  | .bh, .bh, _, hds, _, _ => absurd rfl hds

/-- The model's order of the two writes (`r/m` first) gives Kraken's registers in either order. -/
theorem xregs_comm {w : Width} (m : Reg64s) (d s : Reg w) :
    xregs m d s = (m.set s (m.get d)).set d (m.get s) := by
  unfold xregs
  by_cases hb : d.base = s.base
  · by_cases hds : d = s
    · subst hds; rfl
    · cases w with
      | W8 => exact set8_comm m d s hb hds _ _
      | _ => cases d; cases s; simp only [Reg.base] at hb; subst hb; exact absurd rfl hds
  · exact set_set_comm m d s _ _ hb

theorem set64_get64_self (m : Reg64s) (r : Reg64) : m.set64 r (m.get64 r) = m := by
  cases m; cases r <;> rfl

/-- Writing a 16- or 64-bit register's own value back changes nothing. -/
theorem set_get_self {w : Width} (hw : w = .W16 ∨ w = .W64) (m : Reg64s) (r : Reg w) :
    m.set r (m.get r) = m := by
  rcases hw with rfl | rfl
  · cases r with
    | low b _ =>
      rw [set_all, nmerge_low16, get_low16]
      have : mergeLow16 (m.get64 b) ((m.get64 b).setWidth 16) = m.get64 b := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [mergeLow16, changeSlice_bits, Sail.BitVec.updateSubrange,
          Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
          decide_true, Bool.true_and]
        by_cases h16 : i < 16 <;> simp [h16, hi] <;> omega
      rw [this]; exact set64_get64_self m b
  · cases r with
    | low b _ =>
      rw [set_all]
      simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self, get_low64]
      exact set64_get64_self m b

/-- `xchg r, r` at 16 or 64 bits leaves the registers as they were. -/
theorem xregs_self {w : Width} (hw : w = .W16 ∨ w = .W64) (m : Reg64s) (r : Reg w) :
    xregs m r r = m := by
  rw [xregs, set_get_self hw, set_get_self hw]

end KrakenRefinement.Sim.Xchg
