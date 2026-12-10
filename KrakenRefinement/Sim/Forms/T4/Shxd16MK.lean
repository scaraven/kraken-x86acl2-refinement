import KrakenRefinement.Sim.Forms.T4.Shxd16

/-!
# Stage T4 (round 3): `shld`/`shrd` on a 16-bit memory operand, Kraken side and agreement

* `ShxdKOut16 l x y n st t v`: Kraken's outcomes (status `t`, stored word `v`) of 16-bit `shld`
  (`l`) / `shrd` at the masked count `n`: S4b's `ShxdKOut` for `n ≤ 16`, and every outcome for
  `n > 16` (Kraken's `undefined` status and `undefined` result, both universally quantified);
* `shxd16_mem_all`: Kraken's step of `shld`/`shrd word [A], r16, c` loads 2 bytes at
  `A = kA k regs b ix e` and, for every outcome, sets the status and stores the word at `A`;
* `xagree16`: for every count below 32 the model's `shxdSpec l 2` result `(res, u, out, undef)`
  and every word `v` with `v = res` when `u = false`, every status agreeing with `out` off
  `undef` (`WurBits`) together with `v`'s low word is one of Kraken's outcomes.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowShift KrakenRefinement.Model.T4
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.T4

/-- Kraken's outcomes `(t, v)` of 16-bit `shld` (`l`) / `shrd` at the masked count `n`. -/
def ShxdKOut16 (l : Bool) (x y : BitVec 16) (n : Nat) (st t : StatusFlags) (v : BitVec 16) :
    Prop :=
  16 < n ∨ ShxdKOut (w := .W16) l x y n st t v

section Kraken
variable [Host]

theorem shxd16_mem_all (k : Nat) (l : Bool) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (r : Reg64) (c : ShiftCountExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 .W16
      (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r .W16) c)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) Width.W16.bytes = some bs ∧
      ∀ t v, ShxdKOut16 l (BitVec.ofInt 16 (Int.ofBytes bs)) (dat.regs.get (.low r .W16))
        (c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ .W16) dat.status t v →
        ({ dat with status := t }.store (kA k dat.regs b ix e) (w := .W16) v
          fun d' => .done ⟨d', nxt k⟩).All P := by
  replace h := instrEffect_op h
  cases l
  all_goals
    simp only [Operation.interp, shxdOperation, Bool.false_eq_true, ↓reduceIte, RegOrMem.interp,
      Reg.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun t v hK => ?_⟩
    simp only [ShxdKOut16, ShxdKOut, shxdV, shxdCF, Bool.false_eq_true, ↓reduceIte] at hK
    generalize BitVec.ofInt Width.W16.bits (Int.ofBytes bs) = x at h hK
    generalize c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ .W16 = n at h hK
    by_cases hb : 16 < n
    · have h0 : (n == 0) = false := by simp; omega
      simp only [h0, Bool.false_eq_true, ↓reduceIte, show n > Width.W16.bits from hb,
        MachineData.set, Effects.All] at h
      exact h t v
    replace hK := hK.resolve_left hb
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨rfl, rfl⟩ := hK
      simp only [beq_self_eq_true, ↓reduceIte, MachineData.set] at h
      exact h
    simp only [h0, ↓reduceIte] at hK
    obtain ⟨rfl, af, of, hof, rfl⟩ := hK
    simp only [show (n == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte,
      show ¬ (n > Width.W16.bits) from hb, MachineData.set, Effects.All] at h
    replace h := h af
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [hof rfl]; exact h
    · simp only [show (n == 1) = false by simpa using h1, Bool.false_eq_true, ↓reduceIte,
        Effects.All] at h
      exact h of

end Kraken

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (16-bit `shld`/`shrd`). -/
local macro "wur_simp16m" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags16, shxdFlags16, ofMask, afOfMask, afMask,
    Mk_rflagsbits, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne,
    getLsbD_update_bit_same, getLsbD_bool_to_bits, BitVec.getLsbD_zero,
    show (1#1).getLsbD 0 = true from rfl, Bool.true_eq_false, false_implies, forall_const,
    true_and, and_true] at $h:ident))

section Agree
variable [SailChoice]

theorem xagree16 (l : Bool) (x y : BitVec 16) (c6 : BitVec 6) (hc : c6.toNat < 32)
    (f : BitVec 32) (st : StatusFlags)
    (hfc : f.getLsbD 0 = st.cf) (hfp : f.getLsbD 2 = st.pf) (hfa : f.getLsbD 4 = st.af)
    (hfz : f.getLsbD 6 = st.zf) (hfs : f.getLsbD 7 = st.sf) (hfo : f.getLsbD 11 = st.of) :
    ∃ (res : BitVec 64) (u : Bool) (out undef : BitVec 32),
      (∀ σ', (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) c6 f).run σ' =
        .ok (res, u, out, undef) σ') ∧
      ∀ v : BitVec 64, (u = false → v = res) → ∀ cf pf af zf sf of,
        WurBits out undef cf pf af zf sf of →
        ShxdKOut16 l x y c6.toNat st ⟨cf, pf, af, zf, sf, of⟩ (v.setWidth 16) := by
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat ≤ 16) ∨
    16 < c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, _, shxd16_spec_zero l x y f, fun v hv cf pf af zf sf o hW => ?_⟩
    obtain rfl := hv rfl
    wur_simp16m at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine .inr ?_
    simp only [ShxdKOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    refine ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, _, shxd16_spec_one l x y f, fun v hv cf pf af zf sf o hW => ?_⟩
    obtain rfl := hv rfl
    wur_simp16m at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine .inr ?_
    simp only [ShxdKOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi], af, _, fun _ => rfl, ?_⟩
    simp only [status_from_result16]
    rw [bne_comm]
  · refine ⟨_, _, _, _, shxd16_spec_mid l x y c6 h2 hw f, fun v hv cf pf af zf sf o hW => ?_⟩
    obtain rfl := hv rfl
    wur_simp16m at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    refine .inr ?_
    simp only [ShxdKOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi], af, o,
      fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result16]
  · obtain ⟨res, hs⟩ := shxd16_spec_big l x y c6 hw f
    exact ⟨res, true, f, bigMask16 f, hs, fun _ _ _ _ _ _ _ _ _ => .inl hw⟩

end Agree

end KrakenRefinement.Sim.T4
