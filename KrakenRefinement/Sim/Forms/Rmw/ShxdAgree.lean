import KrakenRefinement.Sim.Forms.Rmw.ShxdK
import KrakenRefinement.Sim.Forms.Rmw.ShiftAgree32
import KrakenRefinement.Sim.Forms.Shift2.Shxd64

/-!
# Stage S4b: `shld`/`shrd` on memory, the model's spec against Kraken's outcomes

`XAgree l w`: for every loaded value `x`, source `y`, masked count `c6` below the width and flags
`f` agreeing with Kraken's status `st`, the model's `shxdSpec l (wsz w)` on `x` and `y` returns
`(res, false, out, undef)` (result defined), and every status whose bits agree with `out` where
`undef` is clear (`WurBits`), together with `res` at the width, is one of Kraken's outcomes
(`ShxdKOut`). The four proofs (`shld`/`shrd` at 32 and 64 bits) are the register forms'
(stage E3 `shld64_sim`, `shrdX64_sim`, `shld32_sim`, `shrd32_sim`) per count class 0, 1, ≥ 2, with
Kraken's register successor replaced by `ShxdKOut`: the same spec lemmas (`shld64_spec_one` &
co., `ShxdSpec.lean`, `AluImm/Shrd.lean`) and bit facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

/-- The model's `shld` (`l`) / `shrd` spec and Kraken's outcomes agree at width `w`. -/
def XAgree (l : Bool) (w : Width) : Prop :=
  ∀ (x y : BitVec w.bits) (c6 : BitVec 6), c6.toNat < w.bits →
    ∀ (f : BitVec 32) (st : StatusFlags),
    f.getLsbD 0 = st.cf → f.getLsbD 2 = st.pf → f.getLsbD 4 = st.af → f.getLsbD 6 = st.zf →
    f.getLsbD 7 = st.sf → f.getLsbD 11 = st.of →
    ∃ (res : BitVec 64) (out undef : BitVec 32),
      (∀ σ', (shxdSpec l (wsz w) (x.setWidth 64) (y.setWidth 64) c6 f).run σ' =
        .ok (res, false, out, undef) σ') ∧
      ∀ cf pf af zf sf of, WurBits out undef cf pf af zf sf of →
        ShxdKOut l x y c6.toNat st ⟨cf, pf, af, zf, sf, of⟩ (res.setWidth w.bits)

/-- Bits of the model's `out`/`undef` in a `WurBits` hypothesis (64-bit `shld`/`shrd` flags). -/
local macro "wur_simp_shxd" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shrdFlags1, shiftFlags, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

/-- The same at 32 bits. -/
local macro "wur_simp_shxd32" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags32, shxdFlags32, ofMask, afOfMask, afMask,
    Mk_rflagsbits, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne,
    getLsbD_update_bit_same, getLsbD_bool_to_bits, BitVec.getLsbD_zero,
    show (1#1).getLsbD 0 = true from rfl, Bool.true_eq_false, false_implies, forall_const,
    true_and, and_true] at $h:ident))

theorem xagree_shld64 : XAgree true .W64 := by
  intro x y c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x y
  have h64 : c6.toNat < 64 := c6.isLt
  simp only [shxdSpec, ↓reduceIte, show wsz .W64 = 8 from rfl, BitVec.setWidth_eq]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shld64_spec_zero x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], shldRes_zero x y⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shld64_spec_one x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte, shxdV,
      shxdCF]
    refine ⟨(shldK_eq x y 1).symm, af, _, fun _ => rfl, ?_⟩
    simp only [status_from_result, ← shldK_eq, Nat.sub_self, BitVec.shiftLeft_zero]
    rw [bne_comm]; rfl
  · refine ⟨_, _, _, fun σ' => shld64_spec_ge2 x y c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, shxdV, shxdCF]
    refine ⟨(shldK_eq x y _).symm, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result, ← shldK_eq,
      shiftLeft_pred_msb _ (by omega : 1 ≤ c6.toNat) h64]
    rfl

theorem xagree_shrd64 : XAgree false .W64 := by
  intro x y c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x y
  have h64 : c6.toNat < 64 := c6.isLt
  simp only [shxdSpec, show wsz .W64 = 8 from rfl, BitVec.setWidth_eq]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shrd64_spec_zero x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], shrdRes_zero x y⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shrd64_spec_one x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte, shxdV,
      shxdCF]
    refine ⟨rfl, af, _, fun _ => rfl, ?_⟩
    simp only [status_from_result, Nat.sub_self]
    rw [bne_comm]; rfl
  · refine ⟨_, _, _, fun σ' => shrd64_spec_ge2 x y c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, shxdV, shxdCF]
    refine ⟨rfl, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result]
    rfl

theorem xagree_shld32 : XAgree true .W32 := by
  intro x y c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x y
  change c6.toNat < 32 at h32
  simp only [shxdSpec, ↓reduceIte, show wsz .W32 = 4 from rfl]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shld32_spec_zero x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], by rw [setWidth_setWidth_32, shldRes32_zero]⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shld32_spec_one x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte, shxdV,
      shxdCF, setWidth_setWidth_32]
    refine ⟨(shldK32_eq x y 1).symm, af, _, fun _ => rfl, ?_⟩
    simp only [status_from_result32, ← shldK32_eq, Nat.sub_self, BitVec.shiftLeft_zero]
    rw [bne_comm]; rfl
  · refine ⟨_, _, _, fun σ' => shld32_spec_ge2 x y c6 h2 h32 f σ',
      fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, shxdV, shxdCF,
      setWidth_setWidth_32]
    refine ⟨(shldK32_eq x y _).symm, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result32, ← shldK32_eq,
      shiftLeft_pred_msb32 _ (by omega : 1 ≤ c6.toNat) h32]
    rfl

theorem xagree_shrd32 : XAgree false .W32 := by
  intro x y c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x y
  change c6.toNat < 32 at h32
  simp only [shxdSpec, show wsz .W32 = 4 from rfl]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shrd32_spec_zero x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], by rw [setWidth_setWidth_32, shrdRes32_zero]⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shrd32_spec_one x y f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte, shxdV,
      shxdCF, setWidth_setWidth_32]
    refine ⟨(shrdK32_eq x y 1).symm, af, _, fun _ => rfl, ?_⟩
    simp only [status_from_result32, ← shrdK32_eq, Nat.sub_self]
    rw [bne_comm]; rfl
  · refine ⟨_, _, _, fun σ' => shrd32_spec_ge2 x y c6 h2 h32 f σ',
      fun cf pf af zf sf o hW => ?_⟩
    wur_simp_shxd32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [ShxdKOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, shxdV, shxdCF,
      setWidth_setWidth_32]
    refine ⟨(shrdK32_eq x y _).symm, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result32, ← shrdK32_eq]
    rfl

/-- The four `(l, w)` cells. -/
theorem xagree_all (l : Bool) (w : Width) (hw : w = .W32 ∨ w = .W64) : XAgree l w := by
  rcases hw with rfl | rfl <;> cases l
  · exact xagree_shrd32
  · exact xagree_shld32
  · exact xagree_shrd64
  · exact xagree_shld64

end KrakenRefinement.Sim.Rmw
