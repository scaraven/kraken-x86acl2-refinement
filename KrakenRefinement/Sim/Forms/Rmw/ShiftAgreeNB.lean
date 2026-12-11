import KrakenRefinement.Sim.Forms.Rmw.ShiftAgreeN
import KrakenRefinement.Model.Forms.Rot816.SpecAll

/-!
# Stage P4 (round 4): group 2 on memory at 8 and 16 bits, every masked count

`SAgreeNB B o w` is `SAgreeN o w` (`ShiftAgreeN.lean`) with the count bound `nBound o w` replaced
by `B`: `SAgreeN o w` is `SAgreeNB (nBound o w) o w` by definition (`sagreeN_eq_B`). Stage S4
proved the rotates only up to the rotation width, because the model's rotation primitives were
wrong above it (issue I-6). With the I-6 translator fix, `sagreeB_*` prove the rotates at every
masked count (`B = 31`) from the bound-free spec lemmas of `Model/Forms/Rot816/SpecAll.lean`;
`sagreeNB_all` (`Sim/Forms/RmwShiftNAll.lean`) collects them with S4's `shl shr sar` lemmas, whose bound is already
31.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.Rmw
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

/-- `SAgreeN o w` with the count bound `B`. -/
def SAgreeNB (B : Nat) (o : SOp) (w : Width) : Prop :=
  ∀ (x : BitVec w.bits) (c6 : BitVec 6), c6.toNat < 32 → c6.toNat ≤ B →
    ∀ (f : BitVec 32) (st : StatusFlags),
    f.getLsbD 0 = st.cf → f.getLsbD 2 = st.pf → f.getLsbD 4 = st.af → f.getLsbD 6 = st.zf →
    f.getLsbD 7 = st.sf → f.getLsbD 11 = st.of →
    ∃ (res : BitVec 64) (out undef : BitVec 32),
      (∀ σ', (shiftSpecX o.digit (wsz w) (x.setWidth 64) c6 f).run σ' = .ok (res, out, undef) σ') ∧
      ∀ cf pf af zf sf of, WurBits out undef cf pf af zf sf of →
        o.KOut x c6.toNat st ⟨cf, pf, af, zf, sf, of⟩ (res.setWidth w.bits)

theorem sagreeN_eq_B (o : SOp) (w : Width) :
    SAgreeN o w = SAgreeNB (nBound o w) o w := rfl

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (narrow flags). -/
local macro "wur_simpN" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags8, pzsFlags8, shiftFlags16, pzsFlags16, cfAfOfMask,
    ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

/-- `sagree_rol8` at every masked count. -/
theorem sagreeB_rol8 : SAgreeNB 31 .rol .W8 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rol8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rol8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, Rot816.rotateLeft_one_lsbN (by decide : 2 ≤ 8), bne_comm]
  · refine ⟨_, _, _, fun σ' => rol8_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

/-- `sagree_ror8` at every masked count. -/
theorem sagreeB_ror8 : SAgreeNB 31 .ror .W8 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => ror8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => ror8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 8)]
  · refine ⟨_, _, _, fun σ' => ror8_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

/-- `sagree_rcl8` at every masked count. -/
theorem sagreeB_rcl8 : SAgreeNB 31 .rcl .W8 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcl8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcl8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rclT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rclT8,
        Rot816.rclK_one_msbN (by decide : 2 ≤ 8)]
      rw [bne_comm]
  · refine ⟨_, _, _, fun σ' => rcl8_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rclT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT8]

/-- `sagree_rcr8` at every masked count. -/
theorem sagreeB_rcr8 : SAgreeNB 31 .rcr .W8 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcr8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcr8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rcrT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rcrT8,
        Rot816.rcrK_one_penN (by decide : 2 ≤ 8)]
  · refine ⟨_, _, _, fun σ' => rcr8_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rcrT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT8]

/-- `sagree_rol16` at every masked count. -/
theorem sagreeB_rol16 : SAgreeNB 31 .rol .W16 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rol16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rol16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, Rot816.rotateLeft_one_lsbN (by decide : 2 ≤ 16), bne_comm]
  · refine ⟨_, _, _, fun σ' => rol16_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

/-- `sagree_ror16` at every masked count. -/
theorem sagreeB_ror16 : SAgreeNB 31 .ror .W16 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => ror16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => ror16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 16)]
  · refine ⟨_, _, _, fun σ' => ror16_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

/-- `sagree_rcl16` at every masked count. -/
theorem sagreeB_rcl16 : SAgreeNB 31 .rcl .W16 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcl16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcl16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rclT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rclT16,
        Rot816.rclK_one_msbN (by decide : 2 ≤ 16)]
      rw [bne_comm]
  · refine ⟨_, _, _, fun σ' => rcl16_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rclT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT16]

/-- `sagree_rcr16` at every masked count. -/
theorem sagreeB_rcr16 : SAgreeNB 31 .rcr .W16 := by
  intro x c6 _ _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcr16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcr16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rcrT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rcrT16,
        Rot816.rcrK_one_penN (by decide : 2 ≤ 16)]
  · refine ⟨_, _, _, fun σ' => rcr16_spec_ge2_all x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rcrT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT16]

end KrakenRefinement.Sim.Rmw
