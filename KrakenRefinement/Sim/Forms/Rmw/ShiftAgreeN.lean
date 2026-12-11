import KrakenRefinement.Sim.Forms.Rmw.ShiftAgree32
import KrakenRefinement.Sim.Forms.Rot816.Sim
import KrakenRefinement.Model.Forms.Rmw.ShiftSpecN

/-!
# Stage S4: group 2 on memory, the model's spec against Kraken's outcomes at 8 and 16 bits

`SAgreeN o w` is `SAgree o w` (`ShiftAgree32.lean`) for the narrow widths, where the masked
count (5 bits) can exceed the width: it holds for every masked count `c6 < 32` up to `nBound o w`,
which is 31 for `shl shr sar` and the rotation width for the rotates (8 or 16 for `rol`/`ror`,
9 or 17 for `rcl`/`rcr`, which rotate CF with the operand). Above that bound the model's rotation
primitives were not rotations until the round 4 stage P4 translator fix (issue I-6,
`Sim/Forms/Rot816/Excluded.lean`), so the bound is where the batch predicate restricts the rotates
to literal counts; `SAgreeNB` (`ShiftAgreeNB.lean`) lifts it.

The proofs per count class (0, 1, 2 up to below the width, the width and above for the shifts)
use the model's spec lemmas (`shl8_spec_*`/`shr8_spec_*` of stage C2, `Rot816/Spec.lean` of
stage E7, and `Rmw/ShiftSpecN.lean`) with Kraken's register successor replaced by `SOp.KOut`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.Rmw
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

/-- The largest masked count admitted for `o` at a narrow width. -/
def nBound : SOp → Width → Nat
  | .rol, w => w.bits
  | .ror, w => w.bits
  | .rcl, w => w.bits + 1
  | .rcr, w => w.bits + 1
  | _, _ => 31

theorem sw64 {n : Nat} (x : BitVec n) (h : n ≤ 64) : (x.setWidth 64).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show i < 64 by omega, hi]

theorem shiftLeft_pred_msbN {w : Nat} (a : BitVec w) {n : Nat} (h1 : 1 ≤ n) (hw : n < w) :
    (a <<< (n - 1)).msb = a.getLsbD (w - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show w - 1 - (n - 1) = w - n by omega]
  simp; omega

theorem sshiftRight_lsb_big {w : Nat} (a : BitVec w) (m : Nat) (hm : w - 1 ≤ m) :
    (a.sshiftRight m).getLsbD 0 = a.msb := by
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · simp only [Nat.add_zero, show ¬ w ≤ 0 by omega, decide_false, Bool.not_false, Bool.true_and]
    split
    · congr 1; omega
    · rfl

variable [SailChoice]

/-- The model's group-2 spec and Kraken's outcomes agree for `o` at a narrow width `w`, for every
masked count up to `nBound o w`. -/
def SAgreeN (o : SOp) (w : Width) : Prop :=
  ∀ (x : BitVec w.bits) (c6 : BitVec 6), c6.toNat < 32 → c6.toNat ≤ nBound o w →
    ∀ (f : BitVec 32) (st : StatusFlags),
    f.getLsbD 0 = st.cf → f.getLsbD 2 = st.pf → f.getLsbD 4 = st.af → f.getLsbD 6 = st.zf →
    f.getLsbD 7 = st.sf → f.getLsbD 11 = st.of →
    ∃ (res : BitVec 64) (out undef : BitVec 32),
      (∀ σ', (shiftSpecX o.digit (wsz w) (x.setWidth 64) c6 f).run σ' = .ok (res, out, undef) σ') ∧
      ∀ cf pf af zf sf of, WurBits out undef cf pf af zf sf of →
        o.KOut x c6.toNat st ⟨cf, pf, af, zf, sf, of⟩ (res.setWidth w.bits)

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (narrow flags). -/
local macro "wur_simpN" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags8, pzsFlags8, shiftFlags16, pzsFlags16, cfAfOfMask,
    ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

/-! ## 8 bits -/

theorem sagree_shl8 : SAgreeN .shl .W8 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => by change (shiftSpecX 4 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 4 (by omega)]; exact shl8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => by change (shiftSpecX 4 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 4 (by omega)]; exact shl8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    simp only [AluImm.status_from_result8, bne_comm, Nat.sub_self, BitVec.shiftLeft_zero]
  · refine ⟨_, _, _, fun σ' => by change (shiftSpecX 4 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 4 (by omega)]; exact shl8_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, x.getLsbD (8 - c6.toNat), o, fun _ => ?_,
      fun h => absurd h (by omega), ?_⟩
    · exact (shiftLeft_pred_msbN _ (by omega : 1 ≤ c6.toNat) hm).symm
    · simp only [AluImm.status_from_result8]
  · refine ⟨_, _, _, fun σ' => by change (shiftSpecX 4 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 4 (by omega)]; exact shl8_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, cf, o, fun h => absurd h (by change ¬ c6.toNat < 8; omega),
      fun h => absurd h (by omega), ?_⟩
    simp only [AluImm.status_from_result8]

theorem sagree_shr8 : SAgreeN .shr .W8 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => by change (shiftSpecX 5 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 5 (by omega)]; exact shr8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => by change (shiftSpecX 5 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 5 (by omega)]; exact shr8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [AluImm.status_from_result8]; rfl
  · refine ⟨_, _, _, fun σ' => by change (shiftSpecX 5 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 5 (by omega)]; exact shr8_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, x.getLsbD (c6.toNat - 1), o, fun _ => rfl,
      fun h => absurd h (by omega), ?_⟩
    rw [AluImm.status_from_result8]; rfl
  · refine ⟨_, _, _, fun σ' => by change (shiftSpecX 5 1 _ _ _).run σ' = _; rw [shiftSpecX_eq 5 (by omega)]; exact shr8_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, cf, o, fun h => absurd h (by change ¬ c6.toNat < 8; omega),
      fun h => absurd h (by omega), ?_⟩
    rw [AluImm.status_from_result8]; rfl

theorem sagree_sar8 : SAgreeN .sar .W8 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => sar8_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => sar8_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, false, fun _ => rfl, ?_⟩
    simp only [AluImm.status_from_result8, Nat.sub_self, BitVec.sshiftRight_zero]
  · refine ⟨_, _, _, fun σ' => sar8_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, o, fun h => absurd h (by omega), ?_⟩
    simp only [AluImm.status_from_result8, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 8)]
  · refine ⟨_, _, _, fun σ' => sar8_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, o, fun h => absurd h (by omega), ?_⟩
    simp only [AluImm.status_from_result8, sshiftRight_lsb_big _ _ (by omega : 8 - 1 ≤ c6.toNat - 1)]

theorem sagree_rol8 : SAgreeN .rol .W8 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  change c6.toNat ≤ 8 at hb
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
  · refine ⟨_, _, _, fun σ' => rol8_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_ror8 : SAgreeN .ror .W8 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  change c6.toNat ≤ 8 at hb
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
  · refine ⟨_, _, _, fun σ' => ror8_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_rcl8 : SAgreeN .rcl .W8 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  change c6.toNat ≤ 8 + 1 at hb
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
  · refine ⟨_, _, _, fun σ' => rcl8_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rclT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT8]

theorem sagree_rcr8 : SAgreeN .rcr .W8 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 8 at x
  change c6.toNat ≤ 8 + 1 at hb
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
  · refine ⟨_, _, _, fun σ' => rcr8_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 8 ≤ 64), Shift2.take_eq_setWidth, rcrT8, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT8]

/-! ## 16 bits -/

theorem sagree_shl16 : SAgreeN .shl .W16 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shl16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shl16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    simp only [Narrow.status_from_result16, bne_comm, Nat.sub_self, BitVec.shiftLeft_zero]
  · refine ⟨_, _, _, fun σ' => shl16_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, x.getLsbD (16 - c6.toNat), o, fun _ => ?_,
      fun h => absurd h (by omega), ?_⟩
    · exact (shiftLeft_pred_msbN _ (by omega : 1 ≤ c6.toNat) hm).symm
    · simp only [Narrow.status_from_result16]
  · refine ⟨_, _, _, fun σ' => shl16_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, cf, o, fun h => absurd h (by change ¬ c6.toNat < 16; omega),
      fun h => absurd h (by omega), ?_⟩
    simp only [Narrow.status_from_result16]

theorem sagree_shr16 : SAgreeN .shr .W16 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shr16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shr16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [Narrow.status_from_result16]; rfl
  · refine ⟨_, _, _, fun σ' => shr16_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, x.getLsbD (c6.toNat - 1), o, fun _ => rfl,
      fun h => absurd h (by omega), ?_⟩
    rw [Narrow.status_from_result16]; rfl
  · refine ⟨_, _, _, fun σ' => shr16_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, cf, o, fun h => absurd h (by change ¬ c6.toNat < 16; omega),
      fun h => absurd h (by omega), ?_⟩
    rw [Narrow.status_from_result16]; rfl

theorem sagree_sar16 : SAgreeN .sar .W16 := by
  intro x c6 h32 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hm⟩ | hbig
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => sar16_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], sw64 x (by decide)⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => sar16_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, false, fun _ => rfl, ?_⟩
    simp only [Narrow.status_from_result16, Nat.sub_self, BitVec.sshiftRight_zero]
  · refine ⟨_, _, _, fun σ' => sar16_spec_mid x c6 h2 hm f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, o, fun h => absurd h (by omega), ?_⟩
    simp only [Narrow.status_from_result16, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 16)]
  · refine ⟨_, _, _, fun σ' => sar16_spec_big x c6 hbig f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), af, o, fun h => absurd h (by omega), ?_⟩
    simp only [Narrow.status_from_result16, sshiftRight_lsb_big _ _ (by omega : 16 - 1 ≤ c6.toNat - 1)]

theorem sagree_rol16 : SAgreeN .rol .W16 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  change c6.toNat ≤ 16 at hb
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
  · refine ⟨_, _, _, fun σ' => rol16_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_ror16 : SAgreeN .ror .W16 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  change c6.toNat ≤ 16 at hb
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
  · refine ⟨_, _, _, fun σ' => ror16_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨sw64 _ (by decide), o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_rcl16 : SAgreeN .rcl .W16 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  change c6.toNat ≤ 16 + 1 at hb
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
  · refine ⟨_, _, _, fun σ' => rcl16_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rclT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT16]

theorem sagree_rcr16 : SAgreeN .rcr .W16 := by
  intro x c6 _ hb f st hfc hfp hfa hfz hfs hfo
  change BitVec 16 at x
  change c6.toNat ≤ 16 + 1 at hb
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
  · refine ⟨_, _, _, fun σ' => rcr16_spec_ge2 x c6 h2 hb f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [sw64 _ (by decide : 16 ≤ 64), Shift2.take_eq_setWidth, rcrT16, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT16]

end KrakenRefinement.Sim.Rmw
