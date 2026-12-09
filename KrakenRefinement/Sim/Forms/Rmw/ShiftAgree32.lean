import KrakenRefinement.Sim.Forms.Rmw.ShiftK
import KrakenRefinement.Sim.Forms.Shift2
import KrakenRefinement.Sim.Forms.AluImm

/-!
# Stage S4: group 2 on memory, the model's spec against Kraken's outcomes at 32 bits

`SAgree o w`: for every loaded value `x`, masked count `c6` below the width and flags `f` agreeing
with Kraken's status `st`, the model's spec `shiftSpecX o.digit (wsz w)` on `x` returns some
`(res, out, undef)`, and every status whose bits agree with `out` where `undef` is clear
(`WurBits`), together with `res` at the width, is one of Kraken's outcomes (`SOp.KOut`).
The proofs per count class (0, 1, at least 2) are those of the register forms (stage E3 `Sim32`,
stage C2 `AluImm/Shift32`) with Kraken's register successor replaced by `SOp.KOut`: the same spec
lemmas (`sar32_spec_one` & co.) and the same bit facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

/-- The model's group-2 spec and Kraken's outcomes agree for `o` at width `w`. -/
def SAgree (o : SOp) (w : Width) : Prop :=
  ∀ (x : BitVec w.bits) (c6 : BitVec 6), c6.toNat < w.bits → ∀ (f : BitVec 32) (st : StatusFlags),
    f.getLsbD 0 = st.cf → f.getLsbD 2 = st.pf → f.getLsbD 4 = st.af → f.getLsbD 6 = st.zf →
    f.getLsbD 7 = st.sf → f.getLsbD 11 = st.of →
    ∃ (res : BitVec 64) (out undef : BitVec 32),
      (∀ σ', (shiftSpecX o.digit (wsz w) (x.setWidth 64) c6 f).run σ' = .ok (res, out, undef) σ') ∧
      ∀ cf pf af zf sf of, WurBits out undef cf pf af zf sf of →
        o.KOut x c6.toNat st ⟨cf, pf, af, zf, sf, of⟩ (res.setWidth w.bits)

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (32-bit flags). -/
local macro "wur_simp32" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags32, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

theorem sagree_shl32 : SAgree .shl .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shl32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shl32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    simp only [status_from_result32, bne_comm, Nat.sub_self, BitVec.shiftLeft_zero]
  · refine ⟨_, _, _, fun σ' => shl32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, x.getLsbD (32 - c6.toNat), o, fun _ => ?_,
      fun h => absurd h (by omega), ?_⟩
    · exact (shiftLeft_pred_msb32 _ (by omega : 1 ≤ c6.toNat) h32).symm
    · simp only [status_from_result32]

theorem sagree_shr32 : SAgree .shr .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shr32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shr32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [status_from_result32]; rfl
  · refine ⟨_, _, _, fun σ' => shr32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, x.getLsbD (c6.toNat - 1), o, fun _ => rfl,
      fun h => absurd h (by omega), ?_⟩
    rw [status_from_result32]; rfl

theorem sagree_sar32 : SAgree .sar .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => sar32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => sar32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, false, fun _ => rfl, ?_⟩
    simp only [status_from_result32, Nat.sub_self, BitVec.sshiftRight_zero]
  · refine ⟨_, _, _, fun σ' => sar32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result32, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 32)]

theorem sagree_rol32 : SAgree .rol .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rol32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rol32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsb32, bne_comm]
  · refine ⟨_, _, _, fun σ' => rol32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_ror32 : SAgree .ror .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => ror32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => ror32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 32)]
  · refine ⟨_, _, _, fun σ' => ror32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨setWidth_setWidth_32 _, o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_rcl32 : SAgree .rcl .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcl32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcl32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [setWidth_setWidth_32, Shift2.take_eq_setWidth, rclT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rclT32, rclK32_one_msb]
      rw [bne_comm]
  · refine ⟨_, _, _, fun σ' => rcl32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [setWidth_setWidth_32, Shift2.take_eq_setWidth, rclT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT32]

theorem sagree_rcr32 : SAgree .rcr .W32 := by
  intro x c6 h32 f st hfc hfp hfa hfz hfs hfo
  change BitVec 32 at x
  change c6.toNat < 32 at h32
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcr32_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], setWidth_setWidth_32 x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcr32_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [setWidth_setWidth_32, Shift2.take_eq_setWidth, rcrT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rcrT32, rcrK32_one_30]
  · refine ⟨_, _, _, fun σ' => rcr32_spec_ge2 x c6 h2 h32 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [setWidth_setWidth_32, Shift2.take_eq_setWidth, rcrT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT32]

end KrakenRefinement.Sim.Rmw
