import KrakenRefinement.Sim.Forms.Rmw.ShiftAgree32

/-!
# Stage S4: group 2 on memory, the model's spec against Kraken's outcomes at 64 bits

`SAgree o .W64` for the seven group-2 operations: the register forms' spec lemmas
(`rol64_spec_one` & co., stage C2 `ShiftSpec`; `sar64_spec_one` & co., stage E3 `Spec64`) and bit
facts (`Sim/Forms/AluImm/Shift64.lean`, `Sim/Forms/Shift2/Sim64.lean`), per count class, against
`SOp.KOut`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

theorem sagree_shl64 : SAgree .shl .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shl64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shl64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨trivial, af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    simp only [status_from_result, bne_comm, Nat.sub_self, BitVec.shiftLeft_zero]
  · refine ⟨_, _, _, fun σ' => shl64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨trivial, af, x.getLsbD (64 - c6.toNat), o, fun _ => ?_,
      fun h => absurd h (by omega), ?_⟩
    · exact (shiftLeft_pred_msb _ (by omega : 1 ≤ c6.toNat) h64).symm
    · simp only [status_from_result]

theorem sagree_shr64 : SAgree .shr .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => shr64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => shr64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨rfl, af, _, _, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [status_from_result]; rfl
  · refine ⟨_, _, _, fun σ' => shr64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨rfl, af, x.getLsbD (c6.toNat - 1), o, fun _ => rfl,
      fun h => absurd h (by omega), ?_⟩
    rw [status_from_result]; rfl

theorem sagree_sar64 : SAgree .sar .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => sar64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => sar64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨trivial, af, false, fun _ => rfl, ?_⟩
    simp only [status_from_result, Nat.sub_self, BitVec.sshiftRight_zero]
  · refine ⟨_, _, _, fun σ' => sar64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨trivial, af, o, fun h => absurd h (by omega), ?_⟩
    simp only [status_from_result, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 64)]

theorem sagree_rol64 : SAgree .rol .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rol64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rol64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨trivial, _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsb, bne_comm]
  · refine ⟨_, _, _, fun σ' => rol64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨trivial, o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_ror64 : SAgree .ror .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => ror64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => ror64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨trivial, _, fun _ => rfl, ?_⟩
    simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 64)]
  · refine ⟨_, _, _, fun σ' => ror64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨trivial, o, fun h => absurd h (by omega), ?_⟩
    simp only [hfp, hfa, hfz, hfs]

theorem sagree_rcl64 : SAgree .rcl .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcl64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcl64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [Shift2.take_eq_setWidth, rclT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rclT64, rclK_one_msb]
      rw [bne_comm]
  · refine ⟨_, _, _, fun σ' => rcl64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [Shift2.take_eq_setWidth, rclT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT64]

theorem sagree_rcr64 : SAgree .rcr .W64 := by
  intro x c6 _ f st hfc hfp hfa hfz hfs hfo
  change BitVec 64 at x
  have h64 : c6.toNat < 64 := c6.isLt
  rw [show x.setWidth 64 = x from BitVec.setWidth_eq x]
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine ⟨_, _, _, fun σ' => rcr64_spec_zero x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (0#6).toNat = 0 from rfl, ↓reduceIte]
    exact ⟨by rw [hfc, hfp, hfa, hfz, hfs, hfo], BitVec.setWidth_eq x⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine ⟨_, _, _, fun σ' => rcr64_spec_one x f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show (1#6).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      BitVec.setWidth_eq]
    refine ⟨?_, _, fun _ => rfl, ?_⟩
    · simp only [Shift2.take_eq_setWidth, rcrT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, Shift2.take_eq_setWidth, rcrT64, rcrK_one_62]
  · refine ⟨_, _, _, fun σ' => rcr64_spec_ge2 x c6 h2 f σ', fun cf pf af zf sf o hW => ?_⟩
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    simp only [SOp.KOut, show c6.toNat ≠ 0 by omega, ↓reduceIte, BitVec.setWidth_eq]
    refine ⟨?_, o, fun h => absurd h (by omega), ?_⟩
    · simp only [Shift2.take_eq_setWidth, rcrT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT64]

end KrakenRefinement.Sim.Rmw
