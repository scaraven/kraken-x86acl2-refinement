import Kraken.X64.Semantics
import KrakenRefinement.Manual.Sdm

/-!
# Stage U2: Kraken's data operations equal the SDM transcription

For every input, the data operation Kraken's semantics (`.lake/packages/Kraken/Kraken/X64/
Semantics.lean`, `AvxOperation.interp`) applies for each stage-U2 instruction equals the
transcription of the SDM's Operation section (`Manual/Sdm.lean`):

| Kraken | SDM transcription | theorem |
|---|---|---|
| `shuffleBytes` (`pshufb`, 128 bits) | `pshufb128` | `shuffleBytes_eq_pshufb128` |
| `alignBytes` (`palignr`, 128 bits) | `palignr128` | `alignBytes_eq_palignr128` |
| `blendWords` (`pblendw`, 128 bits) | `pblendw128` | `blendWords_eq_pblendw128` |
| `Sha256.rounds2`, `msg1`, `msg2` | `sha256rnds2`, `sha256msg1`, `sha256msg2` | `rounds2_eq` etc. |
| `mapLanes 32 (rotateRight (imm % 32))` (`vprord`) | `prordImm KL` | `prord_eq` |
| `mapLanes 32 (shift or 0)` (`vpsrld`) | `psrldImm KL` | `psrld_eq` |
| `ternaryLogic` (`vpternlogd`) | `pternlogd KL` | `ternaryLogic_eq_pternlogd` |

(the `vprord`, `vpsrld`, `vpternlogd` ones at every width `32 * KL`). The moves (`vmovd`, `vmovq`,
`vmovdqu32`, `vmovdqa32`) are a copy and a zero-extension on both sides. These equalities are
about the data operations alone; which bits of the register file each instruction writes is
compared on hardware (`test/hw/u2/`). The lane lemmas `getLsbD_ofLanes` (Kraken's `ofLanes`) and
`getLsbD_ofLanesM` (the transcription's) are the common step.
-/

namespace KrakenRefinement.Manual

/-! ## Lanes -/
/-- Bit `i` of Kraken's `ofLanes` fold after `n` lanes. -/
theorem getLsbD_foldl_lanes (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) (n i : Nat) :
    ((List.range n).foldl (fun acc j => acc ||| ((f j).setWidth w <<< (c * j))) 0#w).getLsbD i =
      (decide (i < w) && decide (i < c * n) && (f (i / c)).getLsbD (i % c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : i < c * n
    · have : i < c * (n + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, this]
    · by_cases h2 : i < c * (n + 1)
      · have hq : i / c = n := by
          rw [Nat.div_eq_iff hc]; rw [Nat.mul_succ] at h2; constructor <;>
            simp only [Nat.mul_comm] <;> omega
        have hr : i % c = i - c * n := by
          rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
        simp only [h1, h2, hq, hr, decide_false, decide_true, Bool.and_true, Bool.not_false]
        by_cases hw : i < w
        · simp [hw, show i - c * n < w by omega]
        · simp [hw]
      · have hge : c ≤ i - c * n := by rw [Nat.mul_succ] at h2; omega
        simp [h1, h2, BitVec.getLsbD_of_ge (f n) _ hge]

/-- Bit `i` of Kraken's `ofLanes`. -/
theorem getLsbD_ofLanes (w c : Nat) (hc : 0 < c) (hw : c * (w / c) = w) (f : Nat → BitVec c)
    (i : Nat) :
    (BitVec.ofLanes w c f).getLsbD i = (decide (i < w) && (f (i / c)).getLsbD (i % c)) := by
  rw [BitVec.ofLanes, getLsbD_foldl_lanes w c hc, hw]
  cases decide (i < w) <;> simp

/-- Bit `i` of the transcription's `ofLanesM`. -/
theorem getLsbD_ofLanesM (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (k i : Nat), (ofLanesM w k f).getLsbD i = (decide (i < w * k) && (f (i / w)).getLsbD (i % w))
  | 0, i => by simp [ofLanesM]
  | k + 1, i => by
    rw [ofLanesM, BitVec.getLsbD_cast, BitVec.getLsbD_append, getLsbD_ofLanesM w hw f k]
    by_cases h1 : i < w * k
    · have : i < w * (k + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, this]
    · by_cases h2 : i < w * (k + 1)
      · have hq : i / w = k := by
          rw [Nat.div_eq_iff hw]; rw [Nat.mul_succ] at h2; constructor <;>
            simp only [Nat.mul_comm] <;> omega
        have hr : i % w = i - w * k := by rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
        simp [h1, h2, hq, hr]
      · have hge : w ≤ i - w * k := by rw [Nat.mul_succ] at h2; omega
        simp [h1, h2, BitVec.getLsbD_of_ge (f k) _ hge]
/-- Kraken's `ofLanes` at 128 bits and 32-bit lanes, as a concatenation. -/
theorem ofLanes_128_32 (f : Nat → BitVec 32) :
    BitVec.ofLanes 128 32 f = f 3 ++ f 2 ++ f 1 ++ f 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.ofLanes, show 128 / 32 = 4 from rfl, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_cons, List.foldl_nil, List.foldl_append]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero]
  rcases (by omega : i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [hi, h, show i < 64 by omega, show i < 96 by omega]
  · simp [hi, h2, show ¬ i < 32 by omega, show i < 96 by omega, show i - 32 < 32 by omega,
      BitVec.getLsbD_of_ge (f 0) i (by omega), show i - 32 < 128 by omega]
  · simp [hi, h2, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show i - 64 < 32 by omega,
      show ¬ i - 32 < 32 by omega, show i - 32 - 32 = i - 64 by omega,
      BitVec.getLsbD_of_ge (f 0) i (by omega), BitVec.getLsbD_of_ge (f 1) (i - 32) (by omega),
      show i - 64 < 128 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show ¬ i < 96 by omega,
      show i - 96 < 32 by omega, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
      show i - 32 - 32 - 32 = i - 96 by omega,
      BitVec.getLsbD_of_ge (f 0) i (by omega), BitVec.getLsbD_of_ge (f 1) (i - 32) (by omega),
      BitVec.getLsbD_of_ge (f 2) (i - 64) (by omega), show i - 96 < 128 by omega]

/-- Kraken's `sha256msg2` operation is the SDM's. -/
theorem msg2_eq (a b : BitVec 128) : Sha256.msg2 a b = sha256msg2 a b := by
  simp only [Sha256.msg2, ofLanes_128_32, sha256msg2, BitVec.lane]
  rfl

/-- Kraken's `sha256msg1` operation is the SDM's. -/
theorem msg1_eq (a b : BitVec 128) : Sha256.msg1 a b = sha256msg1 a b := by
  simp only [Sha256.msg1, ofLanes_128_32, sha256msg1, BitVec.lane]
  rfl

/-- Kraken's `sha256rnds2` operation is the SDM's (destination CDGH, source ABEF, xmm0). -/
theorem rounds2_eq (c a w : BitVec 128) : Sha256.rounds2 c a w = sha256rnds2 c a w := by
  simp only [Sha256.rounds2, ofLanes_128_32, sha256rnds2, BitVec.lane]
  rfl

/-- Kraken's `vprord` operation is the SDM's, at every width. -/
theorem prord_eq (KL : Nat) (a : BitVec (32 * KL)) (imm : BitVec 8) :
    a.mapLanes 32 (·.rotateRight (imm.toNat % 32)) = prordImm KL a imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.mapLanes, getLsbD_ofLanes _ 32 (by decide) (by omega), prordImm,
    getLsbD_ofLanesM 32 (by decide)]
  simp only [rightRotateDwords, BitVec.lane, laneM, BitVec.getLsbD_rotateRight,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb']
  have h32 : i % 32 < 32 := Nat.mod_lt _ (by decide)
  by_cases h : i % 32 < 32 - imm.toNat % 32
  · simp [h, h32, show imm.toNat % 32 + i % 32 < 32 by omega]
  · simp [h, h32, show ¬ imm.toNat % 32 + i % 32 < 32 by omega,
      show i % 32 - (32 - imm.toNat % 32) < 32 by omega]

/-- Kraken's `vpsrld` operation is the SDM's, at every width. -/
theorem psrld_eq (KL : Nat) (a : BitVec (32 * KL)) (imm : BitVec 8) :
    a.mapLanes 32 (fun x => if imm.toNat < 32 then x >>> imm.toNat else 0#32) =
      psrldImm KL a imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.mapLanes, getLsbD_ofLanes _ 32 (by decide) (by omega), psrldImm,
    getLsbD_ofLanesM 32 (by decide)]
  by_cases h : imm.toNat < 32
  · simp [logicalRightShiftDwords1, BitVec.lane, laneM, h, show ¬ imm.toNat > 31 by omega]
  · simp [logicalRightShiftDwords1, h, show imm.toNat > 31 by omega]

/-- Kraken's `pblendw` operation is the SDM's. -/
theorem blendWords_eq_pblendw128 (a b : BitVec 128) (imm : BitVec 8) :
    a.blendWords b imm = pblendw128 a b imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.blendWords, getLsbD_ofLanes _ 16 (by decide) (by decide), pblendw128,
    getLsbD_ofLanesM 16 (by decide)]
  simp [BitVec.lane, laneM, show i / 16 % 8 = i / 16 by omega, hi]

/-- Kraken's `pshufb` operation is the SDM's (128 bits). -/
theorem shuffleBytes_eq_pshufb128 (a m : BitVec 128) : a.shuffleBytes m = pshufb128 a m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.shuffleBytes, getLsbD_ofLanes _ 8 (by decide) (by decide), pshufb128,
    getLsbD_ofLanesM 8 (by decide)]
  have hmsb : (m.lane 8 (i / 8)).msb = m.getLsbD (i / 8 * 8 + 7) := by
    simp [BitVec.lane, BitVec.msb_eq_getLsbD_last, Nat.mul_comm]
  have hidx : (m.lane 8 (i / 8)).toNat % 16 = (m.extractLsb' (i / 8 * 8) 4).toNat := by
    simp only [BitVec.lane, BitVec.extractLsb'_toNat, Nat.mul_comm]
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 8)]
  simp only [hmsb, hi, decide_true, Bool.true_and, show i / 8 / 16 = 0 by omega,
    Nat.mul_zero, Nat.zero_add, hidx]
  split <;> simp [BitVec.lane, Nat.mul_comm]

/-- Kraken's `palignr` operation is the SDM's (128 bits). -/
theorem alignBytes_eq_palignr128 (hi lo : BitVec 128) (imm : BitVec 8) :
    hi.alignBytes lo imm = palignr128 hi lo imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [BitVec.alignBytes, getLsbD_ofLanes _ 8 (by decide) (by decide), palignr128]
  simp only [hp, decide_true, Bool.true_and, show p / 8 / 16 = 0 by omega,
    show p / 8 % 16 = p / 8 by omega,
    Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.lane]
  have h8 : p % 8 < 8 := Nat.mod_lt _ (by decide)
  by_cases h1 : p / 8 + imm.toNat < 16
  · simp [h1, show imm.toNat * 8 + p < 128 by omega, show imm.toNat * 8 + p < 256 by omega, h8,
      show 8 * (p / 8 + imm.toNat) + p % 8 = imm.toNat * 8 + p by omega]
  · by_cases h2 : p / 8 + imm.toNat < 32
    · simp [h1, h2, show ¬ imm.toNat * 8 + p < 128 by omega, show imm.toNat * 8 + p < 256 by omega,
        h8, show 8 * (p / 8 + imm.toNat - 16) + p % 8 = imm.toNat * 8 + p - 128 by omega,
        show imm.toNat * 8 + p - 128 < 128 by omega, show imm.toNat * 8 + p - 128 < 256 by omega,
        BitVec.getLsbD_of_ge lo (imm.toNat * 8 + p) (by omega)]
    · simp [h1, h2, show ¬ imm.toNat * 8 + p < 256 by omega,
        show ¬ imm.toNat * 8 + p < 128 by omega]

/-- The truth-table index of bit `p`. -/
abbrev tlIdx {w : Nat} (a b c : BitVec w) (p : Nat) : Nat :=
  (a.getLsbD p).toNat * 4 + (b.getLsbD p).toNat * 2 + (c.getLsbD p).toNat

/-- One minterm of Kraken's `ternaryLogic`. -/
theorem getLsbD_pick3 {w : Nat} (a b c : BitVec w) (p k : Nat) (hk : k < 8) :
    ((if (k / 4 % 2 == 1) = true then a else ~~~a) &&& (if (k / 2 % 2 == 1) = true then b else ~~~b)
      &&& (if (k % 2 == 1) = true then c else ~~~c)).getLsbD p =
      (decide (p < w) && decide (k = tlIdx a b c p)) := by
  by_cases hp : p < w
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ha : a.getLsbD p <;> cases hb : b.getLsbD p <;> cases hc : c.getLsbD p <;>
      simp_all [tlIdx]
  · simp [hp, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hp)]

/-- Bit `p` of Kraken's `ternaryLogic` fold after `n` minterms. -/
theorem getLsbD_ternary_foldl {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (p : Nat) :
    ∀ n, n ≤ 8 → ((List.range n).foldl (fun acc k =>
      if imm.getLsbD k then
        acc ||| ((if (k / 4 % 2 == 1) = true then a else ~~~a) &&&
          (if (k / 2 % 2 == 1) = true then b else ~~~b) &&&
          (if (k % 2 == 1) = true then c else ~~~c))
      else acc) 0#w).getLsbD p =
      (decide (p < w) && decide (tlIdx a b c p < n) && imm.getLsbD (tlIdx a b c p))
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := getLsbD_ternary_foldl a b c imm p n (by omega)
    split
    · rename_i him
      rw [BitVec.getLsbD_or, ih, getLsbD_pick3 a b c p n (by omega)]
      by_cases hlt : tlIdx a b c p < n
      · simp [hlt, show tlIdx a b c p < n + 1 by omega, show n ≠ tlIdx a b c p by omega]
      · by_cases heq : n = tlIdx a b c p
        · subst heq; simp [him]
        · simp [hlt, heq, show ¬ tlIdx a b c p < n + 1 by omega]
    · rename_i him
      rw [ih]
      by_cases hlt : tlIdx a b c p < n
      · simp [hlt, show tlIdx a b c p < n + 1 by omega]
      · by_cases heq : n = tlIdx a b c p
        · subst heq; simp [him]
        · simp [hlt, show ¬ tlIdx a b c p < n + 1 by omega]

/-- Bit `p` of Kraken's `ternaryLogic`: bit `tlIdx` of the immediate. -/
theorem getLsbD_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (p : Nat) :
    (a.ternaryLogic b c imm).getLsbD p = (decide (p < w) && imm.getLsbD (tlIdx a b c p)) := by
  have h8 : tlIdx a b c p < 8 := by
    simp only [tlIdx]; cases a.getLsbD p <;> cases b.getLsbD p <;> cases c.getLsbD p <;> decide
  rw [BitVec.ternaryLogic, getLsbD_ternary_foldl a b c imm p 8 (Nat.le_refl _)]
  simp [h8]

/-- Kraken's `vpternlogd` operation is the SDM's, at every width. -/
theorem ternaryLogic_eq_pternlogd (KL : Nat) (a b c : BitVec (32 * KL)) (imm : BitVec 8) :
    a.ternaryLogic b c imm = pternlogd KL a b c imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [getLsbD_ternaryLogic, pternlogd, getLsbD_ofLanesM 32 (by decide),
    getLsbD_ofLanesM 1 (by decide)]
  have : p / 32 * 32 + p % 32 = p := by omega
  simp [hp, this, tlIdx, show p % 32 < 32 from Nat.mod_lt _ (by decide), Nat.mod_one]

end KrakenRefinement.Manual
