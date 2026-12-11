import KrakenRefinement.Model.Forms.T4.BtcM

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Bt KrakenRefinement.Model.Bts KrakenRefinement.Model.T4

/-!
# Round 4 stage P2: `btc r/m, r` with a memory operand (`0F BB /r`), model side

* `rmw_btc_bb_run`: the model's `x86_btc_0f_bb` on a memory operand at operand sizes 2, 4 and 8.
  It reads the offset register at the operand width (signed), and, as issue I-110 records,
  reads and writes **one byte**, at `ea + floor(offset / 8)`, complementing its bit
  `offset mod 8`; CF := that bit, PF AF SF OF drawn (existential with the final choice state);
* `wrN_one_btc`: that one-byte store gives the same memory as the operand-size store of the
  containing word with the corresponding bit complemented, provided every byte of the word is
  present (the other bytes are written back with their old values). This is the lemma the
  simulation needs to relate the model to Kraken's `w`-byte store; the model is more permissive
  than Kraken where the word is not entirely present (I-110), which the simulation never meets
  because Kraken's step there fails.
-/

namespace KrakenRefinement.Model.P2

variable [SailChoice]

omit [SailChoice] in
theorem floor2_eight (i : Int) : floor2 i 8 = i / 8 := by
  simp only [floor2]
  have h1 := Int.tmod_add_tdiv_mul i 8
  have h3 := Int.tmod_lt_of_pos i (by decide : (0 : Int) < 8)
  have h4 := Int.lt_tmod_of_pos i (by decide : (0 : Int) < 8)
  have h7 : 0 ≤ i → 0 ≤ Int.tmod i 8 := Int.tmod_nonneg 8
  have h8 : i ≤ 0 → Int.tmod i 8 ≤ 0 := fun h => by
    have := Int.tmod_nonneg 8 (show 0 ≤ Neg.neg i by omega)
    rw [Int.neg_tmod] at this; omega
  split <;> rename_i h <;> simp at h <;> omega

omit [SailChoice] in
theorem mod_eight (i : Int) : mod i 8 = i % 8 := by
  simp only [mod, floor2_eight]; omega

omit [SailChoice] in
/-- The model now passes `wme_size` a 256-bit value (translator fix P4-b, I-7); an 8-bit
`loghead_int` value at 256 bits is its 128-bit value zero-extended. -/
theorem ofInt256_loghead8 (v : Int) :
    BitVec.ofInt 256 (loghead_int 8 v) = (BitVec.ofInt 128 (loghead_int 8 v)).setWidth 256 := by
  have h : loghead_int 8 v = v % 256 := by
    simp only [loghead_int, BitVec.toNatInt, get_slice_int]
    simp
    omega
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h0 : 0 ≤ v % 256 := Int.emod_nonneg _ (by decide)
  have h1 : v % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  omega

omit [SailChoice] in
theorem loghead8_bits (v : Int) : bits_of_int (loghead_int 8 v) 8 = bits_of_int v 8 := by
  rw [bits_of_int_eq, bits_of_int_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [loghead_int, get_slice_int, BitVec.toNatInt, BitVec.toNat_ofInt]
  simp
  omega

omit [SailChoice] in
theorem rbAcc_one (g : BitVec 8) : rbAcc 1 (fun _ => g) 1 = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc 1 _ hi, Nat.mod_eq_of_lt hi]

omit [SailChoice] in
/-- The byte the model stores for `btc [m], r`: bit `j` of the byte `r` complemented. -/
theorem btc_byte_val (r : BitVec 8) {j : Nat} (hj : j < 8) :
    (bits_of_int (loghead_int 8 (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend r 256))
      (j : Int) 1 (b_not (BitVec.toNatInt (bool_to_bits (r.getLsbD j)))))) 128).setWidth 8 =
      r ^^^ (1#8 <<< j) := by
  rw [setWidth_bits_of_int _ _ (by decide), loghead8_bits, toNatInt_zext_le r 256 (by decide)]
  exact bits_changeSlice_flip r hj rfl

theorem signed_byte_p_int_run (x : Int) (σ : XState) :
    (signed_byte_p_int 64 x).run σ = .ok (decide (-(2 ^ 63 : Int) ≤ x ∧ x < 2 ^ 63)) σ := by
  simp only [signed_byte_p_int, run_bind]
  rfl

omit [SailChoice] in
theorem toInt_sext16 (y : BitVec (8 * 2)) :
    (Sail.BitVec.signExtend (Sail.BitVec.truncate (BitVec.setWidth 64 y) 16) 64).toInt =
      y.toInt := by
  simp only [Sail.BitVec.signExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.toInt_signExtend_of_le (by decide)]
  rfl

omit [SailChoice] in
theorem toInt_sext32 (y : BitVec (8 * 4)) :
    (Sail.BitVec.signExtend (Sail.BitVec.truncate (BitVec.setWidth 64 y) 32) 64).toInt =
      y.toInt := by
  simp only [Sail.BitVec.signExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.toInt_signExtend_of_le (by decide)]
  rfl

omit [SailChoice] in
theorem toInt_set64 (y : BitVec (8 * 8)) : (BitVec.setWidth 64 y).toInt = y.toInt := by
  rw [BitVec.setWidth_eq]

set_option hygiene false in
/-- The handler after the operand-size case split. -/
local macro "btcmr_tail" : tactic => `(tactic| (
  rw [dispatch_BB]
  simp only [x86_btc_0f_bb, run_bind, hm3, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hsz, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    alignment_checking_enabled_p_run h, hsrc, hea]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_pure]
  obtain ⟨j, hj8, hjy⟩ : ∃ j : Nat, j < 8 ∧ y.toInt % 8 = (j : Int) :=
    ⟨(y.toInt % 8).toNat, by omega, by omega⟩
  have hX0 : ∀ k < 1, Canonical (BitVec.ofInt 64 (ea.toInt + y.toInt / 8) + BitVec.ofNat 64 k) := by
    intro k hk; obtain rfl : k = 0 := by omega
    simpa using hcX
  have hm0 : ∀ k < 1, σ.mem[memKey (BitVec.ofInt 64 (ea.toInt + y.toInt / 8) +
      BitVec.ofNat 64 k)]? = some ((fun _ => g) k) := by
    intro k hk; obtain rfl : k = 0 := by omega
    simpa using hmem
  simp only [toInt_sext16, toInt_sext32, toInt_set64, floor2_eight, mod_eight,
    signed_byte_p_int_run, decide_eq_true hrange, ↓reduceIte, bits_of_int_eq,
    Rep.rme_sizeN_run h hrip 1 (by decide) hX0 _ hm0 _ (seg_ok _), rbAcc_one, hjy,
    logbit_zext g j hj8 256 (by decide)]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, ↓reduceIte, run_bind, pure_bind]
  simp only [show ∀ c p a s o : BitVec 1, _update_rflagsbits_of (_update_rflagsbits_sf
    (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f c) p) a) s) o =
    btFlags f c p a s o from fun _ _ _ _ _ => rfl]
  rw [ofInt256_loghead8]
  rw [Rep.wme_sizeN_run (um_bt h hf _ _ _ _ _ _) (by rw [get?_insert_ne (by decide)]; exact hrip)
    1 (by decide) hX0 _ (seg_ok _)]
  simp only [run_bind]
  rw [write_iptr_run hcn (by rw [get?_insert_ne (by decide)]; exact h.log_register_writes)]
  rw [show ∀ v : Int, (BitVec.ofInt 128 v).setWidth (8 * 1) =
      (bits_of_int v 128).setWidth 8 from
    fun v => by rw [bits_of_int_eq], btc_byte_val g hj8]
  exact ⟨_, _, _, _, _, rfl⟩))

/-- `btc r/m, r` (`0F BB /r`) on a memory operand at operand size `sz` (2, 4 or 8), after the
two-byte decode: the bit offset `y` (the offset register at width `8 * sz`, signed) selects the
byte at `ea + floor(y / 8)` and its bit `y mod 8`; CF := that bit, PF AF SF OF drawn, and the
model writes back that one byte with the bit complemented (issue I-110: one byte, not the
operand word). The byte address must be in the signed 64-bit range (else the model stops with
`EFFECTIVE-ADDRESS-ERROR`), canonical and present. -/
theorem rmw_btc_bb_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz248 : sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {y : BitVec (8 * sz)}
    (hsrc : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok (y.setWidth 64) σ)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hrange : -(2 ^ 63 : Int) ≤ ea.toInt + y.toInt / 8 ∧ ea.toInt + y.toInt / 8 < 2 ^ 63)
    (hcX : Canonical (BitVec.ofInt 64 (ea.toInt + y.toInt / 8))) {g : BitVec 8}
    (hmem : σ.mem[memKey (BitVec.ofInt 64 (ea.toInt + y.toInt / 8))]? = some g)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ (p a s o : BitVec 1) (cs : SailChoice.src.α),
    (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex 0xBB#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (btFlags f
          (bool_to_bits (g.getLsbD (y.toInt % 8).toNat)) p a s o)).insert
          .rip (pc + BitVec.ofNat 64 (L + d))
        mem := wrN 1 σ.mem (BitVec.ofInt 64 (ea.toInt + y.toInt / 8))
          (g ^^^ (1#8 <<< (y.toInt % 8).toNat))
        choiceState := cs } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en : Sail.BitVec.zeroExtend (bits_of_int (d : Int) 3) 48 = BitVec.ofNat 48 d := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  rcases hsz248 with rfl | rfl | rfl
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (2 : Int) σ' := hsz
    replace hsrc : (rgfi_size (bits_of_int (2 : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok (y.setWidth 64) σ := hsrc
    btcmr_tail
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (4 : Int) σ' := hsz
    replace hsrc : (rgfi_size (bits_of_int (4 : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok (y.setWidth 64) σ := hsrc
    btcmr_tail
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (8 : Int) σ' := hsz
    replace hsrc : (rgfi_size (bits_of_int (8 : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok (y.setWidth 64) σ := hsrc
    btcmr_tail

omit [SailChoice] in
theorem getLsbD_one_shl {w : Nat} (t : Nat) {i : Nat} (hi : i < w) :
    (1#w <<< t).getLsbD i = decide (i = t) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases h : i = t
  · subst h; simp; omega
  · by_cases h' : i < t
    · simp [h, h']
    · simp [h, h']; omega

omit [SailChoice] in
/-- Byte `k` of an `n`-byte word with bit `j` complemented. -/
theorem wbByte_flip {n : Nat} (gs : Nat → BitVec 8) (j : Nat) {k : Nat} (hk : k < n) :
    wbByte (rbAcc n gs n ^^^ (1#(8 * n) <<< j)) k =
      if k = j / 8 then gs k ^^^ (1#8 <<< (j % 8)) else gs k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_wbByte _ _ hi, BitVec.getLsbD_xor, getLsbD_rbAcc n gs (by omega),
    getLsbD_one_shl j (by omega)]
  have e1 : (8 * k + i) / 8 = k := by omega
  have e2 : (8 * k + i) % 8 = i := by omega
  rw [e1, e2]
  split
  · rename_i hkj
    rw [BitVec.getLsbD_xor, getLsbD_one_shl _ hi]
    congr 2; apply propext; omega
  · rename_i hkj
    have : decide (8 * k + i = j) = false := by simp; omega
    rw [this, Bool.xor_false]

omit [SailChoice] in
/-- The model's one-byte `btc` store (issue I-110) gives the same memory as the operand-size store
of the whole word with bit `j` complemented, when the word's bytes are present with the values
`gs`: the other bytes are written back unchanged. -/
theorem wrN_one_btc {n : Nat} (hn : n ≤ 8) (m : Std.ExtHashMap Nat (BitVec 8)) (A : BitVec 64)
    (gs : Nat → BitVec 8) (hm : ∀ k < n, m[memKey (A + BitVec.ofNat 64 k)]? = some (gs k))
    {j : Nat} (hj : j < 8 * n) :
    wrN 1 m (A + BitVec.ofNat 64 (j / 8)) (gs (j / 8) ^^^ (1#8 <<< (j % 8))) =
      wrN n m A (rbAcc n gs n ^^^ (1#(8 * n) <<< j)) := by
  have hj8 : j / 8 < n := by omega
  have hX : ∀ v : BitVec (8 * 1), wrN 1 m (A + BitVec.ofNat 64 (j / 8)) v =
      (m.insert (memKey (A + BitVec.ofNat 64 (j / 8))) (wbByte v 0)) := by
    intro v; simp [wrN, wbMem]
  rw [hX]
  apply Std.ExtHashMap.ext_getElem?
  intro q
  by_cases hq : ∃ k < n, memKey (A + BitVec.ofNat 64 k) = q
  · obtain ⟨k, hk, rfl⟩ := hq
    rw [getElem?_wrN_self hn m A _ hk, wbByte_flip gs j hk]
    by_cases hkj : k = j / 8
    · subst hkj
      simp only [Std.ExtHashMap.getElem?_insert_self, ↓reduceIte]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_wbByte _ 0 hi, Nat.mul_zero, Nat.zero_add]
    · have hne : memKey (A + BitVec.ofNat 64 (j / 8)) ≠ memKey (A + BitVec.ofNat 64 k) :=
        fun e => hkj (memKey_add_inj A (by omega) (by omega) e).symm
      rw [mem_getElem?_insert_ne hne, hm k hk]
      simp only [hkj, ↓reduceIte]
  · have hne : memKey (A + BitVec.ofNat 64 (j / 8)) ≠ q := fun e => hq ⟨j / 8, hj8, e⟩
    rw [mem_getElem?_insert_ne hne, getElem?_wrN_of_ne n m A _
      (fun k hk e => hq ⟨k, hk, e⟩)]

end KrakenRefinement.Model.P2
