import KrakenRefinement.Model.Forms.Rmw.Shxd
import KrakenRefinement.Model.Forms.Bts.Exec

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.Rmw KrakenRefinement.Model.Bt
open KrakenRefinement.Model.Bts

/-!
# `btc r/m, imm8` with a memory operand (`0F BA /7`), model side

`rmw_btc_ba_run` runs the model's `x86_bt_bts_btr_btc_0f_ba` handler on a memory operand at
operand sizes 2, 4 and 8. It reads the operand, fetches the imm8 after the displacement,
writes CF from bit `imm8 mod (8 * sz)`, draws the four undefined flags (left existential
together with the final choice state), stores the operand with that bit complemented and
advances `rip`.
-/

namespace KrakenRefinement.Model.T4

variable [SailChoice]

omit [SailChoice] in
theorem zext_zext_512 {n : Nat} (r : BitVec n) (hn : n ≤ 256) :
    Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend r 256) 512 = Sail.BitVec.zeroExtend r 512 := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  have : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
  simp only [Sail.BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 256)]

omit [SailChoice] in
theorem setWidth_bits_of_int (x : Int) (n : Nat) (hn : n ≤ 128) :
    (bits_of_int x 128).setWidth n = bits_of_int x n := by
  rw [bits_of_int_eq, bits_of_int_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h : x % ((2 : Nat) ^ n : Nat) = (x % ((2 : Nat) ^ 128 : Nat)) % ((2 : Nat) ^ n : Nat) :=
    (Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hn))).symm
  rw [h]
  have : 0 ≤ x % ((2 : Nat) ^ 128 : Nat) := Int.emod_nonneg _ (by decide)
  generalize x % ((2 : Nat) ^ 128 : Nat) = y at this ⊢
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le this
  rw [← Int.natCast_emod, Int.toNat_natCast, Int.toNat_natCast]

omit [SailChoice] in
theorem toNatInt_zext_le {n : Nat} (b : BitVec n) (k : Nat) (hk : n ≤ k) :
    BitVec.toNatInt (Sail.BitVec.zeroExtend b k) = Int.ofNat b.toNat := by
  have := b.isLt
  have : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  simp [BitVec.toNatInt, Sail.BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ k)]

omit [SailChoice] in
/-- The model's stored value of `btc` (complement of bit `j` of `r`). -/
theorem btc_val {n : Nat} (r : BitVec n) (hn : n ≤ 128) {j : Nat} (hj : j < n) :
    (bits_of_int (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend r 512)) (j : Int) 1
      (b_not (BitVec.toNatInt (bool_to_bits (r.getLsbD j))))) 128).setWidth n =
      r ^^^ (1#n <<< j) := by
  rw [setWidth_bits_of_int _ _ hn, toNatInt_zext_le r 512 (by omega)]
  exact bits_changeSlice_flip r hj rfl

theorem um_bt {σ : XState} (h : UserMode64 σ) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (c p a s o : BitVec 1) (cs : SailChoice.src.α) :
    UserMode64 { σ with regs := σ.regs.insert .rflags (btFlags f c p a s o), choiceState := cs } :=
  h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
    Std.ExtDHashMap.get?_insert_self (by rw [btFlags_eq]; exact (updFlags_mask ..).symm)

set_option hygiene false in
/-- The handler after the operand-size case split. -/
local macro "btc_tail" n:num m:num : tactic => `(tactic| (
  rw [dispatch_BA7 hlck hreg]
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, hsz, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Int.reduceToNat, Rep.rme_sizeN_run h hrip _ (by decide) hcea g hmem _ (seg_ok _)]
  have hl16 : loghead_int (1 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 16 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]; simp
  have hl32 : loghead_int (2 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 32 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]; simp
  have hl64 : loghead_int (3 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 64 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]; simp
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcd,
    rme08_fetch_run h hrip _ hib, add_to_iptr_off σ pc (L + d) 1 hcd (by decide) hcn,
    check_instruction_length_ok (L + d + 1) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, hl16, hl32, hl64, run_pure, hreg, BitVec.reduceBEq, Bool.or_true,
    eq_bits_nat, Nat.reduceMul,
    show (BitVec.toNatInt 7#3 == ((5 : Nat) : Int)) = false by decide,
    show (BitVec.toNatInt 7#3 == ((6 : Nat) : Int)) = false by decide,
    show (BitVec.toNatInt 7#3 == ((7 : Nat) : Int)) = true by decide]
  simp only [check_range_run 0 64 ((ib.toNat % $m : Nat) : Int) (by omega) (by omega), run_pure,
    Int.toNat_natCast, zext_zext_512 (rbAcc $n g $n) (by decide),
    logbit_zext (rbAcc $n g $n) (ib.toNat % $m) (Nat.mod_lt _ (by decide)) 512 (by decide)]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, x86_operand_to_reg_mem, hm3,
    Bool.false_eq_true, ↓reduceIte, run_bind, pure_bind]
  simp only [show ∀ c p a s o : BitVec 1, _update_rflagsbits_of (_update_rflagsbits_sf
    (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f c) p) a) s) o =
    btFlags f c p a s o from fun _ _ _ _ _ => rfl]
  rw [alignment_checking_enabled_p_run (um_bt h hf _ _ _ _ _ _)]
  simp only [Bool.and_false, run_pure, zeroExtend128_256]
  rw [Rep.wme_sizeN_run (um_bt h hf _ _ _ _ _ _) (by rw [get?_insert_ne (by decide)]; exact hrip)
    _ (by decide) hcea _ (seg_ok _)]
  simp only [run_bind]
  rw [write_iptr_run hcn (by rw [get?_insert_ne (by decide)]; exact h.log_register_writes)]
  simp only [btc_val (rbAcc $n g $n) (by decide) (Nat.mod_lt _ (by decide) : ib.toNat % $m < 8 * $n)]
  exact ⟨_, _, _, _, _, rfl⟩))

theorem rmw_btc_ba_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0) (sz : Nat)
    (hsz248 : sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 7#3)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 1#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {ib : BitVec 8} (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + d))]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ (p a s o : BitVec 1) (cs : SailChoice.src.α),
    (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex 0xBA#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (btFlags f
          (bool_to_bits ((rbAcc sz g sz).getLsbD (ib.toNat % (8 * sz)))) p a s o)).insert
          .rip (pc + BitVec.ofNat 64 (L + d + 1))
        mem := wrN sz σ.mem ea (rbAcc sz g sz ^^^ (1#(8 * sz) <<< (ib.toNat % (8 * sz))))
        choiceState := cs } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d + 1)) := hc (L + d + 1) (Nat.le_refl _)
  have en : Sail.BitVec.zeroExtend (bits_of_int (d : Int) 3) 48 = BitVec.ofNat 48 d := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  rcases hsz248 with rfl | rfl | rfl
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (2 : Int) σ' := hsz
    btc_tail 2 16
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (4 : Int) σ' := hsz
    btc_tail 4 32
  · replace hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ'
      = .ok (8 : Int) σ' := hsz
    btc_tail 8 64

end KrakenRefinement.Model.T4
