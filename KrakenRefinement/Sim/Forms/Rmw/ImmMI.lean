import KrakenRefinement.Sim.Forms.Rmw.EncMI
import KrakenRefinement.Sim.Forms.Rmw.AluMR
import KrakenRefinement.Sim.Forms.NarrowRI.Facts
import KrakenRefinement.Sim.Forms.AluImm.AluRI32

/-!
# Stage S4: the immediate of `op [m], imm`

* `enc_bop_mi`: the encoder's bytes of `op [b + ix + e], imm` as an `AShape` whose tail is the
  immediate's `isz` bytes, with `MiOk` (`EncMI`);
* `immW_eq`: Kraken's immediate is the encoder's value at the width;
* `imm_b`: the model's sign extension of the `isz`-byte immediate, truncated to the operand size,
  is that value zero-extended to 64 bits;
* `gi_dispatch_mem`, `dispatch83_mem`, `ei_size_all`, `ei_size83_all`: the opcode facts of
  `80 81 83 F6 F7` with a memory operand at every width.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

theorem sext32_64 (v : Int) (h : Enc.inS 32 v = true) :
    BitVec.ofInt 64 (BitVec.ofInt 32 v).toInt = BitVec.ofInt 64 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  simp only [Int.bmod] at *
  split <;> split <;> split <;> omega

theorem sext8_64 (v : Int) (h : Enc.inS 8 v = true) :
    BitVec.ofInt 64 (BitVec.ofInt 8 v).toInt = BitVec.ofInt 64 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  simp only [Int.bmod] at *
  split <;> split <;> split <;> omega

theorem sext8_16 (v : Int) (h : Enc.inS 8 v = true ∨ 65408 ≤ v ∧ v < 65536) :
    BitVec.ofInt 16 (BitVec.ofInt 8 v).toInt = BitVec.ofInt 16 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  simp only [Int.bmod] at *
  split <;> split <;> split <;> omega

/-- The encoder's bytes of `op [b + ix + e], imm`: an `AShape` with the immediate as its tail. -/
theorem enc_bop_mi {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ opc isz rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      AShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num b ix e
        (Enc.leBytes (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt isz) bs ∧
      MiOk o w opc isz (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt := by
  obtain ⟨hn, opc, tl, hform, hff⟩ := enc_bop_mi_ff o w b ix e c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_ashape_ix hff
  refine ⟨hok, hn, opc, ?_⟩
  rcases hform with ⟨rfl, rfl⟩ | ⟨ht, hw, rfl, rfl⟩
  · cases w <;> obtain ⟨rfl, hv⟩ := tail_num hT
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, sext32_64 _ hv⟩⟩
  · obtain ⟨rfl, hv⟩ := tail_num hT
    refine ⟨1, rx, hrex, hsh, .inr ⟨ht, hw, rfl, rfl, ?_⟩⟩
    cases w
    · exact absurd rfl hw
    · refine sext8_16 _ ?_
      simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hv
    · refine Sim.AluImm.imm8_32 _ ?_
      simpa [Width.bits, show (Width.W32 != Width.W64) = true from rfl] using hv
    · exact sext8_64 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hv)

theorem truncate_toInt64 (w : Width) (x : Int64) :
    x.toBitVec.truncate w.bits = BitVec.ofInt w.bits x.toInt := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.truncate, BitVec.toNat_setWidth, Int64.toInt,
    BitVec.toInt_eq_toNat_bmod]
  have := x.toBitVec.isLt
  simp only [Int.bmod]
  cases w <;> simp only [Width.bits] <;> split <;> omega

section Kraken
variable [Host]

theorem immW_eq {hints : Nat → Enc.enc.Hint} (k : Nat) (w : Width) (c : ConstExpr)
    {bs : List UInt8} (hlen : bs.length = Host.layout.instrSize k) :
    immW k w c = BitVec.ofInt w.bits (@ConstExpr.interp! inferInstance c
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt := by
  rw [immW, truncate_toInt64]
  simp only [nxt, ctxAt, hlen]

end Kraken

variable [SailChoice]

omit [SailChoice] in
theorem imm_b {o : BOp} {w : Width} {opc : UInt8} {isz : Nat} {v : Int} (hok : MiOk o w opc isz v) :
    bits_of_int (loghead_int (ash_left_int ((wsz w : Nat) : Int) 3)
      (BitVec.ofInt (8 * isz) v).toInt) 64 = (BitVec.ofInt w.bits v).setWidth 64 := by
  have hz : BitVec.ofInt w.bits (BitVec.ofInt (8 * isz) v).toInt = BitVec.ofInt w.bits v := by
    rcases hok with ⟨-, -, h⟩ | ⟨-, -, -, rfl, h⟩
    · exact h
    · exact h
  cases w
  · exact (bits_loghead8 _).trans (congrArg (BitVec.setWidth 64) hz)
  · exact (bits_loghead16 _).trans (congrArg (BitVec.setWidth 64) hz)
  · exact (Sim.AluImm.bits_loghead32 _).trans (congrArg (BitVec.setWidth 64) hz)
  · refine (bits_loghead64 _).trans ?_
    rw [show ((BitVec.ofInt (8 * isz) v).toInt : Int) = _ from rfl]
    simp only [Width.bits] at hz
    rw [hz, BitVec.setWidth_eq]

theorem imm_z (isz : Nat) (hisz : isz = 1 ∨ isz = 2 ∨ isz = 4) (v : Int) (σ : XState) :
    (binary_logext (ash_left_int ((isz : Nat) : Int) 3)
      (BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
        (BitVec.ofInt (8 * isz) v) 256) 32))).run σ = .ok (BitVec.ofInt (8 * isz) v).toInt σ := by
  rcases hisz with rfl | rfl | rfl
  · exact logext8 _ σ
  · exact logext16 _ σ
  · exact logext32 _ σ

theorem gi_dispatch_mem (o : BOp) (w : Width) (pf : BitVec 52) (rex modrm sib : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (giOpc o w).toBitVec modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (giOpc o w).toBitVec modrm sib := by
  cases w <;> cases o
  all_goals first
    | (rw [show (giOpc .test .W8).toBitVec = 0xF6#8 from rfl, dispatch_F6_raw,
        grp3_test _ _ _ _ _ _ _ _ hlck (by rw [hreg]; rfl)]; rfl)
    | (rw [show (giOpc .test _).toBitVec = 0xF7#8 from rfl, dispatch_F7_raw,
        grp3_test _ _ _ _ _ _ _ _ hlck (by rw [hreg]; rfl)]; rfl)
    | (rw [show (giOpc _ .W8).toBitVec = 0x80#8 from rfl, dispatch_80_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    | (rw [show (giOpc _ _).toBitVec = 0x81#8 from rfl, dispatch_81_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)

set_option maxRecDepth 4000 in
theorem dispatch83_mem (o : BOp) (pf : BitVec 52) (rex modrm sib : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (ht : o ≠ .test) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (0x83 : UInt8).toBitVec modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (0x83 : UInt8).toBitVec modrm sib := by
  rw [show (0x83 : UInt8).toBitVec = 0x83#8 from rfl, dispatch_83_raw,
    grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
  congr 1
  cases o <;> first | rfl | exact absurd rfl ht

theorem ei_size_all (o : BOp) (w : Width) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = decide (w = .W64)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (((giOpc o w).toBitVec == 0x80#8) ||
      (((giOpc o w).toBitVec == 0x82#8) || ((giOpc o w).toBitVec == 0xF6#8))) rex false pf false
        false false).run σ = .ok ((wsz w : Nat) : Int) σ ∧
    (select_operand_size .Mode_64bit (((giOpc o w).toBitVec == 0x80#8) ||
      (((giOpc o w).toBitVec == 0x82#8) || (((giOpc o w).toBitVec == 0x83#8) ||
        ((giOpc o w).toBitVec == 0xF6#8)))) rex true pf false false false).run σ =
          .ok ((fsz w : Nat) : Int) σ := by
  cases w <;> cases o <;>
    simp [select_operand_size, in_64bit_mode, hW, hopr, giOpc, Enc.opsz, wsz, fsz] <;> rfl

theorem ei_size83_all (w : Width) (hw : w ≠ .W8) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = decide (w = .W64)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (((0x83 : UInt8).toBitVec == 0x80#8) ||
      (((0x83 : UInt8).toBitVec == 0x82#8) || ((0x83 : UInt8).toBitVec == 0xF6#8))) rex false pf
        false false false).run σ = .ok ((wsz w : Nat) : Int) σ ∧
    (select_operand_size .Mode_64bit (((0x83 : UInt8).toBitVec == 0x80#8) ||
      (((0x83 : UInt8).toBitVec == 0x82#8) || (((0x83 : UInt8).toBitVec == 0x83#8) ||
        ((0x83 : UInt8).toBitVec == 0xF6#8)))) rex true pf false false false).run σ =
          .ok ((1 : Nat) : Int) σ := by
  cases w
  · exact absurd rfl hw
  all_goals constructor <;> simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz] <;> rfl

end KrakenRefinement.Sim.Rmw
