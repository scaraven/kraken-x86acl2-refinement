import KrakenRefinement.Sim.Forms.NarrowMem.Enc
import KrakenRefinement.Sim.Lib.MovLoad32

/-!
# B4 `NarrowMem`: the memory operand of a `CShape`, after any prefix and before any tail

`operand_nosib` (ModRM `rm` field naming the base, no SIB byte) and `operand_sib` (SIB byte `sb`,
with or without an index) turn the bytes of a `CShape` in model memory into the
effective-address run the model handlers take (`hea` in `Model/Forms/NarrowMem/*.lean`), at
Kraken's address `base (+ idx << scale) + disp`, with the displacement's value over the whole
instruction (tail included). The decoded REX value `rx` and the base/index registers are
hypotheses, so one lemma serves every prefix string.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.NarrowMem

theorem modrm_fields (md rg rm : Nat) (_hmd : md < 4) (hrm : rm < 8) :
    _get_modr_m_mod (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 2 md ∧
    _get_modr_m_reg (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 3 rg ∧
    _get_modr_m_r_m (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 3 rm := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Enc.modrm, _get_modr_m_mod, _get_modr_m_reg, _get_modr_m_r_m, Sail.BitVec.extractLsb,
      BitVec.extractLsb, BitVec.extractLsb'] <;> omega

variable [SailChoice]

/-- No SIB byte: the ModRM byte at `pc + P.length`, the effective address after it. -/
theorem operand_nosib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg rm : Nat}
    {z : Prop} {e : ConstExpr} {T bs : List UInt8} (hs : CShape L a P rg rm [] z e T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hrm8 : rm < 8)
    (hrm4 : rm ≠ 4) (hz : z → rm ≠ 5) {base : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (BitVec.ofNat 3 rm) rx 0#2)) = some base) :
    ∃ md n, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rm).toBitVec ∧
      _get_modr_m_mod (Enc.modrm md rg rm).toBitVec ≠ 3#2 ∧
      (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec = 0#2 →
        _get_modr_m_r_m (Enc.modrm md rg rm).toBitVec ≠ 5#3) ∧
      bs.length = P.length + 1 + n + T.length ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 1)).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg rm).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec) 0#8 0#3).run σ =
        .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
          (n : Int)) σ := by
  have hb' : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((bs[j]?.getD 0).toBitVec) := fun j hj => by
    rw [List.getElem?_eq_getElem hj]; exact hb j hj
  have hr4 : BitVec.ofNat 3 rm ≠ 4#3 := by
    intro e; apply hrm4; have := congrArg BitVec.toNat e; simp at this; omega
  have hr5 : rm ≠ 5 → BitVec.ofNat 3 rm ≠ 5#3 := by
    intro h5 e; apply h5; have := congrArg BitVec.toNat e; simp at this; omega
  have hf := fun md hmd => modrm_fields md rg rm hmd hrm8
  simp only [CShape] at hs
  rw [int64_toBitVec]
  generalize (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at hs ⊢
  rcases hs with ⟨rfl, rfl, hzz⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · obtain ⟨hmd, -, hrmf⟩ := hf 0 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨0, 0, by decide, by decide, hm, by rw [hmd]; decide, fun _ => by
      rw [hrmf]; exact hr5 (hz hzz), by simp <;> omega, ?_⟩
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hmd, hrmf]
    exact effaddr_disp0_run _ _ _ hr4 (hr5 (hz hzz)) 0#8 hbase
  · obtain ⟨hmd, -, hrmf⟩ := hf 1 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨1, 1, by decide, by decide, hm, by rw [hmd]; decide, fun h => by
      rw [hmd] at h; exact absurd h (by decide), by simp <;> omega, ?_⟩
    have h3 := bytes_after hb 1 (by simp <;> omega)
    rw [show (Enc.modrm 1 rg rm :: ([] ++ (Enc.leBytes v 1 ++ T)))[1]? = (Enc.leBytes v 1)[0]? by
      simp [List.getElem?_append_left (show 0 < (Enc.leBytes v 1).length by simp)]] at h3
    rw [hmd, hrmf]
    have := effaddr_disp8_run h hrip (hc (P.length + 1) (by simp <;> omega)) h3 rx _ hr4 0#8 hbase
    rw [leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
    exact this
  · obtain ⟨hmd, -, hrmf⟩ := hf 2 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨2, 4, by decide, by decide, hm, by rw [hmd]; decide, fun h => by
      rw [hmd] at h; exact absurd h (by decide), by simp <;> omega, ?_⟩
    have hv' : (BitVec.ofInt (8 * 4) _).signExtend 64 = _ :=
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv
    have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1) +
        BitVec.ofNat 64 k)]? = some (((Enc.leBytes v 4)[k]?.getD 0).toBitVec) := fun k hk => by
      have := bytes_after hb (k + 1) (by simp; omega)
      rw [add_ofNat_add_ofNat, show P.length + 1 + k = P.length + (k + 1) by omega]
      simpa [List.getElem?_append_left (show k < (Enc.leBytes v 4).length by simp; omega)]
        using this
    have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (P.length + 1) + BitVec.ofNat 64 k) :=
      fun k hk => by rw [add_ofNat_add_ofNat]; exact hc _ (by simp; omega)
    rw [hmd, hrmf]
    have := effaddr_disp32_run h hrip hx _ hd rx _ hr4 0#8 hbase
    rw [rbAcc_leBytes, hv'] at this
    exact this

/-- A SIB byte `sb` (ModRM `rm` = 100): the ModRM and SIB bytes at `pc + P.length` and
`pc + P.length + 1`, the effective address after them. -/
theorem operand_sib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat}
    {sb : UInt8} {z : Prop} {e : ConstExpr} {T bs : List UInt8}
    (hs : CShape L a P rg 4 [sb] z e T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hz : z → _get_sib_base sb.toBitVec ≠ 5#3) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sb.toBitVec) rx 0#2)) = some base)
    (hidx : SibIndex σ.regs rx sb.toBitVec idx) :
    ∃ md n, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg 4).toBitVec ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb.toBitVec ∧
      _get_modr_m_mod (Enc.modrm md rg 4).toBitVec ≠ 3#2 ∧
      _get_modr_m_r_m (Enc.modrm md rg 4).toBitVec = 4#3 ∧
      bs.length = P.length + 2 + n + T.length ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 2)).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg 4).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg 4).toBitVec) sb.toBitVec 0#3).run σ =
        .ok (base + (idx <<< (_get_sib_scale sb.toBitVec).toNat) +
          (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ := by
  have hf := fun md hmd => modrm_fields md rg 4 hmd (by decide)
  simp only [CShape] at hs
  rw [int64_toBitVec]
  generalize (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at hs ⊢
  rcases hs with ⟨rfl, rfl, hzz⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · obtain ⟨hmd, -, hrmf⟩ := hf 0 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    have hs1 := bytes_after hb 1 (by simp <;> omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, List.cons_append,
      List.nil_append, List.getElem?_cons_succ] at hm hs1
    refine ⟨0, 0, by decide, by decide, hm, hs1, by rw [hmd]; decide, hrmf, by simp <;> omega, ?_⟩
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hmd, hrmf]
    exact effaddr_sib_disp0_run _ _ _ (hz hzz) hbase hidx
  · obtain ⟨hmd, -, hrmf⟩ := hf 1 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    have hs1 := bytes_after hb 1 (by simp <;> omega)
    have h3 := bytes_after hb 2 (by simp <;> omega)
    rw [show (Enc.modrm 1 rg 4 :: ([sb] ++ (Enc.leBytes v 1 ++ T)))[2]? = (Enc.leBytes v 1)[0]? by
      simp [List.getElem?_append_left (show 0 < (Enc.leBytes v 1).length by simp)]] at h3
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, List.cons_append,
      List.nil_append, List.getElem?_cons_succ] at hm hs1
    refine ⟨1, 1, by decide, by decide, hm, hs1, by rw [hmd]; decide, hrmf, by simp <;> omega, ?_⟩
    rw [hmd, hrmf]
    have := effaddr_sib_disp8_run h hrip (hc (P.length + 2) (by simp <;> omega)) h3 rx _ hbase hidx
    rw [leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
    exact this
  · obtain ⟨hmd, -, hrmf⟩ := hf 2 (by decide)
    have hm := bytes_after hb 0 (by simp <;> omega)
    have hs1 := bytes_after hb 1 (by simp <;> omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, List.cons_append,
      List.nil_append, List.getElem?_cons_succ] at hm hs1
    refine ⟨2, 4, by decide, by decide, hm, hs1, by rw [hmd]; decide, hrmf, by simp <;> omega, ?_⟩
    have hv' : (BitVec.ofInt (8 * 4) _).signExtend 64 = _ :=
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv
    have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 2) +
        BitVec.ofNat 64 k)]? = some (((Enc.leBytes v 4)[k]?.getD 0).toBitVec) := fun k hk => by
      have := bytes_after hb (k + 2) (by simp; omega)
      rw [add_ofNat_add_ofNat, show P.length + 2 + k = P.length + (k + 2) by omega]
      simpa [List.getElem?_append_left (show k < (Enc.leBytes v 4).length by simp; omega)]
        using this
    have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (P.length + 2) + BitVec.ofNat 64 k) :=
      fun k hk => by rw [add_ofNat_add_ofNat]; exact hc _ (by simp; omega)
    rw [hmd, hrmf]
    have := effaddr_sib_disp32_run h hrip hx _ hd rx _ hbase hidx
    rw [rbAcc_leBytes, hv'] at this
    exact this

end KrakenRefinement.Sim.NarrowMem
