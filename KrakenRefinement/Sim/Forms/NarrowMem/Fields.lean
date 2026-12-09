import KrakenRefinement.Sim.Forms.NarrowMem.Operand
import KrakenRefinement.Model.Forms.NarrowMem.Decode

/-!
# B4 `NarrowMem`: REX values, decoded register fields, and the prefix scan

* `rxv rx`: the REX value the model decodes with (0 without a REX byte); `rex_rxv` reads its W, R,
  X, B bits off the encoder's `Enc.rex` call;
* `regIdx_bit`: a 3-bit register field and the matching REX bit name the register;
* `pre_scan`: the model's prefix scan over `pre ++ rx ++ [op]`, `pre` empty or `66`;
* `decode_one`: the whole fetch and decode of a one-byte opcode with ModRM (and SIB).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Sim.NarrowMem

/-- The REX value the model decodes with. -/
def rxv : List UInt8 → BitVec 8
  | [y] => y.toBitVec
  | _ => 0#8

theorem rex_rxv {W R X B nd fb : Bool} {rx : List UInt8} (h : Enc.rex W R X B nd fb = some rx) :
    logbitp_bits 3 (rxv rx) = W ∧ logbitp_bits 2 (rxv rx) = R ∧ logbitp_bits 1 (rxv rx) = X ∧
    logbitp_bits 0 (rxv rx) = B ∧ (nd = true → rxv rx ≠ 0#8) ∧
    (rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F) := by
  cases W <;> cases R <;> cases X <;> cases B <;> cases nd <;> cases fb <;>
    simp [Enc.rex] at h <;> subst h <;> decide

theorem regIdx_bit {rex : BitVec 8} {k : BitVec 2} (r : Reg64)
    (h : logbitp_bits (BitVec.toNatInt k) rex = decide (8 ≤ Enc.regNum r)) :
    regOfIdx (reg_index (BitVec.ofNat 3 (Enc.regNum r)) rex k) = r ∧
    reg_index (BitVec.ofNat 3 (Enc.regNum r)) rex k = BitVec.ofNat 4 (Enc.regNum r) := by
  unfold reg_index; rw [h]; cases r <;> decide

theorem tail_num {L : Labels} {p : Std.Rco Int64} {c : ConstExpr} {k : Nat} {ok : Int → Bool}
    {T : List UInt8}
    (h : (([Enc.Piece.num c k ok]).mapM (pieceRes L p)).map List.flatten = some T) :
    T = Enc.leBytes (@ConstExpr.interp! L c p).toInt k ∧ ok (@ConstExpr.interp! L c p).toInt = true := by
  simp only [List.mapM_cons, List.mapM_nil, pieceRes] at h
  split at h
  · simp at h; exact ⟨h.symm, by assumption⟩
  · simp at h

theorem tail_nil {L : Labels} {p : Std.Rco Int64} {T : List UInt8}
    (h : (([] : List Enc.Piece).mapM (pieceRes L p)).map List.flatten = some T) : T = [] := by
  simpa using h

theorem cshape_split {L : Labels} {a : Int64} {P : List UInt8} {rg rm : Nat} {S : List UInt8}
    {z : Prop} {e : ConstExpr} {T bs : List UInt8} (h : CShape L a P rg rm S z e T bs) :
    (∃ t, bs = P ++ t) ∧ ∃ X, bs = X ++ T := by
  simp only [CShape] at h
  generalize (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨⟨_, rfl⟩, ⟨P ++ Enc.modrm 0 rg rm :: S, by simp⟩⟩
  · exact ⟨⟨_, rfl⟩, ⟨P ++ Enc.modrm 1 rg rm :: (S ++ Enc.leBytes v 1), by simp⟩⟩
  · exact ⟨⟨_, rfl⟩, ⟨P ++ Enc.modrm 2 rg rm :: (S ++ Enc.leBytes v 4), by simp⟩⟩

variable [SailChoice]

/-- The tail bytes of an instruction in model memory. -/
theorem bytes_tail {σ : XState} {pc : BitVec 64} {X T bs : List UInt8} (hbs : bs = X ++ T)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (k : Nat) (hk : k < T.length) :
    σ.mem[memKey (pc + BitVec.ofNat 64 X.length + BitVec.ofNat 64 k)]? =
      some ((T[k]?.getD 0).toBitVec) := by
  subst hbs
  rw [add_ofNat_add_ofNat]
  exact bytes_after hb k hk


/-- The prefix scan over `pre ++ rx ++ [op]`. -/
theorem pre_scan {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < (pre ++ rx ++ [op]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((pre ++ rx ++ [op])[j]).toBitVec)
    (hc : ∀ j ≤ (pre ++ rx ++ [op]).length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code op.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op.toBitVec) (-4)) 4 == 4#4) = false) :
    ∃ pf, (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rxv rx) σ ∧
      _get_prefixes_num pf = BitVec.ofNat 4 (pre ++ rx).length ∧
      _get_prefixes_nxt pf = op.toBitVec ∧ _get_prefixes_lck pf = 0 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  rcases hpre with rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact ⟨_, pre_none_run h hrip (by simpa using hb 0 (by simp)) hcode hnrex,
      pfOf_num _ _, pfOf_nxt _ _, pfOf_lck _ _, pfOf_adr _ _, pfOf_seg _ _, pfOf_opr _ _⟩
  · exact ⟨_, pre_rex_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa [rxv] using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hy1 hy2 hcode hnrex,
      pfOf_num _ _, pfOf_nxt _ _, pfOf_lck _ _, pfOf_adr _ _, pfOf_seg _ _, pfOf_opr _ _⟩
  · exact ⟨_, NopAlign.pre1_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex,
      pf66_num _ _, pf66_nxt _ _, pf66_lck _ _, pf66_adr _ _, pf66_seg _ _, pf66_opr _ _⟩
  · exact ⟨_, pre_66_rex_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa [rxv] using hb 1 (by simp))
      (by simpa using hb 2 (by simp)) hy1 hy2 hcode hnrex,
      pf66_num _ _, pf66_nxt _ _, pf66_lck _ _, pf66_adr _ _, pf66_seg _ _, pf66_opr _ _⟩

/-- Fetch and decode of `pre ++ rx ++ [op] ++ ModRM (++ SIB)`, `op` a one-byte opcode with ModRM:
`s` is the number of SIB bytes, `sb` the SIB value (0 without one). -/
theorem decode_one {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = pre ++ rx ++ op :: t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : (pre ++ rx ++ [op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ (pre ++ rx ++ [op]).length + 1 + s, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code op.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (op.toBitVec == 0xC5#8 || op.toBitVec == 0xC4#8) = false)
    (hevex : (op.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op.toBitVec = true) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 (pre ++ rx ++ [op]).length)]? = some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx ++ [op]).length + 1))]? = some sb))
    (L : Nat) (hL : L = (pre ++ rx ++ [op]).length + 1 + s) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf (rxv rx)
        op.toBitVec modrm sb).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  subst hL
  obtain ⟨t, rfl⟩ := hbs
  have hl : (pre ++ rx ++ [op]).length = (pre ++ rx).length + 1 := by simp; omega
  have e : pre ++ rx ++ op :: t = (pre ++ rx ++ [op]) ++ t := by simp
  simp only [e] at hb
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, hseg, hopr⟩ := pre_scan h hrip hpre hrx
    (fun j hj => by
      rw [hb j (by simp only [List.length_append] at hj ⊢; omega), List.getElem_append_left hj])
    (fun j hj => hc j (by omega)) hcode hnrex
  refine ⟨pf, ?_, hlck, hadr, hseg, hopr⟩
  rw [hl] at hm hs hc hp ⊢
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · exact fde_pre_modrm_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt hadr
      hvex hevex hmp hm hns
  · exact fde_pre_modrm_sib_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt
      hadr hvex hevex hmp hm hsb hys

omit [SailChoice] in
theorem sibOf_eq (b : Reg64) (h4 : Enc.regNum b % 8 = 4) : sibOf b = [sibIdx .W8 .rsp b] := by
  cases b <;> simp_all [sibOf, sibIdx, Enc.regNum, Enc.scaleBits] <;> rfl

/-- The operand `[b + e]` of an `AShape` in model memory, after any prefix, for the decoder
(`decode_one`) and the handlers: the ModRM byte, the SIB byte if any (`s` of them, value `sb`),
and the effective address at Kraken's `base + disp`. -/
theorem operand_bd {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat}
    {b : Reg64} {e : ConstExpr} {T bs : List UInt8} (hsh : AShape L a P rg b none e T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = false)
    {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) :
    ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg (rmB b none)).toBitVec ∧
      ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = false ∧ sb = 0#8) ∨
        (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = true ∧
          σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧
      _get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec ≠ 3#2 ∧
      (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec = 0#2 →
        _get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec ≠ 5#3) ∧
      _get_modr_m_reg (Enc.modrm md rg (rmB b none)).toBitVec = BitVec.ofNat 3 rg ∧
      bs.length = P.length + 1 + s + n + T.length ∧
      ∀ M, M = P.length + 1 + s →
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec) sb 0#3).run σ =
        .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
          (n : Int)) σ := by
  have hrb := regIdx_bit (k := 0#2) b hB
  by_cases h4 : Enc.regNum b % 8 = 4
  · have hs : AShape L a P rg b none e T bs := hsh
    simp only [AShape, rmB, rmOf, sibB, h4, ↓reduceIte, sibOf_eq b h4] at hs
    obtain ⟨hsb, hsi, hss⟩ := sibIdx_fields .W8 .rsp b
    have hix : reg_index (_get_sib_index (sibIdx .W8 .rsp b).toBitVec) rx 1#2 = 4#4 := by
      rw [hsi]; unfold reg_index; simp only [show BitVec.toNatInt 1#2 = 1 from rfl, hX]; decide
    obtain ⟨md, n, hmd, hn, hm, hs1, hmod3, hrm4, hl, hea⟩ := operand_sib h hrip hs hb hc rx
      (fun _ => by rw [hsb]; intro e; apply absurd h4; have := congrArg BitVec.toNat e
                   simp at this; omega)
      (by rw [hsb]; simpa [hrb.1] using hbase) (Or.inl ⟨hix, rfl⟩)
    refine ⟨md, 1, n, _, hmd, hn, by simpa [rmB, rmOf, h4] using hm, Or.inr ⟨rfl, ?_, hs1⟩,
      by simpa [rmB, rmOf, h4] using hmod3, fun _ => by simp [rmB, rmOf, h4, hrm4] at *,
      by simp only [rmB, rmOf, h4, ↓reduceIte]; exact (modrm_fields md rg 4 (by omega) (by decide)).2.1,
      hl, ?_⟩
    · have : (_get_modr_m_mod (Enc.modrm md rg 4).toBitVec == 3#2) = false := by simpa using hmod3
      simp [rmB, rmOf, h4, x86_decode_sib_p, hrm4, this]
    · intro M hM; subst hM
      simp only [rmB, rmOf, h4, ↓reduceIte]
      rw [hea]; simp
  · have hs : CShape L a P rg (Enc.regNum b % 8) [] (Enc.regNum b % 8 ≠ 5) e T bs := by
      simpa [AShape, rmB, rmOf, sibB, sibOf, h4] using hsh
    obtain ⟨md, n, hmd, hn, hm, hmod3, hnr, hl, hea⟩ := operand_nosib h hrip hs hb hc rx
      (by omega) h4 id (by
        rw [show BitVec.ofNat 3 (Enc.regNum b % 8) = BitVec.ofNat 3 (Enc.regNum b) by
          apply BitVec.eq_of_toNat_eq; simp, hrb.1]; exact hbase)
    have hrmf := (modrm_fields md rg (Enc.regNum b % 8) (by omega) (by omega)).2.2
    refine ⟨md, 0, n, 0#8, hmd, hn, by simpa [rmB, rmOf, h4] using hm, Or.inl ⟨rfl, ?_, rfl⟩,
      by simpa [rmB, rmOf, h4] using hmod3, by simpa [rmB, rmOf, h4] using hnr,
      by simp only [rmB, rmOf, h4, ↓reduceIte]
         exact (modrm_fields md rg _ (by omega) (by omega)).2.1,
      by simpa using hl, fun M hM => by subst hM; simpa [rmB, rmOf, h4] using hea⟩
    have : _get_modr_m_r_m (Enc.modrm md rg (Enc.regNum b % 8)).toBitVec ≠ 4#3 := by
      rw [hrmf]; intro e; apply h4; have := congrArg BitVec.toNat e; simp at this; omega
    simp [rmB, rmOf, h4, x86_decode_sib_p, this]

end KrakenRefinement.Sim.NarrowMem
