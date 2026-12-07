import KrakenRefinement.Sim.Bridge.Mov

/-!
# Bridge library, part 6: a `[base + index*scale + disp]` memory operand

For `mov r64, [b + x*s + e]` and `mov [b + x*s + e], r64` at address size 64:

* encoder: `enc_mov_load_idx`, `enc_mov_store_idx` give the bytes as one of three shapes
  (`MemShapeIdx`): REX.W(R,X,B), opcode, ModRM with r/m = 100, the SIB byte `sibIdx s x b`,
  then no displacement (mod = 00, value 0, base not `rbp`/`r13`), one byte (mod = 01) or four
  (mod = 10). They also give `x ≠ rsp`: the encoder rejects `rsp` as an index (x86 has no such
  encoding). Every hint is covered.
* Kraken: `krAddrIdx_eq` puts Kraken's address in the form `base + (index <<< scale) + disp`.
* model: `memOperandIdx` turns a `MemShapeIdx` in model memory into the effective-address fact
  of `mov_load_sib_core` / `mov_store_sib_core`, at Kraken's address.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side -/

/-- REX.W with REX.R, REX.X, REX.B from `r`, `x`, `b`. -/
abbrev rexRXB (r x b : Reg64) : UInt8 :=
  rexB true (decide (8 ≤ Enc.regNum r)) (decide (8 ≤ Enc.regNum x)) (decide (8 ≤ Enc.regNum b))

/-- The SIB byte of `[b + x*s]`. -/
def sibIdx (s : Width) (x b : Reg64) : UInt8 :=
  UInt8.ofNat (Enc.scaleBits s * 64 + (Enc.regNum x % 8) * 8 + Enc.regNum b % 8)

/-- The three encodings of `[b + x*s + e]` after the prefix and opcode bytes `pre`. -/
def MemShapeIdx (L : Labels) (a : Int64) (pre : List UInt8) (r b x : Reg64) (s : Width)
    (e : ConstExpr) (bs : List UInt8) : Prop :=
  let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
  (bs = pre ++ [Enc.modrm 0 (Enc.regNum r) 4, sibIdx s x b] ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨
  (bs = pre ++ Enc.modrm 1 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨
  (bs = pre ++ Enc.modrm 2 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 4 ∧ Enc.inS 32 v)

set_option linter.unusedSimpArgs false in
theorem enc_mov_load_idx {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b x : Reg64}
    {s : Width} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))) =
        some bs) :
    x ≠ .rsp ∧ n = bs.length ∧ MemShapeIdx L a [rexRXB d x b, 0x8b] d b x s e bs := by
  by_cases hx : x = .rsp
  · subst hx
    simp [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod] at he
  refine ⟨hx, ?_⟩
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp [hx] at he
  rw [rex_eq] at he
  unfold MemShapeIdx sibIdx
  by_cases h5 : Enc.regNum b % 8 = 5
  · by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c8, c32] <;>
    first | exact Or.inl rfl | exact Or.inr rfl
  · by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c0, c8, c32] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact Or.inl rfl | exact Or.inr rfl

set_option linter.unusedSimpArgs false in
theorem enc_mov_store_idx {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {r b x : Reg64}
    {s : Width} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩) (.regOrMem (.reg (.low r .W64))))) =
        some bs) :
    x ≠ .rsp ∧ n = bs.length ∧ MemShapeIdx L a [rexRXB r x b, 0x89] r b x s e bs := by
  by_cases hx : x = .rsp
  · subst hx
    simp [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod] at he
  refine ⟨hx, ?_⟩
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp [hx] at he
  rw [rex_eq] at he
  unfold MemShapeIdx sibIdx
  by_cases h5 : Enc.regNum b % 8 = 5
  · by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c8, c32] <;>
    first | exact Or.inl rfl | exact Or.inr rfl
  · by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h5, c0, c8, c32] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact Or.inl rfl | exact Or.inr rfl

/-! ## Decoded fields -/

theorem sibIdx_fields (s : Width) (x b : Reg64) :
    _get_sib_base (sibIdx s x b).toBitVec = BitVec.ofNat 3 (Enc.regNum b) ∧
    _get_sib_index (sibIdx s x b).toBitVec = BitVec.ofNat 3 (Enc.regNum x) ∧
    (_get_sib_scale (sibIdx s x b).toBitVec).toNat = Enc.scaleBits s := by
  have hs : Enc.scaleBits s < 4 := by cases s <;> decide
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [sibIdx, _get_sib_base, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
    omega
  · apply BitVec.eq_of_toNat_eq
    simp [sibIdx, _get_sib_index, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
    omega
  · simp [sibIdx, _get_sib_scale, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
    omega

theorem modrm4_fields (md r : Nat) :
    _get_modr_m_mod (Enc.modrm md r 4).toBitVec = BitVec.ofNat 2 md ∧
    _get_modr_m_reg (Enc.modrm md r 4).toBitVec = BitVec.ofNat 3 r ∧
    _get_modr_m_r_m (Enc.modrm md r 4).toBitVec = 4#3 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Enc.modrm, _get_modr_m_mod, _get_modr_m_reg, _get_modr_m_r_m, Sail.BitVec.extractLsb,
      BitVec.extractLsb, BitVec.extractLsb'] <;> omega

theorem regIdx_b (b : Reg64) (R X : Bool) :
    regOfIdx (reg_index (BitVec.ofNat 3 (Enc.regNum b))
      (rexB true R X (decide (8 ≤ Enc.regNum b))).toBitVec 0#2) = b := by
  cases b <;> cases R <;> cases X <;> decide

theorem regIdx_x (x : Reg64) (R B : Bool) :
    reg_index (BitVec.ofNat 3 (Enc.regNum x))
      (rexB true R (decide (8 ≤ Enc.regNum x)) B).toBitVec 1#2 = BitVec.ofNat 4 (Enc.regNum x) := by
  cases x <;> cases R <;> cases B <;> decide

theorem regIdx_r (r : Reg64) (X B : Bool) :
    regOfIdx (reg_index (BitVec.ofNat 3 (Enc.regNum r))
      (rexB true (decide (8 ≤ Enc.regNum r)) X B).toBitVec 2#2) = r := by
  cases r <;> cases X <;> cases B <;> decide

theorem rexB_bounds (R X B : Bool) :
    0x48 ≤ (rexB true R X B).toBitVec.toNat ∧ (rexB true R X B).toBitVec.toNat ≤ 0x4F := by
  cases R <;> cases X <;> cases B <;> decide

theorem regIdx_x_ne (x : Reg64) (hx : x ≠ .rsp) : BitVec.ofNat 4 (Enc.regNum x) ≠ 4#4 := by
  cases x <;> first | exact absurd rfl hx | decide

/-- Kraken's address of `[b + x*s + e]` at address size 64. -/
def krAddrIdx [Labels] (regs : Reg64s) (b x : Reg64) (s : Width) (e : ConstExpr)
    (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ ⟨some (.reg b), some ⟨x, s⟩, e⟩ regs p).zeroExtend 64

theorem krAddrIdx_eq [Labels] (regs : Reg64s) (b x : Reg64) (s : Width) (e : ConstExpr)
    (p : Std.Rco Int64) :
    krAddrIdx regs b x s e p =
      regs.get64 b + (regs.get64 x <<< Enc.scaleBits s) + (e.interp p).toBitVec := by
  simp [krAddrIdx, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, BitVec.take, Width.bits]
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt,
    BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow]
  cases s <;> rfl

variable [SailChoice]

theorem memOperandIdx {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b x : Reg64}
    {s : Width} {e : ConstExpr} {bs : List UInt8}
    (hs : MemShapeIdx L a [rexRXB r x b, op] r b x s e bs) (hx : x ≠ .rsp)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs b = some base) (hidx : gprGet? σ.regs x = some idx) :
    ∃ md n, md < 3 ∧ n ≤ 4 ∧ bs.length = 4 + n ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) 4).toBitVec ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (sibIdx s x b).toBitVec ∧
      _get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48)
        (rexRXB r x b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) 4).toBitVec)
        (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec) (sibIdx s x b).toBitVec
        0#3).run σ =
        .ok (base + (idx <<< Enc.scaleBits s) +
          (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ := by
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) := fun j hj => by
    rw [List.getElem?_eq_getElem hj]; exact hb j hj
  obtain ⟨hsb, hsi, hss⟩ := sibIdx_fields s x b
  have hbase' : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base (sibIdx s x b).toBitVec)
      (rexRXB r x b).toBitVec 0#2)) = some base := by
    rw [hsb, regIdx_b]; exact hbase
  have hidx' : SibIndex σ.regs (rexRXB r x b).toBitVec (sibIdx s x b).toBitVec idx := by
    right
    rw [hsi, regIdx_x, regOfIdx_ofNat_regNum]
    exact ⟨regIdx_x_ne x hx, hidx⟩
  simp only [MemShapeIdx] at hs
  rw [int64_toBitVec]
  generalize (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at hs ⊢
  have h2 : ∀ md, ∀ t : List UInt8, bs = [rexRXB r x b, op] ++ Enc.modrm md (Enc.regNum r) 4 ::
      sibIdx s x b :: t →
      σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) 4).toBitVec ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (sibIdx s x b).toBitVec := by
    intro md t ht
    subst ht
    exact ⟨by simpa using hb' 2 (by simp), by simpa using hb' 3 (by simp)⟩
  rcases hs with ⟨rfl, rfl, h5⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · -- mod = 00
    obtain ⟨hm2, hm3⟩ := h2 0 [] rfl
    obtain ⟨hmod, -, hrm⟩ := modrm4_fields 0 (Enc.regNum r)
    refine ⟨0, 0, by decide, by decide, by simp, hm2, hm3, by rw [hmod]; decide, ?_⟩
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hmod, hrm, ← hss]
    refine effaddr_sib_disp0_run _ _ _ ?_ hbase' hidx'
    rw [hsb]; intro h; apply h5
    have := congrArg BitVec.toNat h
    simp at this; omega
  · -- mod = 01
    obtain ⟨hm2, hm3⟩ := h2 1 _ rfl
    obtain ⟨hmod, -, hrm⟩ := modrm4_fields 1 (Enc.regNum r)
    refine ⟨1, 1, by decide, by decide, by simp, hm2, hm3, by rw [hmod]; decide, ?_⟩
    have h4 := hb' 4 (by simp)
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at h4
    rw [hmod, hrm, ← hss]
    have := effaddr_sib_disp8_run h hrip (hc 4 (by simp)) h4 _ _ hbase' hidx'
    rw [leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
    exact this
  · -- mod = 10
    obtain ⟨hm2, hm3⟩ := h2 2 _ rfl
    obtain ⟨hmod, -, hrm⟩ := modrm4_fields 2 (Enc.regNum r)
    refine ⟨2, 4, by decide, by decide, by simp, hm2, hm3, by rw [hmod]; decide, ?_⟩
    have hv' : (BitVec.ofInt (8 * 4) _).signExtend 64 = _ :=
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv
    have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k)]? =
        some (((Enc.leBytes v 4)[k]?.getD 0).toBitVec) := fun k hk => by
      have := hb' (4 + k) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 4 + k = k + 4 by omega] at this
      simpa using this
    have hx4 : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k) := fun k hk => by
      rw [add_ofNat_add_ofNat]; exact hc _ (by simp; omega)
    rw [hmod, hrm, ← hss]
    have := effaddr_sib_disp32_run h hrip hx4 _ hd _ _ hbase' hidx'
    rw [rbAcc_leBytes, hv'] at this
    exact this

end KrakenRefinement.Sim
