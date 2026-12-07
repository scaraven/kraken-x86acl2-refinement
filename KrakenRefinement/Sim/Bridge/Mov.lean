import KrakenRefinement.Sim.Forms.Add
import KrakenRefinement.Sim.Bridge.Mem
import KrakenRefinement.Model.Forms.MovDisp0

/-!
# Bridge library, part 5: a `[base + disp]` memory operand

For `mov r64, [b + e]` and `mov [b + e], r64` at address size 64 with no index register:

* encoder: `enc_mov_load`, `enc_mov_store` give the bytes as one of three shapes (`MemShape`):
  ModRM mod = 00 (displacement value 0, base not `rbp`/`r13`), mod = 01 with one displacement
  byte, mod = 10 with four; a SIB byte `0x24`-style (`sibOf`) follows the ModRM byte exactly when
  the base is `rsp` or `r12`. Every hint is covered.
* Kraken: `krAddr` is Kraken's address of the operand; `krAddr_eq` puts it in the form
  `base + disp`.
* model: `memOperand` turns a `MemShape` in model memory into the effective-address fact the
  model's `mov` cores (`mov_load_core`, `mov_load_sib_core`, `mov_store_core`,
  `mov_store_sib_core`) take, at Kraken's address. `modrm_mod`, `modrm_reg`, `modrm_rm`,
  `modrm_sib`, `rex_bounds` are the decoded fields.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side -/

/-- The SIB byte of `[b]` (index none, scale 1): present iff `b` is `rsp` or `r12`. -/
def sibOf (b : Reg64) : List UInt8 :=
  if Enc.regNum b % 8 = 4 then [32 + UInt8.ofNat (Enc.regNum b % 8)] else []

/-- The ModRM `rm` field for base `b`: `100` (SIB follows) for `rsp`/`r12`. -/
def rmOf (b : Reg64) : Nat := if Enc.regNum b % 8 = 4 then 4 else Enc.regNum b % 8

@[simp] theorem leBytes_length (v : Int) (n : Nat) : (Enc.leBytes v n).length = n := by
  simp [Enc.leBytes]

/-- The three encodings of `[b + e]` after the prefix and opcode bytes `pre`; `v` is the
displacement's value over the instruction's own extent. -/
def MemShape (L : Labels) (a : Int64) (pre : List UInt8) (r b : Reg64) (e : ConstExpr)
    (bs : List UInt8) : Prop :=
  let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
  (bs = pre ++ Enc.modrm 0 (Enc.regNum r) (rmOf b) :: sibOf b ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨
  (bs = pre ++ Enc.modrm 1 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 1) ∧
    Enc.inS 8 v) ∨
  (bs = pre ++ Enc.modrm 2 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 4) ∧
    Enc.inS 32 v)

set_option linter.unusedSimpArgs false in
theorem enc_mov_load {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))) = some bs) :
    n = bs.length ∧ MemShape L a [rexRB d b, 0x8b] d b e bs := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp at he
  rw [rex_eq] at he
  unfold MemShape sibOf rmOf
  by_cases h4 : Enc.regNum b % 8 = 4
  · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
    by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h4, c0, c8, c32, rexRB] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · by_cases h5 : Enc.regNum b % 8 = 5
    · by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, h5, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl
    · by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 3⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, h5, c0, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl

set_option linter.unusedSimpArgs false in
theorem enc_mov_store {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), none, e⟩) (.regOrMem (.reg (.low r .W64))))) = some bs) :
    n = bs.length ∧ MemShape L a [rexRB r b, 0x89] r b e bs := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp at he
  rw [rex_eq] at he
  unfold MemShape sibOf rmOf
  by_cases h4 : Enc.regNum b % 8 = 4
  · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
    by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt = 0 <;>
    by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
    by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 8⟩).toInt <;>
    cases hd : h.disp <;>
    simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
      Enc.dispFits] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp [h4, c0, c8, c32, rexRB] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · by_cases h5 : Enc.regNum b % 8 = 5
    · by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, h5, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl
    · by_cases c0 : (@ConstExpr.interp L e ⟨a, a + 3⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, h5, c0, c8, c32, rexRB] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl | exact Or.inr rfl

/-! ## Decoded fields -/

theorem rex_bounds (r b : Reg64) :
    0x48 ≤ (rexRB r b).toBitVec.toNat ∧ (rexRB r b).toBitVec.toNat ≤ 0x4F := by
  cases r <;> cases b <;> decide

set_option maxRecDepth 4000 in
theorem modrm_mod (md : Nat) (hmd : md < 3) (r b : Reg64) :
    _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = BitVec.ofNat 2 md := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> decide

set_option maxRecDepth 4000 in
theorem modrm_reg (md : Nat) (hmd : md < 3) (r b : Reg64) :
    regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
      (rexRB r b).toBitVec 2#2) = r := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> decide

set_option maxRecDepth 4000 in
theorem modrm_rm (md : Nat) (hmd : md < 3) (r b : Reg64) (h4 : Enc.regNum b % 8 ≠ 4) :
    _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 4#3 ∧
    (Enc.regNum b % 8 ≠ 5 →
      _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 5#3) ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
      (rexRB r b).toBitVec 0#2) = b := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> simp (config := {decide := true}) at h4 ⊢

set_option maxRecDepth 4000 in
theorem modrm_sib (md : Nat) (hmd : md < 3) (r b : Reg64) (h4 : Enc.regNum b % 8 = 4) :
    _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = 4#3 ∧
    _get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ≠ 5#3 ∧
    regOfIdx (reg_index (_get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec)
      (rexRB r b).toBitVec 0#2) = b ∧
    reg_index (_get_sib_index (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec)
      (rexRB r b).toBitVec 1#2 = 4#4 ∧
    _get_sib_scale (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec = 0#2 := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> simp (config := {decide := true}) at h4 ⊢

/-! ## Displacement values -/

theorem leBytes_one (v : Int) : ((Enc.leBytes v 1)[0]?.getD 0).toBitVec = BitVec.ofInt 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp [Enc.leBytes, BitVec.toNat_ofInt]
  omega

theorem testBit_div_mod (x k j : Nat) (hj : j < 8) :
    (x / 2 ^ (8 * k) % 256).testBit j = x.testBit (8 * k + j) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

/-- The model's `n`-byte read of the encoder's little-endian field is the value mod `2^(8n)`. -/
theorem rbAcc_leBytes (v : Int) (n : Nat) :
    rbAcc n (fun j => ((Enc.leBytes v n)[j]?.getD 0).toBitVec) n = BitVec.ofInt (8 * n) v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc n _ hi]
  have h8 : i / 8 < n := by omega
  simp only [Enc.leBytes, List.getElem?_map, List.getElem?_range h8, Option.map_some,
    Option.getD_some]
  simp only [BitVec.getLsbD, BitVec.toNat_ofInt]
  rw [show ∀ x, (UInt8.ofNat x).toBitVec.toNat = x % 256 from fun x => UInt8.toNat_ofNat']
  rw [Nat.mod_mod, testBit_div_mod _ _ _ (Nat.mod_lt _ (by decide)),
    show 8 * (i / 8) + i % 8 = i by omega, Int.natCast_pow]
  rfl

theorem signExtend_ofInt {w : Nat} (hw : 0 < w) (hw' : w ≤ 64) {v : Int} (hv : Enc.inS w v) :
    (BitVec.ofInt w v).signExtend 64 = BitVec.ofInt 64 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at hv
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hw', BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have h2 : (2 : Nat) ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw'
  have h3 : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have h4 : ((2 ^ w : Nat) : Int) ≤ ((2 ^ 64 : Nat) : Int) := by exact_mod_cast h2
  rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega),
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

theorem int64_toBitVec (x : Int64) : x.toBitVec = BitVec.ofInt 64 x.toInt := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

/-! ## Kraken side -/

/-- Kraken's address of `[b + e]` at address size 64. -/
def krAddr [Labels] (regs : Reg64s) (b : Reg64) (e : ConstExpr) (p : Std.Rco Int64) :
    BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ ⟨some (.reg b), none, e⟩ regs p).zeroExtend 64

theorem krAddr_eq [Labels] (regs : Reg64s) (b : Reg64) (e : ConstExpr) (p : Std.Rco Int64) :
    krAddr regs b e p = regs.get64 b + (e.interp p).toBitVec := by
  simp [krAddr, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, BitVec.take, Width.bits]
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]

/-! ## Model side: the effective address -/

variable [SailChoice]

/-- A `MemShape` in model memory at `pc` gives the effective-address fact of the model's `mov`
cores at `base + disp` (`disp` the displacement's value over `[a, a + bs.length)`), in the
non-SIB form (base not `rsp`/`r12`) or the SIB form. -/
theorem memOperand {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a [rexRB r b, op] r b e bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base : BitVec 64}
    (hbase : gprGet? σ.regs b = some base) :
    ∃ md n, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 2)]? =
        some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧
      _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧
      ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = 3 + n ∧
        (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 3).setWidth 48)
          (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ =
          .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
            (n : Int)) σ) ∨
       (Enc.regNum b % 8 = 4 ∧ bs.length = 4 + n ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 3)]? =
          some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧
        (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48)
          (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ =
          .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
            (n : Int)) σ)) := by
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) := fun j hj => by
    rw [List.getElem?_eq_getElem hj]; exact hb j hj
  have hzero : ∀ k : Nat, base + ((0 : BitVec 64) <<< k) = base := fun k => by
    simp
  simp only [MemShape] at hs
  rw [int64_toBitVec]
  generalize (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at hs ⊢
  rcases hs with ⟨rfl, rfl, h5⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · -- mod = 00
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hm := hb' 2 (by simp)
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨0, 0, by decide, by decide, hm, by rw [modrm_mod 0 (by decide)]; decide, ?_⟩
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm, hb5, hbs, hix, -⟩ := modrm_sib 0 (by decide) r b h4
      have h3 := hb' 3 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
      refine Or.inr ⟨h4, by simp [sibOf, h4], by rw [h4]; exact h3, ?_⟩
      rw [hrm, modrm_mod 0 (by decide), ← hzero ((_get_sib_scale
        (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec).toNat)]
      exact effaddr_sib_disp0_run _ _ _ hb5 (by rw [hbs]; exact hbase) (Or.inl ⟨hix, rfl⟩)
    · obtain ⟨hrm4, hrm5, hbs⟩ := modrm_rm 0 (by decide) r b h4
      refine Or.inl ⟨h4, by simp [sibOf, h4], ?_⟩
      rw [modrm_mod 0 (by decide)]
      exact effaddr_disp0_run _ _ _ hrm4 (hrm5 h5) 0#8 (by rw [hbs]; exact hbase)
  · -- mod = 01
    have hm := hb' 2 (by simp)
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨1, 1, by decide, by decide, hm, by rw [modrm_mod 1 (by decide)]; decide, ?_⟩
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm, -, hbs, hix, -⟩ := modrm_sib 1 (by decide) r b h4
      have h3 := hb' 3 (by simp [sibOf, h4])
      have h4' := hb' 4 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3 h4'
      refine Or.inr ⟨h4, by simp [sibOf, h4], by rw [h4]; exact h3, ?_⟩
      rw [hrm, modrm_mod 1 (by decide)]
      have := effaddr_sib_disp8_run h hrip (hc 4 (by simp [sibOf, h4])) h4' _ _
        (by rw [hbs]; exact hbase) (Or.inl ⟨hix, rfl⟩)
      rw [hzero, leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
      exact this
    · obtain ⟨hrm4, -, hbs⟩ := modrm_rm 1 (by decide) r b h4
      have h3 := hb' 3 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
      refine Or.inl ⟨h4, by simp [sibOf, h4], ?_⟩
      rw [modrm_mod 1 (by decide)]
      have := effaddr_disp8_run h hrip (hc 3 (by simp [sibOf, h4])) h3 _ _ hrm4 0#8
        (by rw [hbs]; exact hbase)
      rw [leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
      exact this
  · -- mod = 10
    have hm := hb' 2 (by simp)
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨2, 4, by decide, by decide, hm, by rw [modrm_mod 2 (by decide)]; decide, ?_⟩
    have hv' : (BitVec.ofInt (8 * 4) _).signExtend 64 = _ :=
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm, -, hbs, hix, -⟩ := modrm_sib 2 (by decide) r b h4
      have h3 := hb' 3 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
      have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k)]? =
          some (((Enc.leBytes _ 4)[k]?.getD 0).toBitVec) := fun k hk => by
        have := hb' (4 + k) (by simp [sibOf, h4]; omega)
        rw [← add_ofNat_add_ofNat, show 4 + k = k + 4 by omega] at this
        simpa [sibOf, h4] using this
      have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k) := fun k hk => by
        rw [add_ofNat_add_ofNat]; exact hc _ (by simp [sibOf, h4]; omega)
      refine Or.inr ⟨h4, by simp [sibOf, h4], by rw [h4]; exact h3, ?_⟩
      rw [hrm, modrm_mod 2 (by decide)]
      have := effaddr_sib_disp32_run h hrip hx _ hd _ _ (by rw [hbs]; exact hbase)
        (Or.inl ⟨hix, rfl⟩)
      rw [hzero, rbAcc_leBytes, hv'] at this
      exact this
    · obtain ⟨hrm4, -, hbs⟩ := modrm_rm 2 (by decide) r b h4
      have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? =
          some (((Enc.leBytes _ 4)[k]?.getD 0).toBitVec) := fun k hk => by
        have := hb' (3 + k) (by simp [sibOf, h4]; omega)
        rw [← add_ofNat_add_ofNat, show 3 + k = k + 3 by omega] at this
        simpa [sibOf, h4] using this
      have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := fun k hk => by
        rw [add_ofNat_add_ofNat]; exact hc _ (by simp [sibOf, h4]; omega)
      refine Or.inl ⟨h4, by simp [sibOf, h4], ?_⟩
      rw [modrm_mod 2 (by decide)]
      have := effaddr_disp32_run h hrip hx _ hd _ _ hrm4 0#8 (by rw [hbs]; exact hbase)
      rw [rbAcc_leBytes, hv'] at this
      exact this

end KrakenRefinement.Sim
