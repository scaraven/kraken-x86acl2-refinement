import KrakenRefinement.Sim.Forms.MovLoad
import KrakenRefinement.Sim.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovLoad32

/-!
# Layer (b), Stage C1 library use: 4-byte loads, `mov r32, [b + e]`

The 4-byte memory-load piece of the library, with an optional REX prefix:
* encoder: `enc_mov_load32` gives the bytes of `mov r32, [b + e]` (address size 64, no index) as a
  `MemShape` after the prefix `rex32 d b ++ [8B]`: no REX when `d` and `b` are below r8, else
  `40 | R | B`; ModRM mod = 00/01/10, SIB `0x24`-style for base `rsp`/`r12`. Every hint is covered.
* `memOperandAt`: the generic twin of the pilot's `memOperand` (`Sim/Bridge/Mov.lean`), for a
  prefix `pre` of any length and any REX value `rx`, with the decoded ModRM/SIB fields as
  hypotheses. The pilot's lemma fixes `pre = [rexRB r b, op]`; this one serves every optional-REX
  ModRM memory form (32-, 16- and 8-bit loads and stores, ALU with memory operands).
* `modrm_rm32`, `modrm_reg32`, `modrm_sib32`, `rx32_facts`: the decoded fields under `rx32 r b`
  (0 without REX, the REX byte otherwise).
* Kraken: `load32_all` (a 4-byte `MachineData.load` under `Effects.All`), `MemAgree.load4` and
  `rbAcc4_ofBytes` (the model's 4-byte read of Kraken's bytes is Kraken's value).
* `MovLoad32`, `instrSim_movLoad32`: the obligation, through the model lemmas
  `fde_modrm_run`, `fde_modrm_sib_run`, `fde_rex_modrm_run`, `fde_rex_modrm_sib_run` and
  `mov_load32_exec_run`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side -/

theorem enc_mov_load32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W32
      (.mov (.reg (.low d .W32)) (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))) = some bs) :
    n = bs.length ∧ MemShape L a (rex32 d b ++ [0x8b]) d b e bs := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp at he
  rw [rexOpt_eq] at he
  unfold MemShape sibOf rmOf
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [e1] at he
  simp only [rex32, rexOpt, Bool.or_eq_true, decide_eq_true_eq] at he ⊢
  by_cases hxy : 8 ≤ Enc.regNum d ∨ 8 ≤ Enc.regNum b <;> simp only [hxy, ↓reduceIte] at he ⊢
  · by_cases h4 : Enc.regNum b % 8 = 4
    · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
      by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 8⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, c0, c8, c32] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl
    · by_cases h5 : Enc.regNum b % 8 = 5
      · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h5, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
      · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 0 <;>
        by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h4, h5, c0, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
  · by_cases h4 : Enc.regNum b % 8 = 4
    · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
      by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, c0, c8, c32] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl
    · by_cases h5 : Enc.regNum b % 8 = 5
      · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h5, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
      · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt = 0 <;>
        by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h4, h5, c0, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl

/-! ## Decoded fields under an optional REX prefix -/

/-- The REX value the model decodes with: 0 without a REX byte, else the byte. -/
def rx32 (r b : Reg64) : BitVec 8 := if rex32 r b = [] then 0#8 else (rex32b r b).toBitVec

theorem rx32_facts (r b : Reg64) :
    logbitp_bits 3 (rx32 r b) = false ∧
    (rex32 r b = [] → rx32 r b = 0#8) ∧
    (rex32 r b = [rex32b r b] → rx32 r b = (rex32b r b).toBitVec ∧
      0x40 ≤ (rex32b r b).toBitVec.toNat ∧ (rex32b r b).toBitVec.toNat ≤ 0x4F) := by
  cases r <;> cases b <;> decide

theorem modrm_reg32 (md : Nat) (hmd : md < 3) (r b : Reg64) :
    regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
      (rx32 r b) 2#2) = r := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> decide

theorem modrm_rm32 (r b : Reg64) (h4 : Enc.regNum b % 8 ≠ 4) (md : Nat) (hmd : md < 3) :
    _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 4#3 ∧
    (Enc.regNum b % 8 ≠ 5 →
      _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 5#3) ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
      (rx32 r b) 0#2) = b := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> simp (config := {decide := true}) at h4 ⊢

theorem modrm_sib32 (r b : Reg64) (h4 : Enc.regNum b % 8 = 4) (md : Nat) (hmd : md < 3) :
    _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = 4#3 ∧
    _get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ≠ 5#3 ∧
    regOfIdx (reg_index (_get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec)
      (rx32 r b) 0#2) = b ∧
    reg_index (_get_sib_index (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec)
      (rx32 r b) 1#2 = 4#4 := by
  match md, hmd with
  | 0, _ | 1, _ | 2, _ => cases r <;> cases b <;> simp (config := {decide := true}) at h4 ⊢

/-! ## The memory operand after a prefix of any length -/

section Operand
variable [SailChoice]

/-- The bytes after a prefix `pre`, at offsets from `pc + pre.length`. -/
theorem bytes_after {σ : XState} {pc : BitVec 64} {pre l : List UInt8}
    (hb : ∀ j (hj : j < (pre ++ l).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((pre ++ l)[j]).toBitVec)
    (j : Nat) (hj : j < l.length) :
    σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + j))]? = some ((l[j]?.getD 0).toBitVec) := by
  have := hb (pre.length + j) (by simp; omega)
  rw [this, List.getElem_append_right (by omega)]
  simp [List.getElem?_eq_getElem hj]

/-- The generic `memOperand`: a `MemShape` after any prefix `pre`, decoded with REX value `rx`
(the decoded fields are hypotheses `hrm`, `hsib`), gives the effective-address fact at Kraken's
address, with the ModRM byte at `pc + pre.length`. -/
theorem memOperandAt {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {pre : List UInt8} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a pre r b e bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) {base : BitVec 64}
    (hbase : gprGet? σ.regs b = some base)
    (hrm : Enc.regNum b % 8 ≠ 4 → ∀ md < 3,
      _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 4#3 ∧
      (Enc.regNum b % 8 ≠ 5 →
        _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 5#3) ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
        rx 0#2) = b)
    (hsib : Enc.regNum b % 8 = 4 → ∀ md < 3,
      _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = 4#3 ∧
      _get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ≠ 5#3 ∧
      regOfIdx (reg_index (_get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec)
        rx 0#2) = b ∧
      reg_index (_get_sib_index (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec) rx 1#2 = 4#4) :
    ∃ md n, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 pre.length)]? =
        some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧
      _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧
      ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = pre.length + 1 + n ∧
        (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 1)).setWidth 48)
          rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ =
          .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
            (n : Int)) σ) ∨
       (Enc.regNum b % 8 = 4 ∧ bs.length = pre.length + 2 + n ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + 1))]? =
          some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧
        (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 2)).setWidth 48)
          rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
          (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ =
          .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec,
            (n : Int)) σ)) := by
  have hzero : ∀ k : Nat, base + ((0 : BitVec 64) <<< k) = base := fun k => by simp
  simp only [MemShape] at hs
  rw [int64_toBitVec]
  generalize (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = v at hs ⊢
  rcases hs with ⟨rfl, rfl, h5⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · -- mod = 00
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hm := bytes_after hb 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨0, 0, by decide, by decide, hm, by rw [modrm_mod 0 (by decide)]; decide, ?_⟩
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm', hb5, hbs, hix⟩ := hsib h4 0 (by decide)
      have h3 := bytes_after hb 1 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
      refine Or.inr ⟨h4, by simp [sibOf, h4], by rw [h4]; exact h3, ?_⟩
      rw [hrm', modrm_mod 0 (by decide), ← hzero ((_get_sib_scale
        (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec).toNat)]
      exact effaddr_sib_disp0_run _ _ _ hb5 (by rw [hbs]; exact hbase) (Or.inl ⟨hix, rfl⟩)
    · obtain ⟨hrm4, hrm5, hbs⟩ := hrm h4 0 (by decide)
      refine Or.inl ⟨h4, by simp [sibOf, h4], ?_⟩
      rw [modrm_mod 0 (by decide)]
      exact effaddr_disp0_run _ _ _ hrm4 (hrm5 h5) 0#8 (by rw [hbs]; exact hbase)
  · -- mod = 01
    have hm := bytes_after hb 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨1, 1, by decide, by decide, hm, by rw [modrm_mod 1 (by decide)]; decide, ?_⟩
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm', -, hbs, hix⟩ := hsib h4 1 (by decide)
      have h3 := bytes_after hb 1 (by simp [sibOf, h4])
      have h4' := bytes_after hb 2 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3 h4'
      refine Or.inr ⟨h4, by simp [sibOf, h4] <;> omega, by rw [h4]; exact h3, ?_⟩
      rw [hrm', modrm_mod 1 (by decide)]
      have := effaddr_sib_disp8_run h hrip (hc _ (by simp [sibOf, h4] <;> omega)) h4' _ _
        (by rw [hbs]; exact hbase) (Or.inl ⟨hix, rfl⟩)
      rw [hzero, leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
      exact this
    · obtain ⟨hrm4, -, hbs⟩ := hrm h4 1 (by decide)
      have h3 := bytes_after hb 1 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.nil_append,
        List.getElem?_cons_succ] at h3
      refine Or.inl ⟨h4, by simp [sibOf, h4] <;> omega, ?_⟩
      rw [modrm_mod 1 (by decide)]
      have := effaddr_disp8_run h hrip (hc _ (by simp [sibOf, h4] <;> omega)) h3 _ _ hrm4 0#8
        (by rw [hbs]; exact hbase)
      rw [leBytes_one, signExtend_ofInt (by decide) (by decide) hv] at this
      exact this
  · -- mod = 10
    have hm := bytes_after hb 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨2, 4, by decide, by decide, hm, by rw [modrm_mod 2 (by decide)]; decide, ?_⟩
    have hv' : (BitVec.ofInt (8 * 4) _).signExtend 64 = _ :=
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv
    by_cases h4 : Enc.regNum b % 8 = 4
    · obtain ⟨hrm', -, hbs, hix⟩ := hsib h4 2 (by decide)
      have h3 := bytes_after hb 1 (by simp [sibOf, h4])
      simp only [sibOf, h4, ↓reduceIte, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
      have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + 2) +
          BitVec.ofNat 64 k)]? = some (((Enc.leBytes v 4)[k]?.getD 0).toBitVec) := fun k hk => by
        have := bytes_after hb (k + 1 + 1) (by simp [sibOf, h4] <;> omega)
        rw [add_ofNat_add_ofNat, show pre.length + 2 + k = pre.length + (k + 1 + 1) by omega]
        simpa [sibOf, h4] using this
      have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (pre.length + 2) + BitVec.ofNat 64 k) :=
        fun k hk => by rw [add_ofNat_add_ofNat]; exact hc _ (by simp [sibOf, h4] <;> omega)
      refine Or.inr ⟨h4, by simp [sibOf, h4] <;> omega, by rw [h4]; exact h3, ?_⟩
      rw [hrm', modrm_mod 2 (by decide)]
      have := effaddr_sib_disp32_run h hrip hx _ hd _ _ (by rw [hbs]; exact hbase)
        (Or.inl ⟨hix, rfl⟩)
      rw [hzero, rbAcc_leBytes, hv'] at this
      exact this
    · obtain ⟨hrm4, -, hbs⟩ := hrm h4 2 (by decide)
      have hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + 1) +
          BitVec.ofNat 64 k)]? = some (((Enc.leBytes v 4)[k]?.getD 0).toBitVec) := fun k hk => by
        have := bytes_after hb (k + 1) (by simp [sibOf, h4] <;> omega)
        rw [add_ofNat_add_ofNat, show pre.length + 1 + k = pre.length + (k + 1) by omega]
        simpa [sibOf, h4] using this
      have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (pre.length + 1) + BitVec.ofNat 64 k) :=
        fun k hk => by rw [add_ofNat_add_ofNat]; exact hc _ (by simp [sibOf, h4] <;> omega)
      refine Or.inl ⟨h4, by simp [sibOf, h4] <;> omega, ?_⟩
      rw [modrm_mod 2 (by decide)]
      have := effaddr_disp32_run h hrip hx _ hd _ _ hrm4 0#8 (by rw [hbs]; exact hbase)
      rw [rbAcc_leBytes, hv'] at this
      exact this

end Operand

/-! ## Kraken side: 4-byte loads -/

/-- The model's 4-byte read of Kraken's bytes is Kraken's 4-byte loaded value. -/
theorem rbAcc4_ofBytes (bs : List UInt8) :
    rbAcc 4 (fun j => (bs[j]?.getD 0).toBitVec) 4 = BitVec.ofInt 32 (Int.ofBytes bs) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc 4 _ hi, int_ofBytes_eq, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat,
    testBit_ofBytes]
  simp [hi]
  rfl

/-- A Kraken 4-byte load under `Effects.All`: it hits the data memory, and the continuation gets
Kraken's little-endian value. -/
theorem load32_all {d : MachineData} {addr : BitVec 64} {ret : BitVec 32 → MachineData → Effects}
    {P : MachineState → Prop} (h : (d.load addr .W32 ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr 4 = some bs ∧
      (ret (BitVec.ofInt 32 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 4 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem MemAgree.load4 {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)} {a : BitVec 64}
    {bs : List UInt8} (h : MemAgree m xm) (hl : Mem.loadBytes m a 4 = some bs) :
    (∀ k ≤ 3, Canonical (a + BitVec.ofNat 64 k)) ∧
      ∀ k < 4, xm[memKey (a + BitVec.ofNat 64 k)]? = some ((bs[k]?.getD 0).toBitVec) := by
  obtain ⟨-, hb⟩ := loadBytes_some hl
  exact ⟨fun k hk => (h _ _ (hb k (by omega))).1, fun k hk => (h _ _ (hb k hk)).2⟩

/-! ## `mov r32, [b + e]` -/

/-- `mov r32, [b + e]`: a 4-byte load into a 32-bit register (zero-extended), address size 64,
no index register, any displacement expression `e`. -/
def MovLoad32 (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W32 (.mov (.reg (.low d .W32))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))

/-- Kraken's step of `mov d32, [b + e]` at directive `k`. -/
theorem movLoad32_instrEffect [Host] (k : Nat) (d b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.reg (.low d .W32))
        (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))) dat).All P ↔
    (dat.load (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem memShape_append {L : Labels} {a : Int64} {pre : List UInt8} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8} (h : MemShape L a pre r b e bs) : ∃ l, bs = pre ++ l := by
  simp only [MemShape] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨_, h⟩

section Sim
variable [SailChoice] {σ : XState}

/-- The last part of the model step of `[REX] 8B /r` with a memory operand: the fetch-decode
step reached `one_byte_opcode_execute` after `L` bytes with REX value `rx32 d b`. -/
theorem mov_load32_finish (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {d b : Reg64} {md : Nat} (hmd : md < 3) {L n len : Nat} (hn : n ≤ 4) (hlen : L + n = len)
    (hlen15 : len ≤ 15) (hc : ∀ j ≤ len, Canonical (pc + BitVec.ofNat 64 j)) (pn : BitVec 4)
    (sib : BitVec 8)
    (hmod3 : _get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec ≠ 3#2)
    (hfde : (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x8B#8 pn) (rx32 d b) 0x8B#8 (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec
        sib).run σ)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) (rx32 d b)
      (_get_modr_m_r_m (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec)
      (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 len) }
    := by
  rw [hfde, mov_load32_exec_run hm hrip L n hn (by omega) (fun j hj => hc j (by omega)) pn
    (rx32_facts d b).1 hmod3 hea hcea f hmem, modrm_reg32 md hmd d b, hlen]

end Sim

theorem instrSim_movLoad32 : InstrSimFor Enc.enc MovLoad32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_mov_load32 (h := hints k) hbs
  rw [movLoad32_instrEffect, krAddr_eq] at hstep
  obtain ⟨bs4, hl4, hQ, hC⟩ := load32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load4 hR.dmem hl4
  rw [← hlen] at hcw hmb
  obtain ⟨-, hno, hyes⟩ := rx32_facts d b
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperandAt hm hrip hshape hbytes hcan (rx32 d b) (hR.regs.1 b) (modrm_rm32 d b)
      (modrm_sib32 d b)
  obtain ⟨tl, htl⟩ := memShape_append hshape
  have hv : rbAcc 4 (fun j => (bs4[j]?.getD 0).toBitVec) 4 = BitVec.ofInt 32 (Int.ofBytes bs4) :=
    rbAcc4_ofBytes bs4
  have hb0 := bytes_getD hbytes 0
  have hb1 := bytes_getD hbytes 1
  have h15 : bs.length ≤ 15 := by
    rcases hcase with ⟨-, hl, -⟩ | ⟨-, hl, -, -⟩ <;> rw [hl] <;>
      rcases rex32_cases d b with hx | hx <;> simp [hx] <;> omega
  have hnoS : ∀ (sib : BitVec 8), Enc.regNum b % 8 ≠ 4 →
      x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false = false := by
    intro _ h4
    simp [x86_decode_sib_p, (modrm_rm32 d b h4 md hmd).1]
  have hyesS : Enc.regNum b % 8 = 4 →
      x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false = true := by
    intro h4
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, (modrm_sib32 d b h4 md hmd).1, this]
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := ((gprSet σ.regs d ((BitVec.ofInt 32 (Int.ofBytes bs4)).setWidth 64)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)) }) := by
    rw [← hv]
    rcases rex32_cases d b with hx | hx
    · have hpl : (rex32 d b ++ [0x8b]).length = 1 := by rw [hx]; rfl
      rw [hx] at htl
      subst htl
      have hb0' : σ.mem[memKey s.pc.toBitVec]? = some (0x8B#8) := by
        simpa using hb0 (by simp)
      rw [hpl] at hb2 hcase
      rw [hno hx] at hcase
      rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
      · refine ⟨mov_load32_finish hm hrip hmd hn hl.symm h15 hcan 0#4 0#8 hmod3 ?_
          (by rw [hno hx]; exact hea) (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)⟩
        rw [hno hx]
        exact fde_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb2 (by decide)
          (by decide) (by decide) (by decide) (by decide) (hnoS 0#8 h4)
      · refine ⟨mov_load32_finish hm hrip hmd hn hl.symm h15 hcan 0#4 _ hmod3 ?_
          (by rw [hno hx]; exact hea) (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)⟩
        rw [hno hx]
        exact fde_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb2 hb3 (by decide)
          (by decide) (by decide) (by decide) (by decide) (hyesS h4)
    · have hpl : (rex32 d b ++ [0x8b]).length = 2 := by rw [hx]; rfl
      obtain ⟨hrx, hr1, hr2⟩ := hyes hx
      rw [hx] at htl
      subst htl
      have hb0' : σ.mem[memKey s.pc.toBitVec]? = some (rex32b d b).toBitVec := by
        simpa using hb0 (by simp)
      have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some (0x8B#8) := by
        simpa using hb1 (by simp)
      rw [hpl] at hb2 hcase
      rw [hrx] at hcase
      rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
      · refine ⟨mov_load32_finish hm hrip hmd hn hl.symm h15 hcan 1#4 0#8 hmod3 ?_
          (by rw [hrx]; exact hea) (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)⟩
        rw [hrx]
        exact fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb1' hb2 hr1 hr2
          (by decide) (by decide) (by decide) (by decide) (by decide) (hnoS 0#8 h4)
      · refine ⟨mov_load32_finish hm hrip hmd hn hl.symm h15 hcan 1#4 _ hmod3 ?_
          (by rw [hrx]; exact hea) (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)⟩
        rw [hrx]
        exact fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb1' hb2 hb3 hr1
          hr2 (by decide) (by decide) (by decide) (by decide) (by decide) (hyesS h4)
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim
