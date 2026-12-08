import KrakenRefinement.Model.Forms.Vex.Move

/-!
# C-5 `vzeroupper`, model side

`VEX.128.0F.WIG 77` (`vzeroupper`, VEX.vvvv = 1111, pp = 0, L = 0). The model reads `zmm0`-`zmm15`
(in two groups of eight) and writes back each value `logand_int`-ed with `2^128 - 1`: every bit
from 128 up of registers 0 to 15 cleared, registers 16 to 31 unchanged.

`logand_int_nat` evaluates the model's `logand_int` (a `while` loop over the binary digits) on
two natural numbers as `Nat.land`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

/-! ## `logand_int` on natural numbers -/

theorem isEven_natCast (a : Nat) : isEven (a : Int) = (a % 2 == 0) := by
  have hs : get_slice_int 1 (a : Int) 0 = BitVec.ofNat 1 (a % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [get_slice_int, BitVec.extractLsb'_toNat]
  unfold isEven
  rw [hs]
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> rw [h2] <;> rfl

theorem floor2_natCast (a : Nat) : floor2 (a : Int) 2 = ((a / 2 : Nat) : Int) := by
  have h1 : Int.tdiv (a : Int) 2 = ((a / 2 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have h2 : 0 ≤ Int.tmod (a : Int) 2 := Int.tmod_nonneg _ (by omega)
  simp [floor2, h1, h2]

/-- The body of `logand_int`'s loop. -/
private abbrev landBody : Unit → Int × Int × Int × Int → Id (ForInStep (Int × Int × Int × Int)) :=
  fun _ s =>
    if (!((s.1 == 0 || s.1 == -1) && (s.2.1 == 0 || s.2.1 == -1))) = true then
      pure (ForInStep.yield (floor2 s.1 2, floor2 s.2.1 2, 2 * s.2.2.1,
        if (!isEven s.1 && !isEven s.2.1) = true then s.2.2.2 + s.2.2.1 else s.2.2.2))
    else pure (ForInStep.done s)

private theorem landLoop : ∀ n (a b : Nat), a + b ≤ n → ∀ p r : Int, ∃ p',
    Lean.Loop.forIn (m := Id) {} ((a : Int), (b : Int), p, r) landBody =
      (0, 0, p', r + p * ((a &&& b : Nat) : Int)) := by
  intro n
  induction n with
  | zero =>
    intro a b h p r
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    refine ⟨p, ?_⟩
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp [landBody]; rfl
  | succ n ih =>
    intro a b h p r
    rw [Lean.Loop.forIn_eq_of_monadTail]
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact ⟨p, by simp [landBody]; rfl⟩
    · have hc : (!(((a : Int) == 0 || (a : Int) == -1) && ((b : Int) == 0 || (b : Int) == -1))) =
          true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne]
        omega
      obtain ⟨p', hp'⟩ := ih (a / 2) (b / 2) (by omega) (2 * p)
        (if (!isEven (a : Int) && !isEven (b : Int)) = true then r + p else r)
      refine ⟨p', ?_⟩
      simp only [landBody, hc, ↓reduceIte, floor2_natCast]
      show Lean.Loop.forIn (m := Id) {} _ landBody = _
      rw [hp']
      congr 3
      simp only [isEven_natCast]
      have hab : a &&& b = (a / 2 &&& b / 2) * 2 + (a &&& b) % 2 := by
        rw [← Nat.and_div_two]; omega
      have hm : (a &&& b) % 2 = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
        split
        · exact Nat.and_mod_two_eq_one.mpr ‹_›
        · have := Nat.mod_two_eq_zero_or_one (a &&& b)
          rw [Nat.and_mod_two_eq_one] at *
          omega
      rw [hab, hm]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] <;>
          generalize ((a / 2 &&& b / 2 : Nat) : Int) = X <;>
          simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm,
            Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem logand_int_nat (a b : Nat) : logand_int a b = ((a &&& b : Nat) : Int) := by
  unfold logand_int
  simp only [Id.run, forIn]
  obtain ⟨p', h⟩ := landLoop (a + b) a b (Nat.le_refl _) 1 0
  show (do let s ← Lean.Loop.forIn (m := Id) {} _ landBody; _) = _
  rw [h]
  simp
  rfl

/-! ## Register reads and writes at 512 bits -/

theorem regs_insert_insert (m : Std.ExtDHashMap Register RegisterType) (Z Z' : RegisterType .zmms) :
    (m.insert .zmms Z).insert .zmms Z' = m.insert .zmms Z' := by
  apply Std.ExtDHashMap.ext_get?; intro k
  by_cases hk : k = .zmms
  · subst hk; simp only [get?_insert_self']
  · rw [get?_insert_ne (Ne.symm hk), get?_insert_ne (Ne.symm hk), get?_insert_ne (Ne.symm hk)]

theorem regs_insert_self {m : Std.ExtDHashMap Register RegisterType} {Z : RegisterType .zmms}
    (h : m.get? .zmms = some Z) : m.insert .zmms Z = m := by
  apply Std.ExtDHashMap.ext_get?; intro k
  by_cases hk : k = .zmms
  · subst hk; rw [get?_insert_self', h]
  · rw [get?_insert_ne (Ne.symm hk)]

variable [SailChoice]

theorem zmmi64_run (σ : XState) (Z : Vector (BitVec 512) 32) (i : BitVec 5) :
    (zmmi_size 64#7 i).run { σ with regs := σ.regs.insert .zmms Z } =
      .ok (Z[i.toNat]'(by omega)) { σ with regs := σ.regs.insert .zmms Z } := by
  have hr := readReg_run (σ := { σ with regs := σ.regs.insert .zmms Z }) (r := .zmms)
    get?_insert_self'
  simp +decide only [zmmi_size, rz512, ↓reduceIte, run_bind, hr, run_pure]
  congr 1
  rw [getElem!_int _ _ (by simp [BitVec.toNatInt]; omega)]
  congr 1

theorem write64_run (σ : XState) (Z : Vector (BitVec 512) 32) (i : BitVec 5) (n : Nat) (rt : Int) :
    (write_zmmi_size 64#7 i n { regtype := rt }).run { σ with regs := σ.regs.insert .zmms Z } =
      .ok () { σ with regs := σ.regs.insert .zmms (Z.set i.toNat (bits_of_int n 512) (by omega)) }
      := by
  have hr := readReg_run (σ := { σ with regs := σ.regs.insert .zmms Z }) (r := .zmms)
    get?_insert_self'
  simp +decide only [write_zmmi_size, wz512, ↓reduceIte, run_bind, hr]
  rw [writeReg_run]
  simp only [regs_insert_insert]
  rw [show BitVec.toNatInt i = (i.toNat : Int) by simp [BitVec.toNatInt],
    vectorUpdate_eq_set _ _ (by simp; omega)]
  simp

omit [SailChoice] in
/-- `logand_int` with `2^128 - 1` keeps the low 128 bits. -/
theorem logand128 (v : BitVec 512) :
    logand_int (BitVec.toNatInt v) ((2 ^i 128) -i 1) = (((v.setWidth 128).toNat : Nat) : Int) := by
  rw [show BitVec.toNatInt v = (v.toNat : Int) from rfl,
    show ((2 : Int) ^i 128) -i 1 = ((2 ^ 128 - 1 : Nat) : Int) from rfl, logand_int_nat,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]

theorem nat_of_int_nat (σ : XState) (n : Nat) : (nat_of_int (n : Int)).run σ = .ok n σ := by
  simp [nat_of_int]; rfl

omit [SailChoice] in
theorem bits_of_int_natCast {k : Nat} (w : BitVec k) (m : Nat) :
    bits_of_int ((w.toNat : Nat) : Int) m = Sail.BitVec.zeroExtend w m := by
  have := bits_of_int_toNatInt_setWidth w m
  rwa [show BitVec.toNatInt w = (w.toNat : Int) from rfl, Int.toNat_natCast] at this

/-! ## Dispatch and handler -/

/-- `vex_0f_execute` on `77` with VEX.vvvv = 1111, pp = 0 and L = 0: the exception check, then
`x86_vzeroupper`. -/
theorem dispatch_vzeroupper (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hv : d.vvvv = 0xF#4) (hpp : d.pp = 0#2) (hl : d.l = 0#1) :
    vex_0f_execute pm sr tr pf rex vp 0x77#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-8" [":AVX"] pm pf rex 0x77#8 modrm sib
          x86_vzeroupper pm sr tr pf rex vp 0x77#8 modrm sib) := by
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.vvvv,
    hd.pp, hd.l, hv, hpp, hl, pure_bind]

/-- Registers 0 to 15 with every bit from 128 up cleared; 16 to 31 unchanged. -/
def zeroUpperVec (Z : Vector (BitVec 512) 32) : Vector (BitVec 512) 32 :=
  Vector.ofFn fun i => if i.val < 16 then Sail.BitVec.zeroExtend ((Z[i]).setWidth 128) 512 else Z[i]

/-- `vzeroupper` (VEX.L = 0) at mod-less encoding: registers 0 to 15 cleared from bit 128 up,
`rip := pc + L`. -/
theorem vzeroupper_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 0#1) {rex modrm sib op : BitVec 8}
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vzeroupper .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp
        op modrm sib).run σ = .ok ()
      { σ with regs := (σ.regs.insert .zmms (zeroUpperVec Z)).insert .rip (pc + BitVec.ofNat 64 L) }
      := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hσ : σ = { σ with regs := σ.regs.insert .zmms Z } := by
    rw [regs_insert_self hz]
  rw [hσ]
  simp only [x86_vzeroupper, run_bind, check_instruction_length_ok L hL hc0 hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, hd.l, hl, run_pure, logand128, in_64bit_mode]
  simp only [BitVec.reduceBEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind,
    zmmi64_run, write64_run, nat_of_int_nat, bits_of_int_natCast]
  rw [write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL (Sse.log_insert_zmms h _)]
  simp only [regs_insert_insert, EStateM.Result.ok.injEq, true_and]
  refine congrArg (fun N =>
    ({ σ with regs := (σ.regs.insert .zmms N).insert .rip (pc + BitVec.ofNat 64 L) } : XState)) ?_
  apply Vector.ext
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
      i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
      i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp [zeroUpperVec]

end KrakenRefinement.Model.Vex
