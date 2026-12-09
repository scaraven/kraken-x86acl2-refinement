import KrakenRefinement.Sim.Forms.Rmw.Spec
import KrakenRefinement.Sim.Forms.Rmw.FinishSt
import KrakenRefinement.Sim.Forms.Narrow.Unary
import KrakenRefinement.Model.Forms.Rmw.Unary

/-!
# Stage S4: `inc dec neg not` with a memory operand: Kraken side, encoder, spec at every width

Stage E8's `UOp` (`Sim/Forms/Narrow/UnaryK.lean`) at every width and with a memory operand:
* `uop_mem_all`, `uop_mem_intro`: Kraken's step of `u [m]` loads `w.bytes` bytes at
  `A = kA k regs b ix e`, sets the status `u.kst x st` (`not`: unchanged) and stores `u.res x`
  at the same `A`;
* `enc_uop_mem`: the encoder emits `FE`/`FF /0|/1`, `F6`/`F7 /2|/3` with the memory ModRM;
* `uOpc_facts_all`, `select_size_uall`: the opcode facts and operand size at every width;
* `arith_spec_all`: E8's `arith_spec` (`add`/`sub` spec, flags in `stUpd` form) at every width,
  from the register forms' size-4/8 runs at W32/W64; `inc_kst_all`, `dec_kst_all`,
  `neg_kst_all`, `neg_cf_all`: E8's `inc_kst` & co. at every width (the same proofs).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.AluReg
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-! ## Kraken -/

section Kraken
variable [Host]

/-- Kraken's continuation of `u [A]` after loading `x`: status, store at the same `A`, next
directive. -/
def memNextU {w : Width} (k : Nat) (u : UOp) (A : BitVec 64) (x : BitVec w.bits)
    (d : MachineData) : Effects :=
  { d with status := u.kst x d.status }.store A (w := w) (u.res x) fun d' => .done ⟨d', nxt k⟩

theorem uop_mem_all (k : Nat) {w : Width} (u : UOp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (u.mk (.mem ⟨some (.reg b), ix, e⟩))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      (memNextU k u (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs)) dat).All P := by
  cases u
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, UOp.mk, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem uop_mem_intro (k : Nat) {w : Width} (u : UOp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs)
    (h : (memNextU k u (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs)) dat).All P) :
    (instrEffect k (.regular .W64 w (u.mk (.mem ⟨some (.reg b), ix, e⟩))) dat).All P := by
  cases u
  all_goals
    apply instrEffect_op_intro
    simp only [Operation.interp, UOp.mk, RegOrMem.interp]
    exact loadW_intro hl h

end Kraken

/-! ## Encoder, opcode facts, operand size -/

theorem enc_uop_mem {L : Labels} {a : Int64} {h : Enc.Hint} (u : UOp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (u.mk (.mem ⟨some (.reg b), ix, e⟩))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit u.digit) m [uOpc u w] [[]]) >>=
        Enc.firstFit L a := by
  cases u <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, UOp.mk, Enc.unaryOp, Enc.opsz, Enc.rmMod, uOpc,
      UOp.digit]

theorem uOpc_facts_all (u : UOp) (w : Width) :
    OpFacts (uOpc u w) ∧ ByteFlagU (uOpc u w) w ∧
      ((u = .inc ∨ u = .dec) → ((uOpc u w).toBitVec = 0xFE#8 ∨ (uOpc u w).toBitVec = 0xFF#8)) ∧
      ((u = .not ∨ u = .neg) → ((uOpc u w).toBitVec = 0xF6#8 ∨ (uOpc u w).toBitVec = 0xF7#8)) := by
  cases w <;> cases u <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlagU; decide,
      by decide, by decide⟩

theorem select_size_uall [SailChoice] {w : Width} {op : UInt8} (hbf : ByteFlagU op w) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = decide (w = .W64)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op.toBitVec)) rex
      false pf false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  unfold ByteFlagU at hbf
  cases w
  · rw [hbf]; rfl
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, (by simpa using hW : logbitp_bits 3 rex = false),
      hopr, Enc.opsz, wsz]
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, (by simpa using hW : logbitp_bits 3 rex = false),
      hopr, Enc.opsz, wsz]
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, (by simpa using hW : logbitp_bits 3 rex = true),
      wsz]

/-! ## Status at every width -/

theorem inc_kst_all {w : Width} (x : BitVec w.bits) (st : StatusFlags) :
    UOp.inc.kst x st = { BOp.add.kst x 1 false with cf := st.cf } := by
  simp only [UOp.kst, BOp.kst, from_result_cf, BitVec.add_comm 1 x]
  congr 2
  · cases w <;>
    · rw [take4_unsigned, take4_unsigned, take4_unsigned, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
      rw [show (1 : BitVec _).toNat = 1 from rfl]
      omega
  · cases w <;>
    · simp only [BitVec.signed]
      rw [show (1 : BitVec _).toInt = 1 from rfl, Int.add_comm 1]

theorem dec_kst_all {w : Width} (x : BitVec w.bits) (st : StatusFlags) :
    UOp.dec.kst x st = { BOp.sub.kst x 1 false with cf := st.cf } := by
  simp only [UOp.kst, BOp.kst, from_result_cf]
  congr 2
  · cases w <;>
    · rw [take4_unsigned, take4_unsigned, take4_unsigned]
      rfl
  · cases w <;>
    · simp only [BitVec.signed]
      rw [show (1 : BitVec _).toInt = 1 from rfl]

theorem neg_kst_all {w : Width} (x : BitVec w.bits) (st : StatusFlags) :
    UOp.neg.kst x st = { BOp.sub.kst 0 x false with cf := x != 0 } := by
  have hz : (0 : BitVec w.bits) - x = -x := by simp
  simp only [UOp.kst, BOp.kst, from_result_cf, hz]
  congr 2
  · cases w <;>
    · rw [take4_unsigned, take4_unsigned, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
      have := x.isLt
      simp only [BitVec.unsigned, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_neg,
        Width.bits] at this ⊢
      rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, show (0 : BitVec 4).toNat = 0 from rfl,
        show BitVec.toNat (0 : BitVec _) = 0 from rfl, Nat.shiftRight_zero]
      omega
  · cases w <;>
    · simp only [BitVec.signed]
      rw [show (0 : BitVec _).toInt = 0 from rfl, Int.zero_sub]

theorem neg_cf_all {w : Width} (x : BitVec w.bits) :
    (if x.setWidth 64 = 0 then 0#1 else 1#1) = bool_to_bits (x != 0) := by
  by_cases hx : x = 0
  · subst hx; simp [bool_to_bits]
  · have h64 : x.setWidth 64 ≠ 0 := by
      intro h0; apply hx
      have h1 := congrArg (BitVec.setWidth w.bits) h0
      rwa [setWidth_res_all, show BitVec.setWidth w.bits (0 : BitVec 64) = 0 by simp] at h1
    simp only [h64, ↓reduceIte, show (x != 0) = true from bne_iff_ne.mpr hx]
    rfl

theorem one_setWidth_all (w : Width) : (1#64 : BitVec 64) = (1 : BitVec w.bits).setWidth 64 := by
  cases w <;> rfl

theorem zero_setWidth_all (w : Width) : (0#64 : BitVec 64) = (0 : BitVec w.bits).setWidth 64 := by
  cases w <;> rfl

/-! ## The `add`/`sub` spec at every width, flags in `stUpd` form -/

variable [SailChoice]

theorem arith_spec_all (o : BOp) (ho : o = .add ∨ o = .sub) (w : Width)
    (x y : BitVec w.bits) (f : BitVec 32) (σ : XState) :
    (gpr_arith_logic_spec (wsz w) o.n (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((o.res x y).setWidth 64, stUpd f (o.kst x y false), 0#32) σ := by
  cases w
  · exact arith_spec o ho (.inl rfl) x y f σ
  · exact arith_spec o ho (.inr rfl) x y f σ
  · change BitVec 32 at x y
    rcases ho with rfl | rfl
    · show (gpr_arith_logic_spec 4 0 _ _ _).run σ = _
      rw [gpr_add_spec_4_run, setWidth64_32, setWidth64_32,
        show stUpd f (BOp.add.kst x y false) = addFlags32 x y f by rw [kst_add_all]; rfl]
      simp only [BOp.res, BitVec.add_comm y x]
    · show (gpr_arith_logic_spec 4 4 _ _ _).run σ = _
      rw [gpr_sub_spec_size4_run 4 (.inl rfl), setWidth64_32, setWidth64_32,
        show stUpd f (BOp.sub.kst x y false) = subFlags32 x y f by
          rw [kst_sub_all .sub (by simp), subFlags32_eq]]
      rfl
  · change BitVec 64 at x y
    have e : ∀ v : BitVec 64, v.setWidth 64 = v := fun v => BitVec.setWidth_eq v
    rcases ho with rfl | rfl
    · show (gpr_arith_logic_spec 8 0 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_add_spec_8_run]
      rw [show addOut x y f = ((addOut x y f).1, (addOut x y f).2.1, (addOut x y f).2.2) from rfl,
        addOut_fst, addOut_flags,
        show stUpd f (BOp.add.kst x y false) = addFlags x y f by rw [kst_add_all]; rfl]
      simp only [BOp.res, BitVec.add_comm y x]
      rfl
    · show (gpr_arith_logic_spec 8 4 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_sub_spec_8_run]
      rw [show stUpd f (BOp.sub.kst x y false) = subFlags x y f by
          rw [kst_sub_all .sub (by simp), subFlags_eq]]
      rfl

end KrakenRefinement.Sim.Rmw
