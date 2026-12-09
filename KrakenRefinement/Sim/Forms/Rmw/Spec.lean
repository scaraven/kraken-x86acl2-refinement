import KrakenRefinement.Sim.Forms.Narrow.Flags
import KrakenRefinement.Sim.Lib.AluRR32
import KrakenRefinement.Model.Forms.AddFlags
import KrakenRefinement.Model.Forms.Add
import KrakenRefinement.Model.Forms.AluReg.Spec32
import KrakenRefinement.Model.Forms.AluImm.AluSpec32
import KrakenRefinement.Model.Lib.AluSpec32

/-!
# Stage S4 (read-modify-write): the ALU spec and flags write at every width

`bop_spec_all o w x y f` is stage E8's `bop_spec` (`Sim/Forms/Narrow/Flags.lean`) at every width
`W8 W16 W32 W64`: the model's `gpr_arith_logic_spec (wsz w) o.n` on the zero-extended destination
`x` and source `y` returns Kraken's result `o.res x y`, and the following `write_user_rflags`
stores Kraken's status `o.kst x y af` for some value `af` of the undefined AF. At `W8`/`W16` it is
`bop_spec`; at `W32`/`W64` it is proved here from the model's 32- and 64-bit spec runs. The same
lemma serves the register forms (E8) and every memory form of stage S4: the result and flags of
an operation do not depend on where its operands live.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluReg KrakenRefinement.Sim.AluImm
open KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

/-- Kraken's `from_result` at every width, PF in the model's `bitCount` form. -/
theorem status_from_result_all {w : Width} (v : BitVec w.bits)
    (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  cases w
  · exact status_from_result8 v r
  · exact status_from_result16 v r
  · exact status_from_result32 v r
  · exact status_from_result v r

theorem kst_add_all {w : Width} (x y : BitVec w.bits) (f : BitVec 32) (af : Bool) :
    stUpd f (BOp.add.kst x y af) = updFlags f (bool_to_bits ((x + y).toNat != x.toNat + y.toNat))
      (bool_to_bits (bitCount ((x + y).toNat % 256) % 2 == 0))
      (bool_to_bits ((x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16))
      (bool_to_bits (x + y == 0)) (bool_to_bits (x + y).msb)
      (bool_to_bits ((x + y).toInt != x.toInt + y.toInt)) := by
  simp only [stUpd, BOp.kst, status_from_result_all]
  rw [add_cf_bool, add_af_bool, add_of_bool, BitVec.add_comm y x]

theorem kst_sub_all {w : Width} (o : BOp) (ho : o = .sub ∨ o = .cmp)
    (x y : BitVec w.bits) (f : BitVec 32) (af : Bool) :
    stUpd f (o.kst x y af) = updFlags f
      (bool_to_bits (((x - y).toNat : Int) != (x.toNat : Int) - y.toNat))
      (bool_to_bits (bitCount ((x - y).toNat % 256) % 2 == 0))
      (bool_to_bits ((((x - y).toNat % 16 : Nat) : Int) != ((x.toNat % 16 : Nat) : Int) -
        ((y.toNat % 16 : Nat) : Int)))
      (bool_to_bits (x - y == 0)) (bool_to_bits (x - y).msb)
      (bool_to_bits ((x - y).toInt != x.toInt - y.toInt)) := by
  rcases ho with rfl | rfl <;>
  · simp only [stUpd, BOp.kst, status_from_result_all]
    rw [sub_af_bool]
    rfl

theorem kst_logic_all {w : Width} (o : BOp)
    (ho : o = .and ∨ o = .or ∨ o = .xor ∨ o = .test) (x y : BitVec w.bits) (f : BitVec 32)
    (af : Bool) :
    stUpd f (o.kst x y af) = updFlags f 0#1
      (bool_to_bits (bitCount ((o.res x y).toNat % 256) % 2 == 0)) (bool_to_bits af)
      (bool_to_bits (o.res x y == 0)) (bool_to_bits (o.res x y).msb) 0#1 := by
  rcases ho with rfl | rfl | rfl | rfl <;>
  · simp only [stUpd, BOp.kst, BOp.res, status_from_result_all]
    rfl

theorem setWidth64_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

variable [SailChoice]

/-- `bop_spec` at every width. -/
theorem bop_spec_all (o : BOp) (w : Width) (x y : BitVec w.bits) (f : BitVec 32) :
    ∃ out undef,
      (∀ σ : XState, (gpr_arith_logic_spec (wsz w) o.n (x.setWidth 64) (y.setWidth 64) f).run σ =
        .ok ((o.res x y).setWidth 64, out, undef) σ) ∧
      ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
        (write_user_rflags out undef).run σ =
          .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (o.kst x y af)),
                          choiceState := cs } := by
  have harith : ∀ (u : BitVec 32) (st : Bool → StatusFlags), u = stUpd f (st false) →
      (∀ af, st af = st false) → ∀ σ : XState,
      σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
        (write_user_rflags u 0#32).run σ =
          .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st af)), choiceState := cs } := by
    intro u st hu _ σ hf
    refine ⟨false, σ.choiceState, ?_⟩
    rw [write_user_rflags_run _ hf, hu, stUpd, rflagsMerge_updFlags]
  cases w
  · exact bop_spec o (.inl rfl) x y f
  · exact bop_spec o (.inr rfl) x y f
  · have hlog : ∀ (r : BitVec 32) (st : Bool → StatusFlags), (∀ af, stUpd f (st af) = updFlags f
        0#1 (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) (bool_to_bits af)
        (bool_to_bits (r == 0)) (bool_to_bits r.msb) 0#1) → ∀ σ : XState,
        σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
          (write_user_rflags (logicFlags32 r f) afMask).run σ =
            .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st af))
                            choiceState := cs } := by
      intro r st hst σ hf
      refine ⟨(undefBit σ).getLsbD 0, undefNext σ, ?_⟩
      rw [write_user_rflags_af_run _ hf, rflagsMergeAF_logicFlags32, hst, bool_to_bits_getLsbD]
    change BitVec 32 at x y
    cases o
    · refine ⟨addFlags32 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.add.kst x y) (by rw [kst_add_all]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 4 0 _ _ _).run σ = _
      rw [gpr_add_spec_4_run, setWidth64_32, setWidth64_32]
      simp only [BOp.res, BitVec.add_comm y x]
    · refine ⟨logicFlags32 (x ||| y) f, afMask, fun σ => ?_,
        hlog _ (BOp.or.kst x y) (kst_logic_all .or (by simp) x y f)⟩
      show (gpr_arith_logic_spec 4 1 _ _ _).run σ = _
      rw [gpr_or_spec_4_run, setWidth64_32, setWidth64_32]
      rfl
    · refine ⟨logicFlags32 (x &&& y) f, afMask, fun σ => ?_,
        hlog _ (BOp.and.kst x y) (kst_logic_all .and (by simp) x y f)⟩
      show (gpr_arith_logic_spec 4 3 _ _ _).run σ = _
      rw [gpr_and_spec_4_run (.inl rfl), setWidth64_32, setWidth64_32]
      rfl
    · refine ⟨subFlags32 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.sub.kst x y) (by rw [kst_sub_all .sub (by simp), subFlags32_eq])
          (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 4 4 _ _ _).run σ = _
      rw [gpr_sub_spec_size4_run 4 (.inl rfl), setWidth64_32, setWidth64_32]
      rfl
    · refine ⟨logicFlags32 (x ^^^ y) f, afMask, fun σ => ?_,
        hlog _ (BOp.xor.kst x y) (kst_logic_all .xor (by simp) x y f)⟩
      show (gpr_arith_logic_spec 4 5 _ _ _).run σ = _
      rw [gpr_xor_spec_size4_run, setWidth64_32, setWidth64_32]
      rfl
    · refine ⟨subFlags32 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.cmp.kst x y) (by rw [kst_sub_all .cmp (by simp), subFlags32_eq])
          (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 4 8 _ _ _).run σ = _
      rw [gpr_sub_spec_size4_run 8 (.inr rfl), setWidth64_32, setWidth64_32]
      rfl
    · refine ⟨logicFlags32 (x &&& y) f, afMask, fun σ => ?_,
        hlog _ (BOp.test.kst x y) (kst_logic_all .test (by simp) x y f)⟩
      show (gpr_arith_logic_spec 4 7 _ _ _).run σ = _
      rw [gpr_and_spec_4_run (.inr rfl), setWidth64_32, setWidth64_32]
      rfl
  · have hlog : ∀ (r : BitVec 64) (st : Bool → StatusFlags), (∀ af, stUpd f (st af) = updFlags f
        0#1 (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) (bool_to_bits af)
        (bool_to_bits (r == 0)) (bool_to_bits r.msb) 0#1) → ∀ σ : XState,
        σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
          (write_user_rflags (logicFlags r f) afMask).run σ =
            .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st af))
                            choiceState := cs } := by
      intro r st hst σ hf
      refine ⟨(undefBit σ).getLsbD 0, undefNext σ, ?_⟩
      rw [write_user_rflags_af_run _ hf, rflagsMergeAF_logicFlags, hst, bool_to_bits_getLsbD]
    change BitVec 64 at x y
    have e : ∀ v : BitVec 64, v.setWidth 64 = v := fun v => BitVec.setWidth_eq v
    cases o
    · refine ⟨addFlags x y f, 0#32, fun σ => ?_,
        harith _ (BOp.add.kst x y) (by rw [kst_add_all]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 8 0 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_add_spec_8_run]
      rw [show addOut x y f = ((addOut x y f).1, (addOut x y f).2.1, (addOut x y f).2.2) from rfl,
        addOut_fst, addOut_flags]
      simp only [BOp.res, BitVec.add_comm y x]
      rfl
    · refine ⟨logicFlags (x ||| y) f, afMask, fun σ => ?_,
        hlog _ (BOp.or.kst x y) (kst_logic_all .or (by simp) x y f)⟩
      show (gpr_arith_logic_spec 8 1 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_or_spec_8_run]
      rfl
    · refine ⟨logicFlags (x &&& y) f, afMask, fun σ => ?_,
        hlog _ (BOp.and.kst x y) (kst_logic_all .and (by simp) x y f)⟩
      show (gpr_arith_logic_spec 8 3 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_and_spec_8_run]
      rfl
    · refine ⟨subFlags x y f, 0#32, fun σ => ?_,
        harith _ (BOp.sub.kst x y) (by rw [kst_sub_all .sub (by simp), subFlags_eq])
          (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 8 4 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_sub_spec_8_run]
      rfl
    · refine ⟨logicFlags (x ^^^ y) f, afMask, fun σ => ?_,
        hlog _ (BOp.xor.kst x y) (kst_logic_all .xor (by simp) x y f)⟩
      show (gpr_arith_logic_spec 8 5 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_xor_spec_8_run]
      rfl
    · refine ⟨subFlags x y f, 0#32, fun σ => ?_,
        harith _ (BOp.cmp.kst x y) (by rw [kst_sub_all .cmp (by simp), subFlags_eq])
          (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 8 8 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_sub_spec_8_run]
      rfl
    · refine ⟨logicFlags (x &&& y) f, afMask, fun σ => ?_,
        hlog _ (BOp.test.kst x y) (kst_logic_all .test (by simp) x y f)⟩
      show (gpr_arith_logic_spec 8 7 _ _ _).run σ = _
      simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, e, gpr_and_spec_8_run]
      rfl

end KrakenRefinement.Sim.Rmw
