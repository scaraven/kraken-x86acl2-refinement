import KrakenRefinement.Sim.Forms.Narrow.Kraken
import KrakenRefinement.Model.Forms.Narrow.Spec

/-!
# Stage E8 (`Narrow`): the ALU spec and the flags write, per operation, against Kraken

`bop_spec o hw x y f`: at width `w` (8 or 16 bits) the model's `gpr_arith_logic_spec` of operation
`o` on the zero-extended destination `x` and source `y` returns Kraken's result `o.res x y`, and
the following `write_user_rflags` stores Kraken's status `o.kst x y af` (`stUpd`) for some value
`af` of the undefined AF (the model draws it from its choice source; arithmetic operations ignore
it).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Narrow

/-- The model's operand size of a width. -/
def wsz : Width → Nat
  | .W8 => 1 | .W16 => 2 | .W32 => 4 | .W64 => 8

/-- The rflags word with the six status flags of `st` over `f`. -/
def stUpd (f : BitVec 32) (st : StatusFlags) : BitVec 32 :=
  updFlags f (bool_to_bits st.cf) (bool_to_bits st.pf) (bool_to_bits st.af) (bool_to_bits st.zf)
    (bool_to_bits st.sf) (bool_to_bits st.of)

theorem take4_unsigned {k : Nat} (x : BitVec k) :
    (x.take 4).unsigned = ((x.toNat % 16 : Nat) : Int) := by
  simp [BitVec.unsigned, BitVec.take, BitVec.extractLsb'_toNat]

theorem add_cf_bool {k : Nat} (x y : BitVec k) :
    ((y + x).unsigned != y.unsigned + x.unsigned) = ((x + y).toNat != x.toNat + y.toNat) := by
  rw [BitVec.add_comm y x]
  simp only [BitVec.unsigned]
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
  omega

theorem add_af_bool {k : Nat} (x y : BitVec k) :
    (((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned) =
      ((x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16) := by
  rw [take4_unsigned, take4_unsigned, take4_unsigned, BitVec.add_comm y x]
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
  omega

theorem add_of_bool {k : Nat} (x y : BitVec k) :
    ((y + x).signed != y.signed + x.signed) = ((x + y).toInt != x.toInt + y.toInt) := by
  rw [BitVec.add_comm y x]
  simp only [BitVec.signed]
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not]
  omega

theorem sub_af_bool {k : Nat} (x y : BitVec k) :
    (((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned) =
      ((((x - y).toNat % 16 : Nat) : Int) != ((x.toNat % 16 : Nat) : Int) -
        ((y.toNat % 16 : Nat) : Int)) := by
  rw [take4_unsigned, take4_unsigned, take4_unsigned]

theorem status_from_result_narrow {w : Width} (hw : Narrow w) (v : BitVec w.bits)
    (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  rcases hw with rfl | rfl
  · exact status_from_result8 v r
  · exact status_from_result16 v r

theorem kst_add {w : Width} (hw : Narrow w) (x y : BitVec w.bits) (f : BitVec 32) (af : Bool) :
    stUpd f (BOp.add.kst x y af) = updFlags f (bool_to_bits ((x + y).toNat != x.toNat + y.toNat))
      (bool_to_bits (bitCount ((x + y).toNat % 256) % 2 == 0))
      (bool_to_bits ((x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16))
      (bool_to_bits (x + y == 0)) (bool_to_bits (x + y).msb)
      (bool_to_bits ((x + y).toInt != x.toInt + y.toInt)) := by
  simp only [stUpd, BOp.kst, status_from_result_narrow hw]
  rw [add_cf_bool, add_af_bool, add_of_bool, BitVec.add_comm y x]

theorem kst_sub {w : Width} (hw : Narrow w) (o : BOp) (ho : o = .sub ∨ o = .cmp)
    (x y : BitVec w.bits) (f : BitVec 32) (af : Bool) :
    stUpd f (o.kst x y af) = updFlags f
      (bool_to_bits (((x - y).toNat : Int) != (x.toNat : Int) - y.toNat))
      (bool_to_bits (bitCount ((x - y).toNat % 256) % 2 == 0))
      (bool_to_bits ((((x - y).toNat % 16 : Nat) : Int) != ((x.toNat % 16 : Nat) : Int) -
        ((y.toNat % 16 : Nat) : Int)))
      (bool_to_bits (x - y == 0)) (bool_to_bits (x - y).msb)
      (bool_to_bits ((x - y).toInt != x.toInt - y.toInt)) := by
  rcases ho with rfl | rfl <;>
  · simp only [stUpd, BOp.kst, status_from_result_narrow hw]
    rw [sub_af_bool]
    rfl

theorem kst_logic {w : Width} (hw : Narrow w) (o : BOp)
    (ho : o = .and ∨ o = .or ∨ o = .xor ∨ o = .test) (x y : BitVec w.bits) (f : BitVec 32)
    (af : Bool) :
    stUpd f (o.kst x y af) = updFlags f 0#1
      (bool_to_bits (bitCount ((o.res x y).toNat % 256) % 2 == 0)) (bool_to_bits af)
      (bool_to_bits (o.res x y == 0)) (bool_to_bits (o.res x y).msb) 0#1 := by
  rcases ho with rfl | rfl | rfl | rfl <;>
  · simp only [stUpd, BOp.kst, BOp.res, status_from_result_narrow hw]
    rfl

variable [SailChoice]

theorem bop_spec (o : BOp) {w : Width} (hw : Narrow w) (x y : BitVec w.bits) (f : BitVec 32) :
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
  have hlog8 : ∀ (r : BitVec 8) (st : Bool → StatusFlags), (∀ af, stUpd f (st af) = updFlags f
      0#1 (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) (bool_to_bits af)
      (bool_to_bits (r == 0)) (bool_to_bits r.msb) 0#1) → ∀ σ : XState,
      σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
        (write_user_rflags (logicFlags8 r f) afMask).run σ =
          .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st af)), choiceState := cs } := by
    intro r st hst σ hf
    refine ⟨(undefBit σ).getLsbD 0, undefNext σ, ?_⟩
    rw [write_user_rflags_af_run _ hf, rflagsMergeAF_logicFlags8, hst, bool_to_bits_getLsbD]
  have hlog16 : ∀ (r : BitVec 16) (st : Bool → StatusFlags), (∀ af, stUpd f (st af) = updFlags f
      0#1 (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) (bool_to_bits af)
      (bool_to_bits (r == 0)) (bool_to_bits r.msb) 0#1) → ∀ σ : XState,
      σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
        (write_user_rflags (logicFlags16 r f) afMask).run σ =
          .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st af)), choiceState := cs } := by
    intro r st hst σ hf
    refine ⟨(undefBit σ).getLsbD 0, undefNext σ, ?_⟩
    rw [write_user_rflags_af_run _ hf, rflagsMergeAF_logicFlags16, hst, bool_to_bits_getLsbD]
  rcases hw with rfl | rfl
  · cases o
    · refine ⟨addFlags8 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.add.kst x y) (by rw [kst_add (.inl rfl), addFlags8_eq]) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 1 0 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_add_spec_1_run, run_pure, BOp.res,
        BitVec.add_comm y x]
      rfl
    · refine ⟨logicFlags8 (x ||| y) f, afMask, fun σ => ?_,
        hlog8 _ (BOp.or.kst x y) (kst_logic (.inl rfl) .or (by simp) x y f)⟩
      show (gpr_arith_logic_spec 1 1 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_or_spec_1_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags8 (x &&& y) f, afMask, fun σ => ?_,
        hlog8 _ (BOp.and.kst x y) (kst_logic (.inl rfl) .and (by simp) x y f)⟩
      show (gpr_arith_logic_spec 1 3 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_and_spec_1_run, run_pure, BOp.res]
      rfl
    · refine ⟨subFlags8 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.sub.kst x y) (by rw [kst_sub (.inl rfl) .sub (by simp)]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 1 4 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_sub_spec_1_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags8 (x ^^^ y) f, afMask, fun σ => ?_,
        hlog8 _ (BOp.xor.kst x y) (kst_logic (.inl rfl) .xor (by simp) x y f)⟩
      show (gpr_arith_logic_spec 1 5 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_xor_spec_1_run, run_pure, BOp.res]
      rfl
    · refine ⟨subFlags8 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.cmp.kst x y) (by rw [kst_sub (.inl rfl) .cmp (by simp)]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 1 8 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_sub_spec_1_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags8 (x &&& y) f, afMask, fun σ => ?_,
        hlog8 _ (BOp.test.kst x y) (kst_logic (.inl rfl) .test (by simp) x y f)⟩
      show (gpr_arith_logic_spec 1 7 _ _ _).run σ = _
      rw [spec1_eq]
      simp only [gpr_arith_logic_spec_1, run_bind, gpr_and_spec_1_run, run_pure, BOp.res]
      rfl
  · cases o
    · refine ⟨addFlags16 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.add.kst x y) (by rw [kst_add (.inr rfl)]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 2 0 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_add_spec_2_run, run_pure, BOp.res,
        BitVec.add_comm y x]
      rfl
    · refine ⟨logicFlags16 (x ||| y) f, afMask, fun σ => ?_,
        hlog16 _ (BOp.or.kst x y) (kst_logic (.inr rfl) .or (by simp) x y f)⟩
      show (gpr_arith_logic_spec 2 1 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_or_spec_2_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags16 (x &&& y) f, afMask, fun σ => ?_,
        hlog16 _ (BOp.and.kst x y) (kst_logic (.inr rfl) .and (by simp) x y f)⟩
      show (gpr_arith_logic_spec 2 3 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_and_spec_2_run, run_pure, BOp.res]
      rfl
    · refine ⟨subFlags16 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.sub.kst x y) (by rw [kst_sub (.inr rfl) .sub (by simp)]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 2 4 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_sub_spec_2_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags16 (x ^^^ y) f, afMask, fun σ => ?_,
        hlog16 _ (BOp.xor.kst x y) (kst_logic (.inr rfl) .xor (by simp) x y f)⟩
      show (gpr_arith_logic_spec 2 5 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_xor_spec_2_run, run_pure, BOp.res]
      rfl
    · refine ⟨subFlags16 x y f, 0#32, fun σ => ?_,
        harith _ (BOp.cmp.kst x y) (by rw [kst_sub (.inr rfl) .cmp (by simp)]; rfl) (fun _ => rfl)⟩
      show (gpr_arith_logic_spec 2 8 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_sub_spec_2_run, run_pure, BOp.res]
      rfl
    · refine ⟨logicFlags16 (x &&& y) f, afMask, fun σ => ?_,
        hlog16 _ (BOp.test.kst x y) (kst_logic (.inr rfl) .test (by simp) x y f)⟩
      show (gpr_arith_logic_spec 2 7 _ _ _).run σ = _
      rw [spec2_eq]
      simp only [gpr_arith_logic_spec_2, run_bind, gpr_and_spec_2_run, run_pure, BOp.res]
      rfl

end KrakenRefinement.Sim.Narrow
