import KrakenRefinement.Model.Lib.AluDispatch

/-!
# Model library: results and flags of the 64-bit ALU operations, stated semantically

* `subFlags a b f` (sub, cmp) and `logicFlags r f` (and, or, xor, test; CF = OF = 0, AF kept
  from `f` because the model leaves it undefined), with the conditions written in the shape of
  Kraken's `Operation.interp` (`v.unsigned != a.unsigned - b.unsigned`, ...).
* `gpr_arith_logic_spec 8 n` for n = 1 (or), 3 and 7 (and, test), 4 and 8 (sub, cmp), 5 (xor).
* The two `write_user_rflags` shapes: no undefined flag (`write_user_rflags_run`, Model/Common)
  and AF undefined (`write_user_rflags_af_run`): AF becomes the choice source's next bit.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- The rflags word after `sub` (`a - b`) from flags `f`: CF PF AF ZF SF OF replaced. -/
def subFlags (a b : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  let r := a - b
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_af
    (_update_rflagsbits_pf (_update_rflagsbits_cf f
      (bool_to_bits ((r.toNat : Int) != (a.toNat : Int) - b.toNat)))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (((r.toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int))))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb))
      (bool_to_bits (r.toInt != a.toInt - b.toInt))

/-- The rflags word after a logical operation with result `r` from flags `f`: CF = OF = 0, PF ZF
SF of `r`, AF kept (the model reports it undefined; `write_user_rflags_af_run` sets it). -/
def logicFlags (r : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_pf (_update_rflagsbits_cf f 0#1)
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb)) 0#1

/-- The undefined-flags mask of the logical operations: AF only. -/
def afMask : BitVec 32 := _update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1

private theorem pow_63 : ((2 : Int) ^i ((64 : Int) -i 1)) = 9223372036854775808 := rfl

variable (a b : BitVec 64)

theorem sub_res : Sail.BitVec.truncate (bits_of_int (a.toInt - b.toInt) 65) 64 = a - b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), BitVec.toInt_sub]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  split <;> split <;> omega

theorem sub_cf_eq : bool_to_bits (a.toNatInt <b b.toNatInt) =
    bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat) := by
  congr 1
  simp only [Sail.BitVec.toNatInt, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub_of_eq : bool_to_bits (!(((-(2 ^i (64 -i 1))) ≤b (bits_of_int (a.toInt - b.toInt) 65).toInt) &&
    ((bits_of_int (a.toInt - b.toInt) 65).toInt <b 2 ^i (64 -i 1)))) =
    bool_to_bits ((a - b).toInt != a.toInt - b.toInt) := by
  congr 1
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_sub, pow_63]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem sub_af_spec64_eq : sub_af_spec64 a b = bool_to_bits
    ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int)) := by
  simp only [sub_af_spec64, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toInt_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  simp only [Int.bmod]
  rw [Bool.eq_iff_iff]; simp; split <;> omega

variable [SailChoice]

theorem gpr_sub_spec_8_run (f : BitVec 32) (σ : XState) :
    (gpr_sub_spec_8 a b f).run σ = .ok (a - b, subFlags a b f, 0#32) σ := by
  simp only [gpr_sub_spec_8, pf_spec64, of_spec64, signed_byte_p_int, logbitp_int, run_bind,
    run_pure]
  simp only [subFlags, sub_res, sub_cf_eq, sub_af_spec64_eq, sf_spec64_eq, zf_spec_eq]
  rw [← pf_eq, ← sub_of_eq]
  rfl

omit [SailChoice] in
theorem logic_res (r : BitVec 64) : Sail.BitVec.extractLsb r 63 0 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero]
  have := r.isLt
  omega

theorem logic_run (r : BitVec 64) (f : BitVec 32) (σ : XState) :
    (do
      let pf ← (( do (pf_spec64 r) ) : SailM (BitVec 1) )
      pure (r, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
        (_update_rflagsbits_pf (_update_rflagsbits_cf f (bits_of_int 0 1)) pf)
          (zf_spec (BitVec.toNatInt r))) (sf_spec64 r)) (bits_of_int 0 1), afMask) : SailM _).run σ =
      .ok (r, logicFlags r f, afMask) σ := by
  simp only [pf_spec64, logbitp_int, run_bind, run_pure]
  simp only [logicFlags, sf_spec64_eq, zf_spec_eq]
  rw [← pf_eq]
  rfl

theorem gpr_xor_spec_8_run (f : BitVec 32) (σ : XState) :
    (gpr_xor_spec_8 a b f).run σ = .ok (a ^^^ b, logicFlags (a ^^^ b) f, afMask) σ := by
  rw [← logic_run]
  simp only [gpr_xor_spec_8, logic_res, logxor, afMask]

theorem gpr_and_spec_8_run (f : BitVec 32) (σ : XState) :
    (gpr_and_spec_8 a b f).run σ = .ok (a &&& b, logicFlags (a &&& b) f, afMask) σ := by
  rw [← logic_run]
  simp only [gpr_and_spec_8, logic_res, afMask]

theorem gpr_or_spec_8_run (f : BitVec 32) (σ : XState) :
    (gpr_or_spec_8 a b f).run σ = .ok (a ||| b, logicFlags (a ||| b) f, afMask) σ := by
  rw [← logic_run]
  simp only [gpr_or_spec_8, logic_res, afMask]

/-! ## `write_user_rflags` with AF undefined -/

/-- The flags after `write_user_rflags u afMask` from `f`: CF PF ZF SF OF from `u`, AF := `c`. -/
def rflagsMergeAF (f u : BitVec 32) (c : BitVec 1) : BitVec 32 :=
  _update_rflagsbits_of
    (_update_rflagsbits_sf
      (_update_rflagsbits_zf
        (_update_rflagsbits_af
          (_update_rflagsbits_pf (_update_rflagsbits_cf f (_get_rflagsbits_cf u))
            (_get_rflagsbits_pf u)) c) (_get_rflagsbits_zf u))
      (_get_rflagsbits_sf u)) (_get_rflagsbits_of u)

/-- The bit the choice source gives for an undefined flag in state `σ`. -/
def undefBit (σ : XState) : BitVec 1 :=
  bits_of_int (SailChoice.src.choose Sail.Primitive.nat σ.choiceState) 1

/-- The choice state after drawing one undefined flag. -/
def undefNext (σ : XState) : SailChoice.src.α := SailChoice.src.nextState Sail.Primitive.nat σ.choiceState

theorem undefined_nat_run (σ : XState) :
    (undefined_nat () : SailM Nat).run σ =
      .ok (SailChoice.src.choose Sail.Primitive.nat σ.choiceState)
        { σ with choiceState := SailChoice.src.nextState Sail.Primitive.nat σ.choiceState } := rfl

theorem write_user_rflags_af_run (u : BitVec 32) {σ : XState} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    (write_user_rflags u afMask).run σ =
      .ok () { σ with regs := σ.regs.insert .rflags (rflagsMergeAF f u (undefBit σ)),
                      choiceState := undefNext σ } := by
  simp +decide only [write_user_rflags, run_bind, readReg_run' .rflags, writeReg_run, hf,
    Std.ExtDHashMap.get?_insert_self, ↓reduceIte, insert_insert_same, undef_flg, undef_flg_logic,
    undef_read, undef_read_logic, undefined_nat_run, run_pure]
  rfl

/-! ## Status-flag updates in one shape -/

/-- `f` with CF PF AF ZF SF OF replaced (the shape of every status-flag result here). -/
def updFlags (f : BitVec 32) (c p a z s o : BitVec 1) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f c) p) a) z) s) o

omit [SailChoice] in
theorem updFlags_mask (f : BitVec 32) (c p a z s o : BitVec 1) :
    updFlags f c p a z s o &&& ~~~flagMask = f &&& ~~~flagMask := by
  rw [updFlags, ← rflagsMerge_upd]; exact rflagsMerge_mask f _

omit [SailChoice] in
theorem rflagsMerge_updFlags (f : BitVec 32) (c p a z s o : BitVec 1) :
    rflagsMerge f (updFlags f c p a z s o) = updFlags f c p a z s o :=
  rflagsMerge_upd ..

omit [SailChoice] in
theorem subFlags_eq (a b : BitVec 64) (f : BitVec 32) : subFlags a b f = updFlags f
    (bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat))
    (bool_to_bits (bitCount ((a - b).toNat % 256) % 2 == 0))
    (bool_to_bits ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int)))
    (bool_to_bits (a - b == 0)) (bool_to_bits (a - b).msb)
    (bool_to_bits ((a - b).toInt != a.toInt - b.toInt)) := rfl

omit [SailChoice] in
/-- What `write_user_rflags (logicFlags r f) afMask` stores, with AF := `c`. -/
theorem rflagsMergeAF_logicFlags (r : BitVec 64) (f : BitVec 32) (c : BitVec 1) :
    rflagsMergeAF f (logicFlags r f) c = updFlags f 0#1
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) c (bool_to_bits (r == 0))
      (bool_to_bits r.msb) 0#1 := by
  simp only [rflagsMergeAF, logicFlags, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf,
    _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf,
    _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]

end KrakenRefinement.Model
