import KrakenRefinement.Model.Forms.Add
import KrakenRefinement.Model.Parity
import KrakenRefinement.Model.Flags

/-!
# The flags of `add r64, r64` as semantic Boolean conditions

`addOut` (Forms/Add) is the model's own flag computation. Here each of CF PF AF ZF SF OF is
shown to equal a plain condition on the operands, written in the shape Kraken's
`Operation.interp` uses for `add` (`v.unsigned != a.unsigned + b.unsigned` and so on), so the
later Kraken-side bridge compares Booleans, not model terms.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- The rflags word after `add` of `a` and `b` from flags `f`: CF PF AF ZF SF OF replaced. -/
def addFlags (a b : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  let r := a + b
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_af
    (_update_rflagsbits_pf (_update_rflagsbits_cf f
      (bool_to_bits (r.toNat != a.toNat + b.toNat)))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r.toNat % 16 != a.toNat % 16 + b.toNat % 16)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb))
      (bool_to_bits (r.toInt != a.toInt + b.toInt))

private theorem pow_64 : ((2 : Int) ^i (64 : Int)) = 18446744073709551616 := rfl
private theorem pow_63 : ((2 : Int) ^i ((64 : Int) -i 1)) = 9223372036854775808 := rfl

variable (a b : BitVec 64)

theorem add_cf_eq : (!((0 ≤b (bits_of_int (a.toNatInt + b.toNatInt) 65).toNatInt) &&
    ((bits_of_int (a.toNatInt + b.toNatInt) 65).toNatInt <b 2 ^i 64))) =
    ((a + b).toNat != a.toNat + b.toNat) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_64]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 65 (Int.ofNat a.toNat + Int.ofNat b.toNat)).toNat = a.toNat + b.toNat := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, BitVec.toNat_add, Bool.eq_iff_iff]; simp; omega

theorem add_of_eq : (!((-(2 ^i (64 -i 1)) ≤b (bits_of_int (a.toInt + b.toInt) 65).toInt) &&
    ((bits_of_int (a.toInt + b.toInt) 65).toInt <b 2 ^i (64 -i 1)))) =
    ((a + b).toInt != a.toInt + b.toInt) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_add, pow_63]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem add_af_spec64_eq :
    add_af_spec64 a b = bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16) := by
  simp only [add_af_spec64, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_add]
  rw [Bool.eq_iff_iff]; simp; omega

theorem sf_spec64_eq (r : BitVec 64) : sf_spec64 r = bool_to_bits r.msb := by
  simp only [sf_spec64, Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb_toNat, BitVec.msb_eq_decide]
  cases h : decide (2 ^ 63 ≤ r.toNat) <;> simp at h <;> simp [bool_to_bits] <;> omega

theorem zf_spec_eq (r : BitVec 64) : zf_spec r.toNatInt = bool_to_bits (r == 0) := by
  simp only [zf_spec, Sail.BitVec.toNatInt]
  cases hb : (r == 0#64)
  · have h : r ≠ 0 := fun h' => by simp [h'] at hb
    have : r.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    simp [this, bool_to_bits]
  · have h : r = 0 := LawfulBEq.eq_of_beq hb
    simp [h, bool_to_bits]

theorem pf_eq (r : BitVec 64) :
    bool_to_bits (!bits_to_bool (get_slice_int 1 (logcount_int (loghead_bits 8 r).toNatInt) 0)) =
    bool_to_bits (bitCount (r.toNat % 256) % 2 == 0) := by
  have e : (if (8 ≤b Sail.BitVec.length r) = true then Sail.BitVec.truncate r 8
      else Sail.BitVec.zeroExtend r 8).toNat = r.toNat % 256 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.length]
  simp only [loghead_bits, sail_mask, Sail.BitVec.toNatInt, e, Int.ofNat_eq_natCast,
    logcount_int_ofNat, get_slice_int_one_zero]
  congr 1
  by_cases h : bitCount (r.toNat % 256) % 2 = 0
  · simp [h, bits_to_bool]
  · simp [show bitCount (r.toNat % 256) % 2 = 1 by omega, bits_to_bool]

theorem addOut_res : Sail.BitVec.truncate
    (bits_of_int (a.toNatInt + b.toNatInt) 65) 64 = a + b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNatInt, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- The model's output flags of `add` are `addFlags`. -/
theorem addOut_flags (f : BitVec 32) : (addOut a b f).2.1 = addFlags a b f := by
  simp only [addOut, addFlags, add_cf_eq, add_of_eq, add_af_spec64_eq, addOut_res, sf_spec64_eq,
    zf_spec_eq, pf_eq]

/-- Merging `addFlags` into the flags it was computed from changes nothing further. -/
theorem rflagsMerge_addFlags (f : BitVec 32) : rflagsMerge f (addFlags a b f) = addFlags a b f :=
  rflagsMerge_upd ..

/-- Frame's rflags clause for `add`: outside the status bits, `addFlags a b f` is `f`. -/
theorem addFlags_mask (f : BitVec 32) : addFlags a b f &&& ~~~flagMask = f &&& ~~~flagMask := by
  rw [← rflagsMerge_addFlags]; exact rflagsMerge_mask f _

/-- Orientation check: `0xFF…FF + 1` sets CF, ZF, AF and PF and clears SF and OF;
`0x7F…FF + 1` sets OF and SF only among CF ZF SF OF. -/
example :
    let u := addFlags (BitVec.allOnes 64) 1 0
    let v := addFlags 0x7FFFFFFFFFFFFFFF#64 1 0
    (_get_rflagsbits_cf u, _get_rflagsbits_pf u, _get_rflagsbits_af u, _get_rflagsbits_zf u,
      _get_rflagsbits_sf u, _get_rflagsbits_of u) = (1#1, 1#1, 1#1, 1#1, 0#1, 0#1) ∧
    (_get_rflagsbits_cf v, _get_rflagsbits_zf v, _get_rflagsbits_sf v, _get_rflagsbits_of v) =
      (0#1, 0#1, 1#1, 1#1) := by
  simp (disch := decide) only [addFlags, _get_rflagsbits_cf, _get_rflagsbits_pf,
    _get_rflagsbits_af, _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, extract_update_ne, extract_update_same]
  simp [bitCount, bool_to_bits]
  decide

variable [SailChoice]

/-- `add r/m64, r64` (REX.W 01 /r, mod = 11) with the flags stated semantically: `add_rr_step`
with its rflags value rewritten by `addOut_flags` and `rflagsMerge_addFlags`. -/
theorem add_rr_step_flags {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x01#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (a + b)).insert .rflags (addFlags a b f)).insert .rip (pc + BitVec.ofNat 64 3) } := by
  rw [add_rr_step h hrip hc hb0 hb1 hb2 hr1 hr2 hmod hf hdst hsrc, addOut_flags,
    rflagsMerge_addFlags]

end KrakenRefinement.Model
