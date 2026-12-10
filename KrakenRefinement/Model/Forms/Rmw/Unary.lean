import KrakenRefinement.Model.Forms.Rmw.Exec
import KrakenRefinement.Model.Forms.Narrow.Unary
import KrakenRefinement.Model.Preserve

/-!
# Stage S4 (read-modify-write), model side: `inc dec neg not` with a memory operand, any size

The memory twins of `nincdec_exec_run`, `nneg_exec_run`, `nnot_exec_run`
(`Model/Forms/Narrow/Unary.lean`), for operand size `sz ∈ {1, 2, 4, 8}`, in the shape of
`rmw_eg_run`: the handler reads `sz` bytes at `ea` (`rme_sizeN_run`), runs the spec, writes the
flags (`inc`/`dec`: the spec's flags with the old CF; `neg`: with CF := operand ≠ 0; `not`: none)
and then the result's low `sz` bytes back at the same `ea` (`wme_sizeN_run`, on the state after
the flags write, which keeps `UserMode64` by `rflagsMerge_mask`). The conclusion moves the memory
write before the flags write (they touch disjoint parts of the state), so every form ends in
`write_user_rflags X 0; write_iptr` on `{ σ with mem := wrN sz σ.mem ea … }`, the shape
`rmw_finish_st` takes. The spec hypotheses fix the undefined-flag word to 0 (`inc`, `dec`,
`neg` report none).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rmw

variable [SailChoice]

/-- The state after a flags write keeps `UserMode64` and `rip`. -/
theorem userMode64_flags {σ : XState} (h : UserMode64 σ) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (u : BitVec 32) :
    UserMode64 { σ with regs := σ.regs.insert .rflags (rflagsMerge f u) } :=
  h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
    Std.ExtDHashMap.get?_insert_self (rflagsMerge_mask f u).symm

/-- `inc`/`dec` (`FE`/`FF /0|/1`) with a memory operand at `ea`, operand size `sz`. -/
theorem rmw_incdec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_inc_dec_fe_ff .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {r : BitVec 64} {out : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz (if _get_modr_m_reg modrm == 0#3 then 0 else 4)
      ((rbAcc sz g sz).setWidth 64) 1#64 f).run σ' = .ok (r, out, 0#32) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (_get_rflagsbits_cf f)) 0#32
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (r.setWidth (8 * sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_inc_dec_fe_ff, hsz, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have h1 := userMode64_flags h hf (_update_rflagsbits_cf out (_get_rflagsbits_cf f))
  have hrip1 : ∀ X, ({ σ with regs := σ.regs.insert .rflags X } : XState).regs.get? .rip =
      some pc := fun X => by rw [get?_insert_ne (by decide)]; exact hrip
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec,
    write_user_rflags_run _ hf, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h1,
    Bool.and_false, run_pure, zeroExtend128_256,
    Rep.wme_sizeN_run h1 (hrip1 _) sz hsz4 hcea _ (seg_ok _),
    ze128_setWidth sz hs8]
  rw [write_user_rflags_run _ (show ({ σ with mem := wrN sz σ.mem ea (r.setWidth
    (8 * sz)) } : XState).regs.get? .rflags = some f from hf)]

set_option exponentiation.threshold 512 in
omit [SailChoice] in
theorem ze_rbAcc_zero (sz : Nat) (hs : sz ≤ 8) (v : BitVec (8 * sz)) :
    (0#512 == Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend v 256) 512) =
      decide (v.setWidth 64 = 0) := by
  have hv := v.isLt
  have h2 : 2 ^ (8 * sz) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ 64 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.zero_mod,
    Nat.mod_eq_of_lt (show v.toNat < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show v.toNat < 2 ^ 512 by omega),
    Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega)]
  omega

/-- `neg` (`F6`/`F7 /3`) with a memory operand at `ea`, operand size `sz`. -/
theorem rmw_neg_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 3#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {r : BitVec 64} {out : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz 4 0#64 ((rbAcc sz g sz).setWidth 64) f).run σ' = .ok (r, out, 0#32) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (if (rbAcc sz g sz).setWidth 64 = 0 then 0#1 else 1#1)) 0#32
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (r.setWidth (8 * sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf hseg hadr, hadr, hreg]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have h1 := userMode64_flags h hf (_update_rflagsbits_cf out (if (rbAcc sz g sz).setWidth 64 = 0 then 0#1 else 1#1))
  have hrip1 : ∀ X, ({ σ with regs := σ.regs.insert .rflags X } : XState).regs.get? .rip =
      some pc := fun X => by rw [get?_insert_ne (by decide)]; exact hrip
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec,
    write_user_rflags_run _ hf, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h1,
    Bool.and_false, run_pure, zeroExtend128_256,
    Rep.wme_sizeN_run h1 (hrip1 _) sz hsz4 hcea _ (seg_ok _),
    ze128_setWidth sz hs8, show eq_bits_nat (3#3) 3 = true from rfl,
    ze_rbAcc_zero sz hs8, decide_eq_true_eq]
  rw [write_user_rflags_run _ (show ({ σ with mem := wrN sz σ.mem ea (r.setWidth
    (8 * sz)) } : XState).regs.get? .rflags = some f from hf)]


omit [SailChoice] in
theorem not_val (sz : Nat) (hs : sz ≤ 8) (v : BitVec (8 * sz)) :
    (Sail.BitVec.zeroExtend (sail_mask 64 (trunc sz (Complement.complement
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend v 256) 512)))) 128).setWidth (8 * sz) =
        ~~~v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i < 64 := by omega
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length, hi,
    this]
  have h5 : i < 512 := by omega
  have h6 : i < 256 := by omega
  simp [h5, h6]

/-- `not` (`F6`/`F7 /2`) with a memory operand at `ea`, operand size `sz`: no flags. -/
theorem rmw_not_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 2#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (~~~(rbAcc sz g sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf hseg hadr, hadr, hreg]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, show eq_bits_nat (2#3) 3 = false from rfl, run_pure,
    x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _), not_val sz hs8]

end KrakenRefinement.Model.Rmw
