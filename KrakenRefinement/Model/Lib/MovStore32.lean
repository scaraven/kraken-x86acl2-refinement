import KrakenRefinement.Model.Lib.MovLoad32
import KrakenRefinement.Model.LittleEndian

/-!
# Stage C1 library: 4-byte stores to memory, and `mov [b + d], r32` (`[REX] 89 /r`)

* `wr32`: the memory after writing the 4 little-endian bytes of a 32-bit value (the 4-byte twin of
  `wr64`); `getElem?_wr32_self`, `getElem?_wr32_of_ne`;
* `wml32_run`, `wme_size4_run`: the model's 4-byte linear and effective-address writes;
* `mov_store32_exec_run`: the handler `x86_mov_op_en_mr` at operand size 4 with a memory operand,
  after decode (generic like `mov_load32_exec_run`): the low 32 bits of the source register are
  written at the effective address.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- Memory after writing the 4 little-endian bytes of `v` at `x`. -/
def wr32 (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64) (v : BitVec 32) :
    Std.ExtHashMap Nat (BitVec 8) :=
  wbMem m (fun k => memKey (x + BitVec.ofNat 64 k)) (wbByte (n := 4) v) 4

/-- After `wr32 m x v`, the key of byte `j` holds bits `8j+7 .. 8j` of `v`. -/
theorem getElem?_wr32_self (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64) (v : BitVec 32)
    {j : Nat} (hj : j < 4) :
    (wr32 m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := 4) v j) :=
  getElem?_wbMem_self m _ _ 4 (fun _ ha _ hb => memKey_add_inj x (by omega) (by omega)) hj

/-- After `wr32 m x v`, every key outside the 4 written ones is unchanged. -/
theorem getElem?_wr32_of_ne (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64) (v : BitVec 32)
    {q : Nat} (hq : ∀ k < 4, memKey (x + BitVec.ofNat 64 k) ≠ q) : (wr32 m x v)[q]? = m[q]? :=
  getElem?_wbMem_of_ne m _ _ 4 q hq

variable [SailChoice]

theorem wml32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k)) (v : BitVec 32) :
    (wml32 (x.setWidth 48) v).run σ = .ok () { σ with mem := wr32 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h3 := (canonical_iff _).1 (hc 3 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h3
  have hx := (canonical_iff _).1 hc0
  have e3 : (bits_of_int (3 + x.toInt) 49).toInt = 3 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [wml32, run_bind, canonical_address_p_run, ht, e3]
  have h3' : -(2^47 : Int) ≤ 3 + x.toInt ∧ 3 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h3', assert_true_run,
    ↓reduceIte]
  rw [wb_run 4 _ _ v h.app_view hrip]
  · simp only [wr32, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

theorem address_aligned_p4_run' (a : BitVec 48) (mp : Bool) (σ : XState) :
    (address_aligned_p a 4 mp).run σ =
      .ok (if mp then (a &&& 1#48) == 0#48 else (a &&& bits_of_int 3 48) == 0#48) σ := by
  cases mp
  · exact address_aligned_p4_run a σ
  · rfl

theorem wme_size4_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wme_size .Mode_64bit 4 x seg v false kw).run σ =
      .ok () { σ with mem := wr32 σ.mem x (v.setWidth 32) } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int (((v.setWidth 256).toNatInt : Nat) : Int) 32 = v.setWidth 32 := by
    rw [BitVec.toNatInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
      bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 4 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wml_size, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    address_aligned_p4_run', BitVec.truncate_eq_setWidth]
  exact wml32_run h hrip hc _

/-- `mov m32, r32` (89 /r, operand size 4, mod ≠ 11) after decode: `L` bytes up to and including
the ModRM/SIB bytes, effective address `ea` and displacement length `n` from an
`x86_effective_addr` run. The low 32 bits of the source register are written at `ea`. -/
theorem mov_store32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x89#8 pn) rex 0x89#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wr32 σ.mem ea (v.setWidth 32) } := by
  rw [dispatch_89]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 128).setWidth 32 =
      v.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_norexw hw (pfOf_opr _ pn), Bool.and_false,
    show ((4 : Int)).toNat = 4 from rfl, rgfi_size4_run, hsrc, hm3, pfOf_adr, hea,
    select_segment_register_pfOf]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 || (!false && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size4_run h hrip hcea seg hseg, ev]
  rw [write_iptr_run (σ := { σ with mem := wr32 σ.mem ea (v.setWidth 32) }) hcn
    h.log_register_writes]

end KrakenRefinement.Model
