import KrakenRefinement.Model.Forms.PushPop.PopM
import KrakenRefinement.Model.Lib.Addr32

/-!
# Round 4 stage P1, model side: `push r/m` and `pop r/m` at address size 32

`pushm64_67_exec_run`, `pushm16_67_exec_run`, `popm64_67_exec_run`, `popm16_67_exec_run`: the
handlers of `PushM.lean` and `PopM.lean` after a decode with `adr = 67`. The handlers' `p4?` is
then `true`, which only changes the effective address (the operand read at `p4 = true`, and
`hea`/`hea'` at `p4 = true`); the segment register is the one at `adr = 0`
(`select_segment_register_pf67`), and the stack pointer still moves by 8 or 2 at 64 bits
(`read_sptr`/`write_sptr` do not read the address size in 64-bit mode). The same statements and
proofs with `hadr`, the segment lemma and `p4` changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.PushPop

variable [SailChoice]

/-- `FF /6` after decode with `67` (address size 32) at operand size 8. -/
theorem pushm64_67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 6#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ)
    {val : BitVec 64} (hv : (Sail.BitVec.truncate v 128).setWidth 64 = val)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xFF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n))) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) val } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hsp8 : Canonical (sp - 8#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_FF_6 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_push_ev, select_operand_size, in_64bit_mode, hopr, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.not_false,
    select_segment_register_pf67 hseg hadr, hadr, read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8)]
  generalize hsg : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg' : (seg == 4 || seg == 5) = false := by subst hsg; split <;> rfl
  simp only [hop seg hseg', zeroExtend_bits_of_int_3 hn,
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    show Int.toNat 8 = 8 from rfl,
    show Sail.BitVec.signExtend (Sail.BitVec.truncate (sp - 8#64) 48) 64 = sp - 8#64 from hsp8]
  simp only [run_bind, alignment_checking_enabled_p_run h, wme_size8_run256 h hrip hs 2 (by decide),
    trunc256_setWidth v (by decide : 64 ≤ 128), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

/-- `FF /6` after decode with `67` (address size 32) at operand size 2 (prefix `66`, no REX.W). -/
theorem pushm16_67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hr : _get_modr_m_reg modrm = 6#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ)
    {val : BitVec 16} (hv : (Sail.BitVec.truncate v 128).setWidth 16 = val)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 1, Canonical (sp - 2#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xFF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n))) .rsp (sp - 2#64)
        mem := wrN 2 σ.mem (sp - 2#64) val } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hsp2 : Canonical (sp - 2#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_FF_6 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_push_ev, select_operand_size_push66 hw hopr,
    select_segment_register_pf67 hseg hadr, hadr, read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-2) 64 = BitVec.ofInt 64 (-2) from rfl, add_ofInt_neg2,
    add_to_sptr_run sp (BitVec.ofInt 64 (-2)) (by rw [add_ofInt_neg2]; exact hsp2)]
  generalize hsg : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg' : (seg == 4 || seg == 5) = false := by subst hsg; split <;> rfl
  simp only [hop seg hseg', zeroExtend_bits_of_int_3 hn,
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    show Int.toNat 2 = 2 from rfl,
    show Sail.BitVec.signExtend (Sail.BitVec.truncate (sp - 2#64) 48) 64 = sp - 2#64 from hsp2]
  simp only [run_bind, alignment_checking_enabled_p_run h, wme_size2_run256 h hrip hs 2 (by decide),
    trunc256_setWidth v (by decide : 16 ≤ 128), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 2#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wrN 2 σ.mem (sp - 2#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

/-- `8F /0` after decode with `67` (address size 32) at operand size 8, memory operand. -/
theorem popm64_67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 0#3)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {sp : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp) (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    {ea0 : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    {ea : BitVec 64} {m : Int}
    (hea' : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run
        { σ with regs := gprSet σ.regs .rsp (sp + 8#64) } =
      .ok (ea, m) { σ with regs := gprSet σ.regs .rsp (sp + 8#64) })
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8F#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs .rsp (sp + 8#64)).insert .rip (pc + BitVec.ofNat 64 (L + n))
        mem := wr64 σ.mem ea (rbAcc 8 f 8) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hs8 : Canonical (sp + 8#64) := hs 8 (by omega)
  have hc7 : ∀ k ≤ 7, Canonical (sp + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hlog := h.log_register_writes
  have e8 : bits_of_int 8 64 = 8#64 := by decide
  have h1 := userMode64_gprSet h hrip .rsp (sp + 8#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (sp + 8#64) } : XState).regs.get? .rip =
      some pc := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  rw [dispatch_8F_0 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_pop_ev, select_operand_size, in_64bit_mode, hopr, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.not_false, read_sptr_run hsp, e8, add_to_sptr_run sp 8#64 hs8,
    alignment_checking_enabled_p_run h, show Int.toNat 8 = 8 from rfl,
    rme_size8_run h hrip hc7 f hmem 2 (by decide), hm3, hadr, hea,
    select_segment_register_pf67 hseg hadr]
  simp only [zeroExtend_bits_of_int_3 hn, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, write_sptr_run hlog]
  simp only [run_bind, hea', x86_operand_to_reg_mem, hm3, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure,
    zeroExtend128_256, wme_size8_run h1 hrip1 hcea _ (seg_ok _)]
  have hz : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 128).setWidth 64 =
      rbAcc 8 f 8 := by
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  rw [hz]
  exact write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `8F /0` after decode with `67` (address size 32) at operand size 2 (prefix `66`, no REX.W),
  memory operand. -/
theorem popm16_67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hr : _get_modr_m_reg modrm = 0#3)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {sp : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp) (hs : ∀ k ≤ 2, Canonical (sp + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < 2, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    {ea0 : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    {ea : BitVec 64} {m : Int}
    (hea' : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run
        { σ with regs := gprSet σ.regs .rsp (sp + 2#64) } =
      .ok (ea, m) { σ with regs := gprSet σ.regs .rsp (sp + 2#64) })
    (hcea : ∀ k ≤ 1, Canonical (ea + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8F#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs .rsp (sp + 2#64)).insert .rip (pc + BitVec.ofNat 64 (L + n))
        mem := wrN 2 σ.mem ea (rbAcc 2 f 2) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hs2 : Canonical (sp + 2#64) := hs 2 (by omega)
  have hc7 : ∀ k ≤ 1, Canonical (sp + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hlog := h.log_register_writes
  have e2 : bits_of_int 2 64 = 2#64 := by decide
  have h1 := userMode64_gprSet h hrip .rsp (sp + 2#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (sp + 2#64) } : XState).regs.get? .rip =
      some pc := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  rw [dispatch_8F_0 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_pop_ev, select_operand_size_push66 hw hopr, read_sptr_run hsp, e2, add_to_sptr_run sp 2#64 hs2,
    alignment_checking_enabled_p_run h, show Int.toNat 2 = 2 from rfl,
    rme_size2_run h hrip hc7 f hmem 2 (by decide), hm3, hadr, hea,
    select_segment_register_pf67 hseg hadr]
  simp only [zeroExtend_bits_of_int_3 hn, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, write_sptr_run hlog]
  simp only [run_bind, hea', x86_operand_to_reg_mem, hm3, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure,
    zeroExtend128_256, wme_size2_run h1 hrip1 hcea _ (seg_ok _)]
  have hz : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 2 f 2) 256) 128).setWidth 16 =
      rbAcc 2 f 2 := by
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  rw [hz]
  exact write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.PushPop
