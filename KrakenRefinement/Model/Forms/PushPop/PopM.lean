import KrakenRefinement.Model.Forms.PushPop.PushM
import KrakenRefinement.Model.Forms.NarrowMov.Pop16
import KrakenRefinement.Model.Preserve

/-!
# Round 4 stage P1, model side: `pop r/m` (`8F /0`) at operand sizes 8 and 2

* `dispatch_8F_0`: `8F /0` is `x86_pop_ev`;
* `popm64_exec_run`, `popm16_exec_run`: the handler after decode with a memory operand. It reads
  8 or 2 bytes at the old `rsp`, writes `rsp := rsp + 8` (or `+ 2`), and only then computes the
  effective address of the destination (`hea'`, in the state with the new `rsp`), so that
  `pop [rsp + d]` writes at the new `rsp` plus `d` (SDM POP); it stores the value there and writes
  `rip`. The first effective-address run (`hea`, before `rsp` moves) only gives the instruction
  length.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.NarrowMov

namespace KrakenRefinement.Model.PushPop

theorem insert_rip_self {m : Std.ExtDHashMap Register RegisterType} {pc : BitVec 64}
    (h : m.get? .rip = some pc) : m.insert .rip pc = m := by
  apply Std.ExtDHashMap.ext_get?
  intro k
  by_cases hk : Register.rip = k
  · subst hk; rw [get?_insert_self', h]
  · rw [get?_insert_ne hk]

variable [SailChoice]

/-- A GPR write keeps `UserMode64`. -/
theorem userMode64_gprSet {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (d : Reg64) (v : BitVec 64) :
    UserMode64 { σ with regs := gprSet σ.regs d v } :=
  userMode64_rip_gpr h d v pc (by rw [insert_rip_self hrip])

set_option maxRecDepth 4000 in
/-- `8F /0` is `pop r/m`. -/
theorem dispatch_8F_0 (pm sr tr pf rex modrm sib) (hr : _get_modr_m_reg modrm = 0#3) :
    one_byte_opcode_execute pm sr tr pf rex 0x8F#8 modrm sib =
      (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
          x86_pop_ev pm sr tr pf rex 0x8F#8 modrm sib) := by
  have e : one_byte_opcode_execute pm sr tr pf rex 0x8F#8 modrm sib =
      if (_get_modr_m_reg modrm == 0b000#3) then
        (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
            x86_pop_ev pm sr tr pf rex 0x8F#8 modrm sib)
      else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)" :=
    rfl
  rw [e, hr]
  rfl

/-- `8F /0` after decode at operand size 8, memory operand. -/
theorem popm64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 0#3)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {sp : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp) (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    {ea0 : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    {ea : BitVec 64} {m : Int}
    (hea' : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr]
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

/-- `8F /0` after decode at operand size 2 (prefix `66`, no REX.W), memory operand. -/
theorem popm16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hr : _get_modr_m_reg modrm = 0#3)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {sp : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp) (hs : ∀ k ≤ 2, Canonical (sp + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < 2, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    {ea0 : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    {ea : BitVec 64} {m : Int}
    (hea' : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr]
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
