import KrakenRefinement.Model.Forms.ExtMisc.Jmp
import KrakenRefinement.Model.Forms.NarrowMov.Push16

/-!
# Round 4 stage P1, model side: `push r/m` (`FF /6`) at operand sizes 8 and 2

* `dispatch_FF_6`: `FF /6` is `x86_push_ev`;
* `pushm64_exec_run`, `pushm16_exec_run`: the handler after decode, for any decoded prefix vector
  without lock, segment or address-size override (operand-size override `66` for the 16-bit
  form), given the operand run (the value `v` and the number `n` of bytes after the ModRM byte).
  The operand is read before `rsp` moves (so `push [rsp + d]` reads at the old `rsp`); the low
  8 or 2 bytes of `v` are stored at `rsp - 8` or `rsp - 2`, and `rsp` and `rip` are written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.NarrowMov

namespace KrakenRefinement.Model.PushPop

variable [SailChoice]

/-- `FF /6` is `push r/m`. -/
theorem dispatch_FF_6 (pm sr tr pf rex modrm sib) (hr : _get_modr_m_reg modrm = 6#3) :
    one_byte_opcode_execute pm sr tr pf rex 0xFF#8 modrm sib =
      (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
          x86_push_ev pm sr tr pf rex 0xFF#8 modrm sib) := by
  rw [dispatch_FF_raw, grp5Chain, hr]
  rfl

/-- `FF /6` after decode at operand size 8. -/
theorem pushm64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 6#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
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
    select_segment_register_pf hseg hadr, hadr, read_sptr_run hsp, Int.reduceNeg,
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
  simp only [run_bind, alignment_checking_enabled_p_run h, wme_size8_run h hrip hs 2 (by decide), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

/-- `FF /6` after decode at operand size 2 (prefix `66`, no REX.W). -/
theorem pushm16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hr : _get_modr_m_reg modrm = 6#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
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
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_push_ev, select_operand_size_push66 hw hopr,
    select_segment_register_pf hseg hadr, hadr, read_sptr_run hsp, Int.reduceNeg,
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
  simp only [run_bind, alignment_checking_enabled_p_run h, wme_size2_run h hrip hs 2 (by decide), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 2#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wrN 2 σ.mem (sp - 2#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

end KrakenRefinement.Model.PushPop
