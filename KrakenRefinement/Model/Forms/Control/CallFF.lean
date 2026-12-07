import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Dispatch
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.RipRelAt

/-!
# Model step: near indirect `call r/m64` (FF /2)

* `grp5Chain`, `dispatch_FF_raw`, `dispatch_FF_2`: opcode `FF` selects its handler by the ModRM
  `reg` field; `/2` is `x86_call_ff_2_op_en_m`.
* `call_ff_exec_run`: the handler after decode, generic in the instruction length `L`, the
  prefix count, the REX byte and the ModRM byte, given a run of
  `x86_operand_from_modr_m_and_sib_bytes` that returns the target and the number of bytes after
  the ModRM byte (`0` for a register, `4` for `[rip + disp32]`). It pushes the end of the
  instruction at `rsp - 8` and jumps to the target, which must be canonical.
* `call_ff_reg_step` (`FF /2` mod 11, no REX), `call_ff_reg_rex_step` (`REX FF /2` mod 11),
  `call_ff_rip_step` (`FF 15 disp32`, the target read from `[rip + disp32]`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Control

variable [SailChoice]

/-- The group-5 (`FF`) branch of `one_byte_opcode_execute`, transcribed from the model. -/
def grp5Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b000#3) then
    (do if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
          x86_fault "(:UD)" else pure ()
        x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else if ((_get_modr_m_reg modrm) == 0b001#3) then
    (do if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
          x86_fault "(:UD)" else pure ()
        x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else if ((_get_modr_m_reg modrm) == 0b010#3) then
    (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_call_ff_2_op_en_m pm sr tr pf rex op modrm sib)
  else if ((_get_modr_m_reg modrm) == 0b011#3) then
    (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_model_error "Opcode Unimplemented in x86isa!")
  else if ((_get_modr_m_reg modrm) == 0b100#3) then
    (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_near_jmp_op_en_m pm sr tr pf rex op modrm sib)
  else if (((_get_modr_m_reg modrm) == 0b101#3) && (! ((_get_modr_m_mod modrm) == 0b11#2))) then
    (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_far_jmp_op_en_d pm sr tr pf rex op modrm sib)
  else if ((_get_modr_m_reg modrm) == 0b110#3) then
    (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_push_ev pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_FF_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xFF#8 modrm sib =
      grp5Chain pm sr tr pf rex 0xFF#8 modrm sib := rfl

/-- `FF /2` is the indirect near call. -/
theorem dispatch_FF_2 (pm sr tr pf rex modrm sib) (hr : _get_modr_m_reg modrm = 2#3) :
    one_byte_opcode_execute pm sr tr pf rex 0xFF#8 modrm sib =
      (do if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
          x86_call_ff_2_op_en_m pm sr tr pf rex 0xFF#8 modrm sib) := by
  rw [dispatch_FF_raw, grp5Chain, hr]
  rfl

/-- `FF /2` after decode: the operand run gives the target `tgt` (the low 64 bits of `v`) and the
number `n` of bytes after the ModRM byte; the end of the instruction `pc + (L + n)` is pushed at
`rsp - 8` and `rip` becomes `tgt`. -/
theorem call_ff_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) (np : BitVec 4)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 2#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ)
    {tgt : BitVec 64} (hv : Sail.BitVec.truncate v 64 = tgt) (htgt : Canonical tgt)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xFF#8 np) rex 0xFF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip tgt) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hsp8 : Canonical (sp - 8#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_FF_2 _ _ _ _ _ _ _ hr]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_call_ff_2_op_en_m, select_operand_size, in_64bit_mode, pfOf_opr, Bool.not_true,
    Bool.and_false, check_range_run 2 8 8 (by decide) (by decide), select_segment_register_pfOf,
    pfOf_adr]
  generalize hsg : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hsg; split <;> rfl
  have htc := (canonical_iff _).1 htgt
  simp only [show Int.toNat 8 = 8 from rfl, hop seg hseg, hv, zeroExtend_bits_of_int_3 hn,
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    member_check_1_2_4_8]
  simp only [run_bind, canonical_address_p_run, decide_eq_true htc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, run_pure, read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8),
    alignment_checking_enabled_p_run h, Int.reduceBEq, show Int.toNat 8 = 8 from rfl,
    wime_size8_run h hrip hs 2 (by decide)]
  have hw : BitVec.setWidth 64
      (Sail.BitVec.signExtend (BitVec.setWidth 48 (pc + BitVec.ofNat 64 (L + n))) 128) =
      pc + BitVec.ofNat 64 (L + n) := by
    conv => rhs; rw [← show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Sail.BitVec.signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 128 by omega]
  rw [hw, show Sail.BitVec.truncate tgt 48 = tgt.setWidth 48 from rfl]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 (L + n)) })
    htgt hlog]
  dsimp only
  rw [write_sptr_run (by rw [get?_insert_ne (by decide)]; exact hlog)]

/-- The register operand of `FF /2` (mod = 11): the target is the 64-bit register `rm`. -/
theorem call_ff_reg_op {σ : XState} (L : Nat) (pc : BitVec 64) {rex modrm : BitVec 8}
    (hmod : _get_modr_m_mod modrm = 3#2) {tgt : BitVec 64}
    (htg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some tgt)
    (seg : Nat) (_ : (seg == 4 || seg == 5) = false) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        0#8 0#3).run σ = .ok (Sail.BitVec.zeroExtend tgt 512, ((0 : Nat) : Int), 0#64) σ := by
  rw [hmod]; exact operand_rm_reg8_run 8 rfl true false seg false _ rex _ 0#8 0#3 htg

omit [SailChoice] in
theorem truncate_zeroExtend_512 (x : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 64 = x := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

/-- `call r64` without REX: `FF /2` with mod = 11 (rax..rdi). -/
theorem call_ff_reg_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0xFF#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2) (hr : _get_modr_m_reg modrm = 2#3) {tgt : BitVec 64}
    (htg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) 0#8 0#2)) = some tgt)
    (htgt : Canonical tgt) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip tgt) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 2) } := by
  have hns : x86_decode_sib_p modrm false = false := by simp [x86_decode_sib_p, hmod]
  rw [fde_modrm_run h hrip hc hb0 hb1 (by decide) (by decide) (by decide) (by decide) (by decide)
    hns]
  exact call_ff_exec_run h hrip 2 0 (by omega) (by omega) hc 0#4 hr
    (call_ff_reg_op 2 pc hmod htg) (truncate_zeroExtend_512 tgt) htgt hsp hs

/-- `call r64` with REX (`41 FF /2`, r8..r15; any REX byte): mod = 11. -/
theorem call_ff_reg_rex_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xFF#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hmod : _get_modr_m_mod modrm = 3#2) (hr : _get_modr_m_reg modrm = 2#3) {tgt : BitVec 64}
    (htg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some tgt)
    (htgt : Canonical tgt) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip tgt) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 3) } := by
  have hns : x86_decode_sib_p modrm false = false := by simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 hr1 hr2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hns]
  exact call_ff_exec_run h hrip 3 0 (by omega) (by omega) hc 1#4 hr
    (call_ff_reg_op 3 pc hmod htg) (truncate_zeroExtend_512 tgt) htgt hsp hs

/-- `call [rip + disp32]` (`FF 15 disp32`): the target is the 8 bytes at
`pc + 6 + disp`. -/
theorem call_ff_rip_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0xFF#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x15#8) (g : Nat → BitVec 8)
    (hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 k)]? = some (g k))
    (hcea : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 6 + (rbAcc 4 g 4).signExtend 64 +
      BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (pc + BitVec.ofNat 64 6 + (rbAcc 4 g 4).signExtend 64 +
      BitVec.ofNat 64 k)]? = some (f k))
    (htgt : Canonical (rbAcc 8 f 8)) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (rbAcc 8 f 8)) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 6) } := by
  have hns : x86_decode_sib_p 0x15#8 false = false := by decide
  rw [fde_modrm_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by decide) (by decide)
    (by decide) (by decide) (by decide) hns]
  have hea := effaddr_rip_at_run h hrip 2 hc g hd 0#8 0#8
  simp only [Nat.reduceAdd] at hea
  refine call_ff_exec_run h hrip 2 4 (by omega) (by omega) hc 0#4 (by decide) (fun seg hseg => ?_)
    (v := Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 512)
    (a := pc + BitVec.ofNat 64 6 + (rbAcc 4 g 4).signExtend 64)
    (by simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htgt hsp hs
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, show _get_modr_m_mod 0x15#8 = 0#2
      from rfl, show _get_modr_m_r_m 0x15#8 = 5#3 from rfl, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    rme_size8_run h hrip hcea f hmem seg hseg]
  rfl

end KrakenRefinement.Model.Control
