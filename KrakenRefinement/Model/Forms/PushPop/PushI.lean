import KrakenRefinement.Model.Forms.PushPop.PushM
import KrakenRefinement.Model.Forms.NarrowMov.MovOI

/-!
# Round 4 stage P1, model side: `push imm` (`68 id`/`iw`, `6A ib`) at operand sizes 8 and 2

* `dispatch_push_i`: `68` and `6A` are `x86_push_i`;
* `pushi64_exec_run`, `pushi16_exec_run`: the handler after decode (`L` bytes before the
  immediate), for any prefix vector without lock at operand size 8 (no `66`) or 2 (`66`, no
  REX.W). It reads the `isz`-byte immediate at `pc + L` (sign-extended by `rime_size`), keeps its
  low 32 bits, sign-extends them to the operand size (`loghead (8 * size) (toInt imm)`), stores
  that at `rsp - size`, and writes `rsp` and `rip`. The stored value is the hypothesis `hv`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowMov

namespace KrakenRefinement.Model.PushPop

variable [SailChoice]

/-- `68` and `6A` are `push imm`. -/
theorem dispatch_push_i (pm sr tr pf rex op modrm sib) (hop : op = 0x68#8 ∨ op = 0x6A#8) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_push_i pm sr tr pf rex op modrm sib) := by
  rcases hop with rfl | rfl <;> rfl

omit [SailChoice] in
/-- Decode facts of `68` and `6A`: not a prefix, no REX, no VEX/EVEX, no ModRM. -/
theorem pushi_op_facts {op : BitVec 8} (hop : op = 0x68#8 ∨ op = 0x6A#8) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  rcases hop with rfl | rfl <;> decide

/-- A 2-byte signed read (`rime_size 2`), as `rime_size4_run`. -/
theorem rime_size2_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) :
    (rime_size .Mode_64bit 2 x seg rx false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.signExtend (rbAcc 2 f 2) 64) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rime_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 2 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, riml_size, riml16, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p2_run, BitVec.truncate_eq_setWidth, rml16_run h hrip hc f hmem rx]

/-- `push imm` at operand size 8 after decode. -/
theorem pushi64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L isz : Nat) (hisz4 : isz ≤ 4) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hopr : _get_prefixes_opr pf = 0) {rex op : BitVec 8}
    (hop : op = 0x68#8 ∨ op = 0x6A#8)
    (hisz : (select_operand_size .Mode_64bit (op == 0x6A#8) rex true pf false false false).run σ =
      .ok (isz : Int) σ)
    {V : BitVec 64}
    (hrd : (rime_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok V σ)
    {val : BitVec 64}
    (hv : (bits_of_int (loghead_int (ash_left_int 8 3) (Sail.BitVec.truncate V 32).toInt) 128
      ).setWidth 64 = val)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + isz))) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) val } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcS : Canonical (pc + BitVec.ofNat 64 (L + isz)) := hc (L + isz) (Nat.le_refl _)
  have hsp8 : Canonical (sp - 8#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_push_i _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_push_i, hisz]
  simp only [select_operand_size, in_64bit_mode, hopr, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.not_false, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8)]
  rw [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL]
  simp only [run_bind, Int.toNat_natCast, hrd,
    show bits_of_int (isz : Int) 48 = BitVec.ofNat 48 isz from bits_of_int_natCast _ _,
    add_to_iptr_off σ pc L isz hcL (by omega) hcS,
    check_instruction_length_ok (L + isz) hL hc0 hcS, is_some, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h, show Int.toNat 8 = 8 from rfl,
    wme_size8_run256 h hrip hs 2 (by decide),
    bits256_setWidth _ (by decide : 64 ≤ 128), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcS hlog', gprSet_insert_rip]

/-- `push imm` at operand size 2 (prefix `66`, no REX.W) after decode. -/
theorem pushi16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L isz : Nat) (hisz4 : isz ≤ 4) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8) {rex op : BitVec 8}
    (hw : logbitp_bits 3 rex = false)
    (hop : op = 0x68#8 ∨ op = 0x6A#8)
    (hisz : (select_operand_size .Mode_64bit (op == 0x6A#8) rex true pf false false false).run σ =
      .ok (isz : Int) σ)
    {V : BitVec 64}
    (hrd : (rime_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok V σ)
    {val : BitVec 16}
    (hv : (bits_of_int (loghead_int (ash_left_int 2 3) (Sail.BitVec.truncate V 32).toInt) 128
      ).setWidth 16 = val)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 1, Canonical (sp - 2#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + isz))) .rsp (sp - 2#64)
        mem := wrN 2 σ.mem (sp - 2#64) val } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcS : Canonical (pc + BitVec.ofNat 64 (L + isz)) := hc (L + isz) (Nat.le_refl _)
  have hsp2 : Canonical (sp - 2#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_push_i _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_push_i, hisz]
  simp only [select_operand_size_push66 hw hopr, read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-2) 64 = BitVec.ofInt 64 (-2) from rfl, add_ofInt_neg2,
    add_to_sptr_run sp (BitVec.ofInt 64 (-2)) (by rw [add_ofInt_neg2]; exact hsp2)]
  rw [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL]
  simp only [run_bind, Int.toNat_natCast, hrd,
    show bits_of_int (isz : Int) 48 = BitVec.ofNat 48 isz from bits_of_int_natCast _ _,
    add_to_iptr_off σ pc L isz hcL (by omega) hcS,
    check_instruction_length_ok (L + isz) hL hc0 hcS, is_some, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h, show Int.toNat 2 = 2 from rfl,
    wme_size2_run256 h hrip hs 2 (by decide),
    bits256_setWidth _ (by decide : 16 ≤ 128), hv]
  have hlog' : (gprSet σ.regs .rsp (sp - 2#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [write_sptr_run (σ := { σ with mem := wrN 2 σ.mem (sp - 2#64) val }) hlog]
  dsimp only
  rw [write_iptr_run hcS hlog', gprSet_insert_rip]

end KrakenRefinement.Model.PushPop
