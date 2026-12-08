import KrakenRefinement.Model.Forms.Sse.Decode
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# E10 legacy SSE moves between registers, model side

`movups` (`0F 10`/`0F 11`), `movaps` (`0F 28`/`0F 29`), `movdqu` (`F3 0F 6F`/`F3 0F 7F`) and
`movdqa` (`66 0F 6F`/`66 0F 7F`) with a register `rm` operand (mod = 11). The load opcodes write
the `reg` register from the `rm` register, the store opcodes the `rm` register from the `reg`
register. Each handler, after decode, reads 128 bits of the source, writes them over the low 128
bits of the destination (register type 1: bits 128-511 are kept) and advances `rip`
(`sse_move_rm_run`, `sse_move_mr_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Sse

/-! ## Dispatch (`two_byte_opcode_execute` on opcode and mandatory prefix) -/

section Dispatch
variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_10 (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0x10#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE"] pm pf rex 0x10#8 modrm sib
          if ((feature_flags_fn [":SSE"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movups_movupd_movdqu_op_en_rm pm sr tr pf rex 0x10#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_11 (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0x11#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE"] pm pf rex 0x11#8 modrm sib
          if ((feature_flags_fn [":SSE"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movups_movupd_movdqu_op_en_mr pm sr tr pf rex 0x11#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_28 (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0x28#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-1" [":SSE"] pm pf rex 0x28#8 modrm sib
          if ((feature_flags_fn [":SSE"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movaps_movapd_op_en_rm pm sr tr pf rex 0x28#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_29 (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0x29#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-1" [":SSE"] pm pf rex 0x29#8 modrm sib
          if ((feature_flags_fn [":SSE"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movaps_movapd_op_en_mr pm sr tr pf rex 0x29#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_66_6F (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x66#8 rex 0x6F#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-1" [":SSE2"] pm pf rex 0x6F#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movdqa_to_xmm pm sr tr pf rex 0x6F#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_F3_6F (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0x6F#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE2"] pm pf rex 0x6F#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movups_movupd_movdqu_op_en_rm pm sr tr pf rex 0x6F#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_66_7F (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x66#8 rex 0x7F#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-1" [":SSE2"] pm pf rex 0x7F#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movdqa_from_xmm pm sr tr pf rex 0x7F#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_F3_7F (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0x7F#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE2"] pm pf rex 0x7F#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_movups_movupd_movdqu_op_en_mr pm sr tr pf rex 0x7F#8 modrm sib) := rfl

end Dispatch

/-- After the dispatch, the legacy exception check and the feature test pass. -/
theorem legacy_run [SailChoice] {σ : XState} (h : UserMode64 σ) (ty : String)
    (hty : (ty == ":TYPE-VEX-GPR" || ty == ":TYPE-13") = false) (ff : List String)
    (hff : (feature_flags_fn ff == 0) = false)
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (rex op modrm sib : BitVec 8)
    (g : SailM Unit) :
    (do chk_exc_fn ":LEGACY" ty ff .Mode_64bit pf rex op modrm sib
        if ((feature_flags_fn ff) == 0 : Bool) then x86_fault "(:UD)" else pure ()
        g).run σ = g.run σ := by
  simp only [run_bind, chk_exc_legacy_run h ty hty ff hlck, hff, Bool.false_eq_true, ↓reduceIte]

/-! ## The handlers at mod = 11 -/

variable [SailChoice]

/-- The model state after a 128-bit legacy move from `xmm[s]` to `xmm[d]` and `rip := x`. -/
def xmmMove (σ : XState) (Z : Vector (BitVec 512) 32) (d s : BitVec 4) (x : BitVec 64) :
    XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      ((Z[d.toNat]'(by omega)).replaceLow ((Z[s.toNat]'(by omega)).setWidth 128))
      (by omega))).insert .rip x }

omit [SailChoice] in
theorem truncate_zeroExtend_128 (v : BitVec 128) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 512) 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]

theorem operand_xmm_run {σ : XState} {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (ac mp : Bool) (seg : Nat) (p4 : Bool)
    (rip : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 1 16 ac mp seg p4 rip rex rm 3#2 sib
        k).run σ =
      .ok (Sail.BitVec.zeroExtend ((Z[(reg_index rm rex 0#2).toNat]'(by omega)).setWidth 128) 512,
        0, 0#64) σ := by
  have e16 : bits_of_int ((16 : Nat) : Int) 5 = 0b10000#5 := rfl
  simp +decide only [x86_operand_from_modr_m_and_sib_bytes, ↓reduceIte,
    run_bind, run_pure, e16, xmmi_size16_run hz]

theorem log_insert_zmms {σ : XState} (h : UserMode64 σ) (Z : Vector (BitVec 512) 32) :
    (σ.regs.insert .zmms Z).get? .log_register_writes = some false := by
  rw [get?_insert_ne (by decide)]; exact h.log_register_writes

/-- The load handlers (`movups`/`movdqu` `0F 10`/`F3 0F 6F`, `movaps` `0F 28`, `movdqa`
`66 0F 6F`) with a register source: `xmm[reg] := xmm[rm]` (low 128 bits). -/
theorem sse_move_rm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) (op : BitVec 8)
    (f : proc_mode → BitVec 48 → BitVec 48 → BitVec 52 → BitVec 8 → BitVec 8 → BitVec 8 →
      BitVec 8 → SailM Unit)
    (hf : f = x86_movups_movupd_movdqu_op_en_rm ∨ f = x86_movaps_movapd_op_en_rm ∨
      f = x86_movdqa_to_xmm) :
    (f .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      (xmmMove σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2)
        (reg_index (_get_modr_m_r_m modrm) rex 0#2) (pc + BitVec.ofNat 64 L)) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e0 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  have e1 : Sail.BitVec.zeroExtend (bits_of_int (0 : Int) 3) 48 = BitVec.ofNat 48 0 := rfl
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  rcases hf with rfl | rfl | rfl <;>
  · simp only [x86_movups_movupd_movdqu_op_en_rm, x86_movaps_movapd_op_en_rm, x86_movdqa_to_xmm,
      run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq, hmod,
      t16, operand_xmm_run hz, truncate_zeroExtend_128, e0, e1, e16, hip0,
      check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte,
      write_xmmi_size16_run hz]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL (log_insert_zmms h _)

/-- The store handlers (`movups`/`movdqu` `0F 11`/`F3 0F 7F`, `movaps` `0F 29`, `movdqa`
`66 0F 7F`) with a register destination: `xmm[rm] := xmm[reg]` (low 128 bits). -/
theorem sse_move_mr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) (op : BitVec 8)
    (f : proc_mode → BitVec 48 → BitVec 48 → BitVec 52 → BitVec 8 → BitVec 8 → BitVec 8 →
      BitVec 8 → SailM Unit)
    (hf : f = x86_movups_movupd_movdqu_op_en_mr ∨ f = x86_movaps_movapd_op_en_mr ∨
      f = x86_movdqa_from_xmm) :
    (f .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      (xmmMove σ Z (reg_index (_get_modr_m_r_m modrm) rex 0#2)
        (reg_index (_get_modr_m_reg modrm) rex 2#2) (pc + BitVec.ofNat 64 L)) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e1 : Sail.BitVec.zeroExtend (bits_of_int (0 : Int) 3) 48 = BitVec.ofNat 48 0 := rfl
  have e16 : bits_of_int ((16 : Nat) : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  rcases hf with rfl | rfl | rfl <;>
  · simp only [x86_movups_movupd_movdqu_op_en_mr, x86_movaps_movapd_op_en_mr,
      x86_movdqa_from_xmm, x86_operand_to_xmm_mem, run_bind, xmmi_size16_run hz,
      select_segment_register_pf hseg hadr, BitVec.reduceBEq, hmod, t16, e1, e16, hip0,
      check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte,
      run_pure, write_xmmi_size16_run hz]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL (log_insert_zmms h _)

end KrakenRefinement.Model.Sse
