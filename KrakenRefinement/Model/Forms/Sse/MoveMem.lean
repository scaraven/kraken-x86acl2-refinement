import KrakenRefinement.Model.Forms.Sse.Move
import KrakenRefinement.Model.Forms.Sse.Mem

/-!
# Legacy SSE moves with a memory operand, model side

The six handlers of `Model/Forms/Sse/Move.lean` (`movups`/`movdqu` `0F 10`/`F3 0F 6F` and
`0F 11`/`F3 0F 7F`, `movaps` `0F 28`/`0F 29`, `movdqa` `66 0F 6F`/`66 0F 7F`) at mod ≠ 11, after
decode, from an effective-address run `hea` (any ModRM/SIB/displacement form, `n` displacement
bytes):

* `operand_xmm_mem_run`: `x86_operand_from_modr_m_and_sib_bytes` at register type 1, 16 bytes,
  on a memory operand: the 16 bytes at `ea`, read without an alignment check;
* `sse_load_mem_run`: the load handlers write those 16 bytes over the low 128 bits of
  `xmm[reg]` (bits 128-511 kept);
* `sse_store_mem_run`: the store handlers write the low 128 bits of `xmm[reg]` to the 16 bytes
  at `ea`.

Neither lemma has an alignment hypothesis: with rflags.AC = 0 (`UserMode64`) the model runs
`movaps`/`movdqa` at an address that is not 16-byte aligned exactly as `movups`/`movdqu`, where
the processor raises #GP (EXTEND-ABC, "Stage E13b as landed").
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Sse

theorem truncate_zeroExtend2_128 (v : BitVec 128) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend v 256) 512) 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]

variable [SailChoice]

/-- The model state after a 128-bit load of `v` into the low bits of `xmm[d]` and `rip := x`. -/
def xmmLoad (σ : XState) (Z : Vector (BitVec 512) 32) (d : BitVec 4) (v : BitVec 128)
    (x : BitVec 64) : XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      ((Z[d.toNat]'(by omega)).replaceLow v) (by omega))).insert .rip x }

/-- The low 128 bits of `xmm[d]` in the model's register file `Z`. -/
def xmmVal (Z : Vector (BitVec 512) 32) (d : BitVec 4) : BitVec 128 :=
  (Z[d.toNat]'(by omega)).setWidth 128

theorem operand_xmm_mem_run {σ : XState} (h : UserMode64 σ) (seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit 16 ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 1 16 ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

/-- The load handlers with a memory source: `xmm[reg]` gets the 16 bytes `f 0 .. f 15` at `ea`
in its low 128 bits, then `rip` advances past the displacement. -/
theorem sse_load_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) (op : BitVec 8)
    (f : proc_mode → BitVec 48 → BitVec 48 → BitVec 52 → BitVec 8 → BitVec 8 → BitVec 8 →
      BitVec 8 → SailM Unit)
    (hf : f = x86_movups_movupd_movdqu_op_en_rm ∨ f = x86_movaps_movapd_op_en_rm ∨
      f = x86_movdqa_to_xmm) :
    (f .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      (xmmLoad σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2) (rbAcc 16 fb 16)
        (pc + BitVec.ofNat 64 (L + n))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have hrd := fun seg hs => operand_xmm_mem_run (n := n) h seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (rme_size16_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  rcases hf with rfl | rfl | rfl <;>
  · simp only [x86_movups_movupd_movdqu_op_en_rm, x86_movaps_movapd_op_en_rm, x86_movdqa_to_xmm,
      run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq, t16, e16,
      hrd _ (seg_ok _), truncate_zeroExtend2_128, en, e48, hip,
      check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
      write_xmmi_size16_run hz]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn (log_insert_zmms h _)

/-- The store handlers with a memory destination: the low 128 bits of `xmm[reg]` are written to
the 16 bytes at `ea`, then `rip` advances past the displacement. -/
theorem sse_store_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) (op : BitVec 8)
    (f : proc_mode → BitVec 48 → BitVec 48 → BitVec 52 → BitVec 8 → BitVec 8 → BitVec 8 →
      BitVec 8 → SailM Unit)
    (hf : f = x86_movups_movupd_movdqu_op_en_mr ∨ f = x86_movaps_movapd_op_en_mr ∨
      f = x86_movdqa_from_xmm) :
    (f .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 16 σ.mem ea (xmmVal Z (reg_index (_get_modr_m_reg modrm) rex 2#2)) } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have t16 : Int.toNat 16 = 16 := rfl
  have hw := fun seg hs => wme_size16_run h hrip hcea seg hs
    ((Z[(reg_index (_get_modr_m_reg modrm) rex 2#2).toNat]'(by omega)).setWidth 128)
    { mem_ptr? := false }
  rcases hf with rfl | rfl | rfl <;>
  · simp only [x86_movups_movupd_movdqu_op_en_mr, x86_movaps_movapd_op_en_mr,
      x86_movdqa_from_xmm, x86_operand_to_xmm_mem, run_bind, xmmi_size16_run hz,
      select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq, hm3, t16, en, hip,
      hea, check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
      ↓reduceIte, run_pure, alignment_checking_enabled_p_run h, Bool.and_false, zeroExtend128_256,
      hw _ (seg_ok _)]
    exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

end KrakenRefinement.Model.Sse
