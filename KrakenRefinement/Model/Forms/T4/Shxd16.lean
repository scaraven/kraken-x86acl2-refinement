import KrakenRefinement.Model.Forms.T4.Shxd16Spec
import KrakenRefinement.Model.Forms.Shift2.Shxd
import KrakenRefinement.Model.Forms.NarrowShift.Grp2

/-!
# Stage T4 (round 3): the `shld`/`shrd` handler on a 16-bit register

`x86_shld_shrd` (`66 [REX] 0F A4/AC /r ib`, `66 [REX] 0F A5/AD /r`) at mod = 11 after decode
(from `two_byte_opcode_execute`, as `NarrowImul.decode_66_0f` reaches it), operand size 2, the
count masked to 5 bits, for every result of the spec `(res, u, out, undef)`:
* `u = false` (counts 0..16): the run writes the flags and `res`'s low 16 bits into the register;
* `u = true` (counts 17..31): the handler first draws `undef_read`, so the run continues from the
  state with the advanced choice state, and the register gets the draw's low 16 bits.
Both are stated as one existential (`cs0`, `v`): the run equals the flag-and-register write of `v`
from `σ` with choice state `cs0`, and `u = false` fixes `v = res` and `cs0 = σ.choiceState`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowShift

namespace KrakenRefinement.Model.T4

variable [SailChoice]

set_option hygiene false in
/-- The model's handler up to the result draw (`66 0F A4/AC /r ib`, mod = 11). -/
local macro "shxd16_ib_simp" : tactic => `(tactic| (
  simp only [hd, run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_shld_shrd, select_operand_size_66 hw hopr,
    check_range_run 2 8 2 (by decide) (by decide), select_segment_register_pf hseg hadr, hmod]
  simp +decide only [operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte]
  simp only [hz, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL),
    Nat.add_zero, rgfi_size2_run, hsrc,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L from hcL,
    rme_size1_run h hrip hcL (fun _ => ib) hb3 1 (by decide),
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL hc0 hcL1, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, readReg_run hf, hw, trunc_zext_a16, count_mask31, rbAcc_one,
    show Int.toNat 2 = 2 from rfl]
  simp only [hspec, x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((2 : Nat) : Int) = 2 from rfl]))

/-- `66 [REX] 0F A4/AC /r ib` on a 16-bit register (mod = 11, no REX.W) after decode. -/
theorem shxd16_ib_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {mp rex modrm ib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {res : BitVec 64} {u : Bool} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 2 ((a.setWidth 16).setWidth 64) ((b.setWidth 16).setWidth 64)
      ((ib.setWidth 5).setWidth 6) fl).run σ' = .ok (res, u, out, undef) σ') :
    ∃ (cs0 : SailChoice.src.α) (v : BitVec 64), (u = false → v = res ∧ cs0 = σ.choiceState) ∧
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex (shxdOpc l true) modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow16 a (v.setWidth 16)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run
        { σ with choiceState := cs0 } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hd := dispatch_shxd l true
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have hlog := h.log_register_writes
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hd hspec ⊢ <;>
  cases u
  all_goals first
    | refine ⟨σ.choiceState, res, fun _ => ⟨rfl, rfl⟩, ?_⟩
      shxd16_ib_simp
      simp only [↓reduceIte, Bool.false_eq_true, run_pure, bits_toNatInt64]
      have hw2 := wur_write2_run hlog hf out undef _ (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
        (sail_mask 64 (trunc (Int.toNat 2) res)) 128) 64) rex hdst
        (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48))
      simp only [run_bind, trunc_mask_res16] at hw2
      exact hw2
    | refine ⟨undefNext σ, bits_of_int ((SailChoice.src.choose Sail.Primitive.nat σ.choiceState :
        Nat) : Int) 64, fun h => absurd h (by decide), ?_⟩
      shxd16_ib_simp
      simp only [run_bind, undef_read, undef_read_logic, undefined_nat_run, run_pure]
      have hw2 := wur_write2_run (σ := { σ with choiceState := undefNext σ }) hlog hf out undef _
        (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2)
          (bits_of_int ((SailChoice.src.choose Sail.Primitive.nat σ.choiceState : Nat) : Int)
            64))) 128) 64) rex hdst
        (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48))
      simp only [run_bind, trunc_mask_res16] at hw2
      exact hw2

set_option hygiene false in
/-- The model's handler up to the result draw (`66 0F A5/AD /r`, mod = 11). -/
local macro "shxd16_cl_simp" : tactic => `(tactic| (
  simp only [hd, run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_shld_shrd, select_operand_size_66 hw hopr,
    check_range_run 2 8 2 (by decide) (by decide), select_segment_register_pf hseg hadr, hmod]
  simp +decide only [operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte]
  simp only [hz, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL),
    Nat.add_zero, rgfi_size2_run, hsrc,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_pure, readReg_run hf, hw, trunc_zext_a16, count_mask31, cl_count6,
    show Int.toNat 2 = 2 from rfl]
  simp only [hspec, x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((2 : Nat) : Int) = 2 from rfl]))

/-- `66 [REX] 0F A5/AD /r` on a 16-bit register (mod = 11, no REX.W) after decode: count `cl`. -/
theorem shxd16_cl_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {mp rex modrm : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {c : BitVec 64} (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {u : Bool} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 2 ((a.setWidth 16).setWidth 64) ((b.setWidth 16).setWidth 64)
      ((c.setWidth 5).setWidth 6) fl).run σ' = .ok (res, u, out, undef) σ') :
    ∃ (cs0 : SailChoice.src.α) (v : BitVec 64), (u = false → v = res ∧ cs0 = σ.choiceState) ∧
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex (shxdOpc l false) modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow16 a (v.setWidth 16)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run
        { σ with choiceState := cs0 } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  have hd := dispatch_shxd l false
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have hlog := h.log_register_writes
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hd hspec ⊢ <;>
  cases u
  all_goals first
    | refine ⟨σ.choiceState, res, fun _ => ⟨rfl, rfl⟩, ?_⟩
      shxd16_cl_simp
      simp only [↓reduceIte, Bool.false_eq_true, run_pure, bits_toNatInt64]
      have hw2 := wur_write2_run hlog hf out undef _ (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
        (sail_mask 64 (trunc (Int.toNat 2) res)) 128) 64) rex hdst
        (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
      simp only [run_bind, trunc_mask_res16] at hw2
      exact hw2
    | refine ⟨undefNext σ, bits_of_int ((SailChoice.src.choose Sail.Primitive.nat σ.choiceState :
        Nat) : Int) 64, fun h => absurd h (by decide), ?_⟩
      shxd16_cl_simp
      simp only [run_bind, undef_read, undef_read_logic, undefined_nat_run, run_pure]
      have hw2 := wur_write2_run (σ := { σ with choiceState := undefNext σ }) hlog hf out undef _
        (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2)
          (bits_of_int ((SailChoice.src.choose Sail.Primitive.nat σ.choiceState : Nat) : Int)
            64))) 128) 64) rex hdst
        (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
      simp only [run_bind, trunc_mask_res16] at hw2
      exact hw2

end KrakenRefinement.Model.T4
