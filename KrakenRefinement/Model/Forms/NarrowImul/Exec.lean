import KrakenRefinement.Model.Forms.NarrowMul.Exec
import KrakenRefinement.Model.Forms.Reg32.Imul

/-!
# Stage S6 (`NarrowImul`), model side: two- and three-operand `imul` at operand size 2

`x86_imul_op_en_rm` (`66 [REX] 0F AF /r`) and `x86_imul_op_en_rmi` (`66 [REX] 6B /r ib`,
`66 [REX] 69 /r iw`) at mod = 11 after decode, with the operand size, the register reads, the
immediate read and the destination write as hypotheses (as `NarrowMul`'s handlers):
* `nimul_rm16_exec_run`: the destination (ModRM `reg`) := the low 16 bits of `rm * reg`;
* `nimul_rmi16_exec_run`: the destination := the low 16 bits of `rm * imm`.
Then CF := OF := the overflow bit (`imul_spec_2_eq`), PF AF ZF SF drawn (`undef_flg`), `rip`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.Reg32
open KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.NarrowImul

variable [SailChoice]

/-- `imul r16, r/m16` (`66 [REX] 0F AF`) at mod = 11 after decode: `reg := lo16 (rm * reg)`, then
CF = OF = (the signed product does not fit in 16 bits), PF AF ZF SF drawn. -/
theorem nimul_rm16_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm : BitVec 8} (hlck : _get_prefixes_lck pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    {x y : BitVec 16}
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (x.setWidth 64) σ)
    (hdst : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg modrm) rex 2#2) rex).run σ = .ok (y.setWidth 64) σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg modrm) rex 2#2) ((x * y).setWidth 64) rex).run σ =
        .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex 0xAF#8 modrm 0#8).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 L) cs) := by
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x y
  rw [dispatch_imulAF]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_imul_op_en_rm, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hdst, trunc_zext512,
    hpr]
  simp only [hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc L (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `imul r16, r/m16, imm` (`66 [REX] 6B ib`, `66 [REX] 69 iw`) at mod = 11 after decode (`L`
bytes up to and including the ModRM byte, then `isz` immediate bytes): `reg := lo16 (rm * b)`
with `b` the immediate as the model reads it, then the flags as in `nimul_rm16_exec_run`. -/
theorem nimul_rmi16_exec_run {σ : XState} {pc : BitVec 64} (L isz : Nat)
    (hisz4 : isz ≤ 4) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hlck : _get_prefixes_lck pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if (((2 : Nat) : Int) == 2) = true then 2
      else 4) = (isz : Int))
    (hmod : _get_modr_m_mod modrm = 3#2)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {x b : BitVec 16} (hb : bits_of_int (loghead_int (8 *i ((2 : Nat) : Int)) z) 64 = b.setWidth 64)
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (x.setWidth 64) σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg modrm) rex 2#2) ((x * b).setWidth 64) rex).run σ =
        .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * b).toInt != x.toInt * b.toInt))
        p a zz s (pc + BitVec.ofNat 64 (L + isz)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x b
  rw [dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, hsz, hisz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL, hread, hz, bits_of_int_natCast,
    add_to_iptr_off σ pc L isz hcL (by omega) (hc _ (Nat.le_refl _)),
    check_instruction_length_ok (L + isz) hL hc0 (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb, trunc_zext512, hpr]
  rw [show bits_of_int ((2 : Nat) : Int) 4 = 2#4 by decide] at hwr
  simp only [hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.NarrowImul
