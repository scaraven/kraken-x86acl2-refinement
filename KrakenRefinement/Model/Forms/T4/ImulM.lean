import KrakenRefinement.Model.Forms.NarrowImul.Exec
import KrakenRefinement.Model.Forms.MemSrc.ImulRmi

/-!
# Stage T4 (round 3), model side: `imul r16, r/m16` and `imul r16, r/m16, imm`, any operand

The twins of S6's `nimul_rm16_exec_run` and `nimul_rmi16_exec_run`
(`Model/Forms/NarrowImul/Exec.lean`) for an operand read (S5's `OperandRead`; for the immediate
form with the immediate length `isz` as the read's last argument, as S5's
`imul_rmi32_exec_run'`) instead of a register operand at mod = 11. The read consumes `n`
displacement bytes and yields `x` (zero-extended, `hx`); the immediate follows at `pc + L + n`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.Reg32
open KrakenRefinement.Model.AluReg KrakenRefinement.Model.MemSrc

namespace KrakenRefinement.Model.T4

variable [SailChoice]

/-- `imul r16, r/m16` (`66 [REX] 0F AF`) after decode, any operand: `reg := lo16 (x * reg)`, then
CF = OF = (the signed product does not fit in 16 bits), PF AF ZF SF drawn. -/
theorem nimul_rm16m_exec_run {σ : XState} {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm sib : BitVec 8} (hlck : _get_prefixes_lck pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 2 rex modrm sib v n a)
    {x y : BitVec 16} (hx : Sail.BitVec.truncate v 64 = x.setWidth 64)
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
        pf mp rex 0xAF#8 modrm sib).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x y
  rw [dispatch_imulAF]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_imul_op_en_rm, hsz, select_segment_register_pf hseg hadr, hadr, Int.toNat_natCast,
    hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, run_bind, hdst,
    hx, hpr]
  simp only [hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `imul r16, r/m16, imm` (`66 [REX] 6B ib`, `66 [REX] 69 iw`) after decode, any operand: the
operand read yields `x` after `n` displacement bytes, the `isz`-byte immediate at `pc + L + n` is
`b` as the model reads it; `reg := lo16 (x * b)`, the flags as in `nimul_rm16m_exec_run`. -/
theorem nimul_rmi16m_exec_run {σ : XState} {pc : BitVec 64} (L n isz : Nat)
    (hn : n ≤ 4) (hisz4 : isz ≤ 4) (hL : L + n + isz ≤ 15)
    (hc : ∀ k ≤ L + n + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hlck : _get_prefixes_lck pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if (((2 : Nat) : Int) == 2) = true then 2
      else 4) = (isz : Int))
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm)
        (_get_modr_m_mod modrm) sib (BitVec.ofNat 3 isz)).run σ = .ok (v, (n : Int), a) σ)
    {x : BitVec 16} (hx : Sail.BitVec.truncate v 64 = x.setWidth 64)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 (L + n)) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {b : BitVec 16} (hb : bits_of_int (loghead_int (8 *i ((2 : Nat) : Int)) z) 64 = b.setWidth 64)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg modrm) rex 2#2) ((x * b).setWidth 64) rex).run σ =
        .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * b).toInt != x.toInt * b.toInt))
        p a zz s (pc + BitVec.ofNat 64 (L + n + isz)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hci : Canonical (pc + BitVec.ofNat 64 (L + n + isz)) := hc _ (Nat.le_refl _)
  have en' : Sail.BitVec.zeroExtend (BitVec.ofNat 3 n) 48 = BitVec.ofNat 48 n := by
    rw [← bits_of_int_natCast]; exact zeroExtend_bits_of_int_3 (show n < 8 by omega)
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x b
  rw [dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, hsz, hisz, select_segment_register_pf hseg hadr, hadr, Int.toNat_natCast,
    bits_of_int_natCast, hrd _ (seg_ok _), en', add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, hread, hz,
    add_to_iptr_off σ pc (L + n) isz hcn (by omega) hci,
    check_instruction_length_ok (L + n + isz) hL hc0 hci,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb, hx, hpr]
  rw [show bits_of_int ((2 : Nat) : Int) 4 = 2#4 by decide] at hwr
  simp only [hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hci (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.T4
