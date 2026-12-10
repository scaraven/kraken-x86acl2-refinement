import KrakenRefinement.Model.Forms.NarrowMul.Exec
import KrakenRefinement.Model.Forms.MemSrc.Exec

/-!
# Stage T4 (round 3), model side: one-operand `mul`/`imul` at operand size 1 or 2, any operand

The twins of S6's `nmul8_exec_run` … (`Model/Forms/NarrowMul/Exec.lean`) for an operand read
`hrd` (S5's `OperandRead`) instead of a register operand at mod = 11: the read consumes `n`
displacement bytes, so `rip` ends at `pc + (L + n)`. The value read is `y`, zero-extended
(`hb`). A memory operand supplies `hrd` through `operand_mem_run` and `rme_size1_run` /
`rme_size2_run`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Model.NarrowMul

namespace KrakenRefinement.Model.T4

variable [SailChoice]

/-- `mul r/m8` (`F6 /4`) after decode, any operand: `ax := al * y`, then the flag tail. -/
theorem nmul8m_exec_run {σ : XState} {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((1 : Nat) : Int) σ')
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_mul .Mode_64bit sr tr pf rex op modrm sib)
    {x y : BitVec 8}
    (hax : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 1 rex modrm sib v n a)
    (hb : Sail.BitVec.truncate v 64 = y.setWidth 64)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size 0x2#4 0x0#4 ((BitVec.ofNat 16 (x.toNat * y.toNat)).setWidth 64)
      rex).run σ = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((BitVec.ofNat 8 (x.toNat * y.toNat / 2 ^ 8)).setWidth 64 != 0))
        p a z s (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  rw [hdisp]
  simp only [run_bind, x86_mul, hsz, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    Int.toNat_natCast, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    hax, hb, mul_spec_1_eq, setWidth_trunc _ (show 16 ≤ 64 by decide)]
  rw [show ((1 : Nat) : Int) = 1 from rfl]
  simp only [run_bind, hwr]
  exact nmul_if_tail hf hlog _ hcn

/-- `imul r/m8` (`F6 /5`) after decode, any operand. -/
theorem nimul8m_exec_run {σ : XState} {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((1 : Nat) : Int) σ')
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm sib)
    {x y : BitVec 8}
    (hax : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 1 rex modrm sib v n a)
    (hb : Sail.BitVec.truncate v 64 = y.setWidth 64)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size 0x2#4 0x0#4 ((BitVec.ofInt 16 (x.toInt * y.toInt)).setWidth 64)
      rex).run σ = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  obtain ⟨hi, hpr⟩ := imul_spec_1_eq x y
  rw [hdisp]
  simp only [run_bind, x86_imul_op_en_m, hsz, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, Int.toNat_natCast, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, hax, hb, hpr,
    setWidth_trunc _ (show 16 ≤ 64 by decide)]
  rw [show ((1 : Nat) : Int) = 1 from rfl]
  simp only [run_bind, hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `mul r/m16` (`66 F7 /4`) after decode, any operand: `ax := lo`, `dx := hi` of `ax * y`. -/
theorem nmul16m_exec_run {σ : XState} {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((2 : Nat) : Int) σ')
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_mul .Mode_64bit sr tr pf rex op modrm sib)
    {x y : BitVec 16}
    (hax : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 2 rex modrm sib v n a)
    (hb : Sail.BitVec.truncate v 64 = y.setWidth 64)
    {R1 R : Std.ExtDHashMap Register RegisterType}
    (hwr1 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 ((x * y).setWidth 64)
      rex).run σ = .ok () { σ with regs := R1 })
    (hwr2 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x2#4
      ((BitVec.ofNat 16 (x.toNat * y.toNat / 2 ^ 16)).setWidth 64) rex).run { σ with regs := R1 } =
        .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      (nmulPost σ R f
        (bool_to_bits ((BitVec.ofNat 16 (x.toNat * y.toNat / 2 ^ 16)).setWidth 64 != 0))
        p a z s (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  rw [hdisp]
  simp only [run_bind, x86_mul, hsz, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    Int.toNat_natCast, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    hax, hb, mul_spec_2_eq]
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hwr1 hwr2 ⊢
  simp only [hwr1, hwr2]
  exact nmul_if_tail hf hlog _ hcn

/-- `imul r/m16` (`66 F7 /5`) after decode, any operand. -/
theorem nimul16m_exec_run {σ : XState} {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((2 : Nat) : Int) σ')
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm sib)
    {x y : BitVec 16}
    (hax : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 2 rex modrm sib v n a)
    (hb : Sail.BitVec.truncate v 64 = y.setWidth 64)
    {R1 R : Std.ExtDHashMap Register RegisterType}
    (hwr1 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 ((x * y).setWidth 64)
      rex).run σ = .ok () { σ with regs := R1 })
    (hwr2 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x2#4
      ((imulHi16 x y).setWidth 64) rex).run { σ with regs := R1 } = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x y
  rw [hdisp]
  simp only [run_bind, x86_imul_op_en_m, hsz, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, Int.toNat_natCast, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, hax, hb, hpr]
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hwr1 hwr2 ⊢
  simp only [hwr1, hwr2]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.T4
