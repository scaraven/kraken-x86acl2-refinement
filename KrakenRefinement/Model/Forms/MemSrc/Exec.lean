import KrakenRefinement.Model.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.Reg32.Cmov
import KrakenRefinement.Model.Forms.Reg32.Imul
import KrakenRefinement.Model.Forms.Unary2.Mul

/-!
# Stage S5 (`MemSrc`), model side: the handlers with any `r/m` operand

The handlers of the memory-source forms after decode, each stated for the operand read `hrd` of
`x86_operand_from_modr_m_and_sib_bytes` (for every segment the operand can select), which yields
the value `v`, consumes `n` displacement bytes and gives the address `a`. A memory operand
supplies `hrd` through `operand_mem_run` (as `movzx_exec_run` does), a register operand through
`operand_reg_run`, so the lemmas do not depend on the operand kind.

* `movzx64_exec_run`: `REX.W 0F B6/B7 /r` (`movzx r64, r/m8`, `r/m16`), the operand size 8 twin
  of `movzx_exec_run`;
* `cmov64_exec_run'`, `cmov32_exec_run'`: `x86_cmovcc` at operand size 8 and 4 (the source is
  read whatever the condition; at size 4 a false condition still writes the destination's own
  low half, zero-extended);
* `mul64_exec_run'`, `mul32_exec_run'`, `imul1_64_exec_run'`, `imul1_32_exec_run'`: `F7 /4`, `F7 /5`
  (`rdx:rax := rax * src`);
* `imul64_exec_run'`, `imul32_exec_run'`: `0F AF /r` (`dst := dst * src`).

The value read is `Sail.BitVec.truncate v 64`, named `b` by the hypothesis `hb`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluReg
open KrakenRefinement.Model.Unary2

namespace KrakenRefinement.Model.MemSrc

variable [SailChoice]

/-- The operand read of a handler: for every segment the operand can select, the read yields
`v`, `n` displacement bytes and the address `a`, from the bytes after the ModRM/SIB bytes at
`pc + L`. -/
abbrev OperandRead (σ : XState) (pc : BitVec 64) (L : Nat) (rms : Nat) (rex modrm sib : BitVec 8)
    (v : BitVec 512) (n : Nat) (a : BitVec 64) : Prop :=
  ∀ seg : Nat, (seg == 4 || seg == 5) = false →
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms true false seg false
      ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
      sib 0#3).run σ = .ok (v, (n : Int), a) σ

/-! ## Two-byte dispatch with the prefix vector `pfOf 0F pn` -/

theorem dispatch_cmovcc_run {pm sr tr pn mp rex op modrm sib} (h1 : 0x40 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x4F) (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex op modrm sib).run σ =
      (x86_cmovcc pm sr tr (pfOf 0x0F#8 pn) rex op modrm sib).run σ := by
  rw [dispatch_cmovcc _ _ _ _ _ _ _ _ _ h1 h2, pfOf_lck]; simp

theorem dispatch_imulAF_run {pm sr tr pn mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xAF#8 modrm sib).run σ =
      (x86_imul_op_en_rm pm sr tr (pfOf 0x0F#8 pn) rex 0xAF#8 modrm sib).run σ := by
  rw [dispatch_imulAF, pfOf_lck]; simp

/-! ## `movzx r64, r/m8`, `r/m16` -/

/-- `REX.W 0F B6 /r` / `REX.W 0F B7 /r` after decode: the destination gets `v`'s low 64 bits
(the operand read zero-extends the 1 or 2 bytes). -/
theorem movzx64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (op : BitVec 8) (rms : Nat)
    (hrms : (if (op == 0xB6#8) = true then (1 : Int) else 2).toNat = rms)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L rms rex modrm sib v n a) :
    (x86_movzx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (Sail.BitVec.truncate v 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_movzx, run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    hrms, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    select_operand_size_rexw hw, write_rgfi_size8_run _ _ _ h.log_register_writes]
  exact write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact h.log_register_writes)

/-! ## `cmovcc r, r/m` -/

/-- `REX.W 0F 40+cc /r` after decode: the operand is read, then the destination is written with
its low 64 bits when the condition holds. -/
theorem cmov64_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 8 rex modrm sib v n a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (x86_cmovcc .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with
        regs := (if ccHolds (op.setWidth 4) fl then
            gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
              (Sail.BitVec.truncate v 64)
          else σ.regs).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  simp only [x86_cmovcc, run_bind, select_operand_size_rexw hw,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (8 : Int).toNat = 8 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.reduceBEq]
    exact write_iptr_run hcn hlog
  · simp only [↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
    exact write_iptr_run hcn
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `[REX] 0F 40+cc /r` (no REX.W, no `66`) after decode: the operand is read; the destination
gets the operand's low half when the condition holds, else its own low half, zero-extended. -/
theorem cmov32_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 4 rex modrm sib v n a)
    {y : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (x86_cmovcc .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((if ccHolds (op.setWidth 4) fl then (Sail.BitVec.truncate v 64).setWidth 32
              else y.setWidth 32).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  simp only [x86_cmovcc, run_bind, select_operand_size_norexw hw hopr,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, run_bind, Int.reduceBEq, in_64bit_mode,
      Bool.true_and, rgfi_size4_run, hdst, write_rgfi_size4_run _ _ _ hlog]
    have e : ((Sail.BitVec.zeroExtend (loghead_bits 32 ((y.setWidth 32).setWidth 64)) 64).setWidth
        32).setWidth 64 = (y.setWidth 32).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.zeroExtend, loghead_bits, sail_mask, Sail.BitVec.truncate,
        Sail.BitVec.length]
    rw [e]
    exact write_iptr_run hcn
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)
  · simp only [↓reduceIte, write_rgfi_size4_run _ _ _ hlog, run_bind]
    exact write_iptr_run hcn
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-! ## `mul`, one-operand `imul` -/

/-- `REX.W F7 /4` after decode: `rdx:rax := rax * b` (unsigned), `b` the operand's low 64 bits. -/
theorem mul64_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hreg : _get_modr_m_reg modrm = 4#3) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {x : BitVec 64} (hrax : gprGet? σ.regs .rax = some x)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 8 rex modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF7#8 modrm sib).run σ = .ok ()
      (mulPost σ (x * b) (mulHi64 x b) f (bool_to_bits (mulHi64 x b != 0)) p a z s
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  rw [AluImm.dispatch_F7_raw, grp3_mul _ _ _ _ _ _ _ _ hlck hreg]
  simp only [x86_mul, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (8 : Int).toNat = 8 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size8_run, regOfIdx_rax, hrax, hb,
    mul_spec_8_eq]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx]
  exact mul_if_tail h hf hcn

/-- `F7 /4` (no REX.W, no `66`) after decode: `edx:eax := eax * b` (unsigned, both halves
zero-extended), `b` the operand's low 64 bits (of which the low 32 count). -/
theorem mul32_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hreg : _get_modr_m_reg modrm = 4#3) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {x : BitVec 64} (hrax : gprGet? σ.regs .rax = some x)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 4 rex modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF7#8 modrm sib).run σ = .ok ()
      (mulPost σ ((x.setWidth 32 * b.setWidth 32).setWidth 64)
        ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64) f
        (bool_to_bits ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64 != 0)) p a z s
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  rw [AluImm.dispatch_F7_raw, grp3_mul _ _ _ _ _ _ _ _ hlck hreg]
  simp only [x86_mul, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_norexw hw hopr, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, regOfIdx_rax, hrax, hb,
    mul_spec_4_eq, setWidth_32_64_32]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx, setWidth_64_32_64, setWidth_64_32_64]
  exact mul_if_tail h hf hcn

/-- `REX.W F7 /5` after decode: `rdx:rax := rax * b` (signed), `b` the operand's low 64 bits. -/
theorem imul1_64_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hreg : _get_modr_m_reg modrm = 5#3) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {x : BitVec 64} (hrax : gprGet? σ.regs .rax = some x)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 8 rex modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF7#8 modrm sib).run σ = .ok ()
      (mulPost σ (x * b) (imulHi64 x b) f
        (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)) p a z s
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  rw [AluImm.dispatch_F7_raw, grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg]
  obtain ⟨pr, hpr⟩ := imul_spec_8_eq' x b
  simp only [x86_imul_op_en_m, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (8 : Int).toNat = 8 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size8_run, regOfIdx_rax, hrax, hb, hpr]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx]
  have hf' : (gprSet (gprSet σ.regs .rax (x * b)) .rdx (imulHi64 x b)).get? .rflags = some f := by
    rw [rflags_gprSet, rflags_gprSet]; exact hf
  rw [readReg_run' .rflags]
  simp only [hf']
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `F7 /5` (no REX.W, no `66`) after decode: `edx:eax := eax * b` (signed, both halves
zero-extended). -/
theorem imul1_32_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hreg : _get_modr_m_reg modrm = 5#3) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {x : BitVec 64} (hrax : gprGet? σ.regs .rax = some x)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 4 rex modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF7#8 modrm sib).run σ = .ok ()
      (mulPost σ ((x.setWidth 32 * b.setWidth 32).setWidth 64)
        ((imulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64) f
        (bool_to_bits ((x.setWidth 32 * b.setWidth 32).toInt !=
          (x.setWidth 32).toInt * (b.setWidth 32).toInt)) p a z s
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  rw [AluImm.dispatch_F7_raw, grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg]
  obtain ⟨pr, hpr⟩ := Unary2.imul_spec_4_eq ((x.setWidth 32).setWidth 64) b
  simp only [setWidth_32_64_32] at hpr
  simp only [x86_imul_op_en_m, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_norexw hw hopr, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, regOfIdx_rax, hrax, hb, hpr]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx, setWidth_64_32_64, setWidth_64_32_64]
  have hf' : (gprSet (gprSet σ.regs .rax ((x.setWidth 32 * b.setWidth 32).setWidth 64)) .rdx
      ((imulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64)).get? .rflags = some f := by
    rw [rflags_gprSet, rflags_gprSet]; exact hf
  rw [readReg_run' .rflags]
  simp only [hf']
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-! ## Two-operand `imul r, r/m` -/

/-- `REX.W 0F AF /r` after decode: `dst := b * dst` (signed, low 64 bits), CF = OF = overflow,
PF AF ZF SF drawn. -/
theorem imul64_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 8 rex modrm sib v n a)
    {b y : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (x86_imul_op_en_rm .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex
        0xAF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            (b * y)).insert .rflags
              (updFlags fl (bool_to_bits ((b * y).toInt != b.toInt * y.toInt)) p a z s
                (bool_to_bits ((b * y).toInt != b.toInt * y.toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := imul_spec_8_eq b y
  simp only [x86_imul_op_en_rm, run_bind, select_operand_size_rexw hw,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (8 : Int).toNat = 8 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size8_run, hdst, hb, he,
    write_rgfi_size8_run _ _ _ hlog]
  rw [readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `[REX] 0F AF /r` (no REX.W, no `66`) after decode: `dst := b * dst` at 32 bits,
zero-extended. -/
theorem imul32_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 4 rex modrm sib v n a)
    {b y : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (x86_imul_op_en_rm .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex
        0xAF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((b.setWidth 32 * y.setWidth 32).setWidth 64)).insert .rflags
              (updFlags fl (bool_to_bits ((b.setWidth 32 * y.setWidth 32).toInt !=
                  (b.setWidth 32).toInt * (y.setWidth 32).toInt)) p a z s
                (bool_to_bits ((b.setWidth 32 * y.setWidth 32).toInt !=
                  (b.setWidth 32).toInt * (y.setWidth 32).toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := Reg32.imul_spec_4_eq b ((y.setWidth 32).setWidth 64)
  have e32 : ((y.setWidth 32).setWidth 64).setWidth 32 = y.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e32] at he
  simp only [x86_imul_op_en_rm, run_bind, select_operand_size_norexw hw hopr,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, hdst, hb, he,
    write_rgfi_size4_run _ _ _ hlog]
  have e64 : ((b.setWidth 32 * y.setWidth 32).setWidth 64).setWidth 32 =
      b.setWidth 32 * y.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [e64, readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcn (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.MemSrc
