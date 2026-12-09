import KrakenRefinement.Model.Forms.MemSrc.Exec

/-!
# Stage S5 (`MemSrc`), model side: `imul r, r/m, imm` with any `r/m` operand

* `effective_addr_nib`: the immediate-length argument of `x86_effective_addr` matters only for a
  rip-relative operand (mod = 00, r/m = 101), so any other operand may be read at `0#3`;
* `imul_rmi64_exec_run'`, `imul_rmi32_exec_run'`: `[REX] 69 /r id` and `[REX] 6B /r ib`
  (`x86_imul_op_en_rmi`) after decode, from the operand read `hrd` (which consumes `n`
  displacement bytes and yields `v`), the immediate read at `pc + L + n`: the destination gets
  `src * imm` (at 32 bits zero-extended), CF = OF = overflow, PF AF ZF SF drawn. The
  memory-operand twins of `imul_rmi64_exec_run` and `imul_rmi32_exec_run` (`Reg32/Imul.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.MemSrc

variable [SailChoice]

/-- The immediate-length argument of `x86_effective_addr` is used only for a rip-relative
operand. -/
theorem effective_addr_nib (p4 : Bool) (tr : BitVec 48) (rex : BitVec 8) (rm : BitVec 3)
    (md : BitVec 2) (sib : BitVec 8) (k : BitVec 3) (h : md = 0#2 → rm ≠ 5#3) :
    x86_effective_addr .Mode_64bit p4 tr rex rm md sib k =
      x86_effective_addr .Mode_64bit p4 tr rex rm md sib 0#3 := by
  simp only [x86_effective_addr, x86_effective_addr_32_64]
  by_cases h0 : md = 0#2
  · subst h0
    have h5 : eq_bits_nat rm 5 = false := by
      have := h rfl; simp only [eq_bits_nat]; revert this; generalize rm = r; decide +revert
    simp [h5]
  · have h0' : eq_bits_nat md 0 = false := by
      simp only [eq_bits_nat]; revert h0; generalize md = r; decide +revert
    simp [h0']

/-- `operand_mem_run` with any immediate-length argument, for a memory operand that is not
rip-relative. -/
theorem operand_mem_run_nib {σ : XState} (h : UserMode64 σ) (rms seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) (k : BitVec 3)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit rms ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib k).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, effective_addr_nib _ _ _ _ _ _ k hnr, hea, alignment_checking_enabled_p_run h,
    Bool.and_false, hr]

/-- `REX.W 69 /r id` / `REX.W 6B /r ib` after decode: the operand read `hrd` yields `v` (named
`x` by `hx`) after `n` displacement bytes, the `isz`-byte immediate at `pc + L + n` is the
sign-extended `b`; `dst := x * b`, CF = OF = overflow, PF AF ZF SF drawn. -/
theorem imul_rmi64_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n isz : Nat)
    (hn : n ≤ 4) (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + n + isz ≤ 15)
    (hc : ∀ k ≤ L + n + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if ((8 : Int) == 2) = true then 2
      else 4) = (isz : Int))
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm)
        (_get_modr_m_mod modrm) sib (BitVec.ofNat 3 isz)).run σ = .ok (v, (n : Int), a) σ)
    {x : BitVec 64} (hx : Sail.BitVec.truncate v 64 = x)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 (L + n)) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {b : BitVec 64} (hb : bits_of_int (loghead_int (8 *i 8) z) 64 = b)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            (x * b)).insert .rflags
              (updFlags fl (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)) p a zz s
                (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + n + isz))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hci : Canonical (pc + BitVec.ofNat 64 (L + n + isz)) := hc _ (Nat.le_refl _)
  have en' : Sail.BitVec.zeroExtend (BitVec.ofNat 3 n) 48 = BitVec.ofNat 48 n := by
    rw [← bits_of_int_natCast]; exact zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := imul_spec_8_eq x b
  rw [Reg32.dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, select_operand_size_rexw hw, hisz, select_segment_register_pf hseg hadr,
    hadr, Int.toNat_natCast, bits_of_int_natCast, hrd _ (seg_ok _), en',
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, hread, hz, bits_of_int_natCast,
    add_to_iptr_off σ pc (L + n) isz hcn (by omega) hci,
    check_instruction_length_ok (L + n + isz) hL hc0 hci,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb, hx,
    show Int.toNat 8 = 8 from rfl, he, write_rgfi_size8_run _ _ _ hlog]
  rw [readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hci (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `[REX] 69 /r id` / `[REX] 6B /r ib` (no REX.W, no `66`) after decode: as
`imul_rmi64_exec_run'` at 32 bits, the product zero-extended. -/
theorem imul_rmi32_exec_run' {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n isz : Nat)
    (hn : n ≤ 4) (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + n + isz ≤ 15)
    (hc : ∀ k ≤ L + n + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if ((4 : Int) == 2) = true then 2
      else 4) = (isz : Int))
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm)
        (_get_modr_m_mod modrm) sib (BitVec.ofNat 3 isz)).run σ = .ok (v, (n : Int), a) σ)
    {x : BitVec 64} (hx : Sail.BitVec.truncate v 64 = x)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 (L + n)) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {b : BitVec 32} (hb : bits_of_int (loghead_int (8 *i 4) z) 64 = b.setWidth 64)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((x.setWidth 32 * b).setWidth 64)).insert .rflags
              (updFlags fl
                (bool_to_bits ((x.setWidth 32 * b).toInt != (x.setWidth 32).toInt * b.toInt))
                p a zz s
                (bool_to_bits ((x.setWidth 32 * b).toInt != (x.setWidth 32).toInt * b.toInt)))
            ).insert
          .rip (pc + BitVec.ofNat 64 (L + n + isz))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hci : Canonical (pc + BitVec.ofNat 64 (L + n + isz)) := hc _ (Nat.le_refl _)
  have en' : Sail.BitVec.zeroExtend (BitVec.ofNat 3 n) 48 = BitVec.ofNat 48 n := by
    rw [← bits_of_int_natCast]; exact zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := Reg32.imul_spec_4_eq x (b.setWidth 64)
  have eb : (b.setWidth 64).setWidth 32 = b := by apply BitVec.eq_of_toNat_eq; simp
  rw [eb] at he
  rw [Reg32.dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, select_operand_size_norexw hw hopr, hisz,
    select_segment_register_pf hseg hadr,
    hadr, Int.toNat_natCast, bits_of_int_natCast, hrd _ (seg_ok _), en',
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, hread, hz,
    add_to_iptr_off σ pc (L + n) isz hcn (by omega) hci,
    check_instruction_length_ok (L + n + isz) hL hc0 hci,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb, hx,
    show Int.toNat 4 = 4 from rfl, he, write_rgfi_size4_run _ _ _ hlog]
  have e64 : ((x.setWidth 32 * b).setWidth 64).setWidth 32 = x.setWidth 32 * b := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e64, readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hci (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.MemSrc

