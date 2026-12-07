import KrakenRefinement.Model.Lib.AluRR
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage C1 library: 1-byte reads, sign-extended immediates, the ALU group with an immediate

* `rml08_run`, `rme_size1_run`: a 1-byte read (immediate bytes, and byte loads at any address);
* `grp1Chain`, `dispatch_81_raw`, `dispatch_83_raw`, `grp1Chain_eq`: the opcode chain of `81`/`83`,
  which selects the operation by the ModRM `reg` field (`grp1Num`);
* `alu_ei_r_run`: the handler `x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i` with REX.W and
  mod = 11, generic in the operation and in the immediate size, reduced to its last two actions
  (as `alu_eg_rr_run`);
* `logext8`, `logext32`, `bits_loghead64`: the model's sign extension of an imm8/imm32 is
  `BitVec.signExtend 64`;
* `alu83_r_run` (`REX.W 83 /d ib`), `alu81_r_run` (`REX.W 81 /d id`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem rml08_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : Canonical x) (f : Nat → BitVec 8)
    (hmem : σ.mem[memKey x]? = some (f 0)) (rx : String) :
    (rml08 (x.setWidth 48) rx).run σ = .ok (rbAcc 1 f 1) σ := by
  have ht := toInt_setWidth48_of_canonical hc
  have hx := (canonical_iff _).1 hc
  rw [rml08, rb_run 1 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk
    rw [show k = 0 by omega, byteKey_setWidth, BitVec.add_zero]; exact hmem

theorem rme_size1_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : Canonical x) (f : Nat → BitVec 8)
    (hmem : σ.mem[memKey x]? = some (f 0)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (ac : Bool) (kw) :
    (rme_size .Mode_64bit 1 x seg rx ac kw).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) σ := by
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc seg 1 hs,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    BitVec.truncate_eq_setWidth, address_aligned_p, Bool.or_true, Bool.not_true,
    rml08_run h hrip hc f hmem rx]

/-- The opcode chain of the immediate group 1 (`81`, `83`): the ModRM `reg` field selects the
operation (`add or adc sbb and sub xor cmp` = 0 1 2 6 3 4 5 8 in the model's numbering). -/
def grp1Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 0 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 1#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 1 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 2#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 2 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 3#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 6 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 4#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 3 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 5#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 4 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 6#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 5 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 7#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 8 pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_81_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x81#8 modrm sib =
      grp1Chain pm sr tr pf rex 0x81#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_83_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x83#8 modrm sib =
      grp1Chain pm sr tr pf rex 0x83#8 modrm sib := rfl

/-- The model's operation number of the group-1 digit `d`. -/
def grp1Num (d : BitVec 3) : Nat :=
  if d = 0 then 0 else if d = 1 then 1 else if d = 2 then 2 else if d = 3 then 6 else
  if d = 4 then 3 else if d = 5 then 4 else if d = 6 then 5 else 8

theorem grp1Chain_eq (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0) :
    grp1Chain pm sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i (grp1Num (_get_modr_m_reg modrm)) pm sr tr pf
        rex op modrm sib := by
  unfold grp1Chain
  generalize _get_modr_m_reg modrm = d
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hlck, grp1Num]

/-- REX.W, op (`81`/`83`), ModRM with mod = 11, an immediate of `isz` bytes: the E-I handler
(`r/m := r/m ∘ imm`), reduced to its last two actions. `hdisp` is the opcode dispatch for the
ModRM `reg` field (one `rfl` lemma per operation), `hisz` the immediate size the model selects,
`hread` the read of the immediate from the code bytes and `hb` its sign-extended value. -/
theorem alu_ei_r_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (isz : Nat) (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz)
    (hc : ∀ k ≤ 3 + isz, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hebyte : ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) = false)
    (hisz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) rex true
      (pfOf op 1#4) false false false).run σ' = .ok (isz : Int) σ')
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op 1#4) rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr (pfOf op 1#4) rex op
        modrm 0#8)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 3) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (ash_left_int isz 3)
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {a b : BitVec 64} (hb : bits_of_int (loghead_int (ash_left_int 8 3) z) 64 = b)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 n a b f).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (3 + isz)).setWidth 48)).run
        { σ with regs := aluWrite n σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 (by omega) hr2 hcode
    hnrex hvex hevex hmp hns, hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i]
  have hw := rexw_facts rex hr1 hr2
  simp only [hebyte, select_operand_size_rexw hw, hisz,
    check_range_run 1 4 isz (by omega) (by omega), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 3).setWidth 48) 64 =
    pc + BitVec.ofNat 64 3 from hc 3 (by omega), Int.toNat_natCast, hread, hz, run_pure,
    bits_of_int_natCast, add_to_iptr_off σ pc 3 isz (hc 3 (by omega)) (by omega) (hc _ (Nat.le_refl _)),
    truncate_signExtend_49,
    check_instruction_length_ok (3 + isz) (by omega) (canonical_of_offsets hc) (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog := h.log_register_writes
  simp only [e3, hb, show Int.toNat 8 = 8 from rfl, hspec]
  unfold aluWrite
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq,
      show ((8 : Nat) : Int) = 8 from rfl]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, write_rgfi_size8_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- The model's sign extension of an imm8 (`binary_logext 8`) is `toInt`. -/
theorem logext8 (x : BitVec 8) (σ : XState) :
    (binary_logext (ash_left_int ((1 : Nat) : Int) 3)
      (BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 256) 32))).run σ =
      .ok x.toInt σ := by
  have hx := x.isLt
  rw [show ash_left_int ((1 : Nat) : Int) 3 = 8 from rfl]
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (8 : Int)) = true from rfl,
    show ((8 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt, Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  generalize hb : BitVec.extractLsb' 7 1 (BitVec.ofInt 9 (↑x.toNat % 4294967296)) = b
  have hbn : b.toNat = x.toNat / 128 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

/-- The model's sign extension of an imm32 (`binary_logext 32`) is `toInt`. -/
theorem logext32 (x : BitVec 32) (σ : XState) :
    (binary_logext (ash_left_int ((4 : Nat) : Int) 3)
      (BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 256) 32))).run σ =
      .ok x.toInt σ := by
  have hx := x.isLt
  rw [show ash_left_int ((4 : Nat) : Int) 3 = 32 from rfl]
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (32 : Int)) = true from rfl,
    show ((32 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt, Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  generalize hb : BitVec.extractLsb' 31 1 (BitVec.setWidth 33 x) = b
  have hbn : b.toNat = x.toNat / 2147483648 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

omit [SailChoice] in
/-- The model's 64-bit truncation of the sign-extended immediate. -/
theorem bits_loghead64 (z : Int) :
    bits_of_int (loghead_int (ash_left_int 8 3) z) 64 = BitVec.ofInt 64 z := by
  rw [show ash_left_int 8 3 = 64 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

omit [SailChoice] in
/-- Decode facts of the opcodes `81` and `83`. -/
theorem grp1_op_facts {op : BitVec 8} (h : op = 0x81#8 ∨ op = 0x83#8) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = true ∧
    ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) = false := by
  rcases h with rfl | rfl <;> decide

/-- `REX.W 83 /d ib` on a register (mod = 11): the group-1 operation with a sign-extended imm8. -/
theorem alu83_r_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x83#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (f : Nat → BitVec 8) (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (f 0))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a : BitVec 64} {f' : BitVec 32} (hf : σ.regs.get? .rflags = some f')
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 (grp1Num (_get_modr_m_reg modrm)) a
      ((rbAcc 1 f 1).signExtend 64) f').run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 4).setWidth 48)).run
        { σ with regs := (aluWrite (grp1Num (_get_modr_m_reg modrm)) σ.regs
            (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp, hebyte⟩ := grp1_op_facts (.inr rfl)
  exact alu_ei_r_run h hrip 1 (by decide) (by decide) hc hb0 hb1 hb2 hr1 hr2 hmod hcode hnrex
    hvex hevex hmp hebyte (fun σ' => by simp [select_operand_size]) _
    (fun sr tr => by rw [dispatch_83_raw, grp1Chain_eq _ _ _ _ _ _ _ _ (pfOf_lck _ _)])
    (rme_size1_run h hrip (hc 3 (by omega)) f hb3 1 (by decide) _ _ _) (logext8 _)
    (bits_loghead64 _) hf hdst hspec

/-- `REX.W 81 /d id` on a register (mod = 11): the group-1 operation with a sign-extended imm32. -/
theorem alu81_r_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x81#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? = some (f k))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a : BitVec 64} {f' : BitVec 32} (hf : σ.regs.get? .rflags = some f')
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 (grp1Num (_get_modr_m_reg modrm)) a
      ((rbAcc 4 f 4).signExtend 64) f').run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 7).setWidth 48)).run
        { σ with regs := (aluWrite (grp1Num (_get_modr_m_reg modrm)) σ.regs
            (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp, hebyte⟩ := grp1_op_facts (.inl rfl)
  have hw := rexw_facts rex hr1 hr2
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (3 + k) (by omega)
  exact alu_ei_r_run h hrip 4 (by decide) (by decide) hc hb0 hb1 hb2 hr1 hr2 hmod hcode hnrex
    hvex hevex hmp hebyte (fun σ' => by simp [select_operand_size, in_64bit_mode, hw]) _
    (fun sr tr => by rw [dispatch_81_raw, grp1Chain_eq _ _ _ _ _ _ _ _ (pfOf_lck _ _)])
    (rme_size4_run h hrip hci f himm 1 (by decide) _) (logext32 _)
    (bits_loghead64 _) hf hdst hspec

end KrakenRefinement.Model
