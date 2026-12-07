import KrakenRefinement.Model.EffAddr
import KrakenRefinement.Model.Decode

/-!
# SIB addressing: decode of the SIB byte and `[base + index*scale + disp8/disp32]`

Every `[rsp + disp]` operand needs a SIB byte (r/m = 100 selects SIB), so these lemmas cover the
stack-relative accesses that dominate compiled code. Index 0b100 without REX.X means no index
(`SibIndex`). The mod = 00 forms (no displacement, and base 0b101 meaning disp32 without base) are
not covered.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

theorem bits_of_int_sib (base idx c : BitVec 64) (s : BitVec 2) :
    bits_of_int (base.toInt + ash_left_int idx.toInt (BitVec.toNatInt s).toNat + c.toInt) 64 =
      base + (idx <<< s.toNat) + c := by
  simp only [bits_of_int_eq, ash_left_int, Sail.BitVec.toNatInt, BitVec.ofInt_add, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow]
  congr 2
  have := s.isLt
  obtain h | h | h | h : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 := (by omega) <;>
    rw [h] <;> rfl

/-- The SIB index operand: the register `reg_index index rex.x`, except that index `0b100`
without REX.X means no index. -/
def SibIndex (regs : Std.ExtDHashMap Register RegisterType) (rex sib : BitVec 8) (idx : BitVec 64) :
    Prop :=
  (reg_index (_get_sib_index sib) rex 1#2 = 4#4 ∧ idx = 0) ∨
    (reg_index (_get_sib_index sib) rex 1#2 ≠ 4#4 ∧
      gprGet? regs (regOfIdx (reg_index (_get_sib_index sib) rex 1#2)) = some idx)

/-- Orientation check: SIB byte 0x24 under REX.W (`[rsp + disp]`) has base rsp and no index;
SIB 0x88 under REX.WB (0x49) has base r8, index rcx, scale 4. -/
example : reg_index (_get_sib_index 0x24#8) 0x48#8 1#2 = 4#4 ∧
    regOfIdx (reg_index (_get_sib_base 0x24#8) 0x48#8 0#2) = .rsp ∧
    regOfIdx (reg_index (_get_sib_base 0x88#8) 0x49#8 0#2) = .r8 ∧
    regOfIdx (reg_index (_get_sib_index 0x88#8) 0x49#8 1#2) = .rcx ∧
    (_get_sib_scale 0x88#8).toNat = 2 := by
  decide

variable [SailChoice]

/-- Fetch and decode of REX, a one-byte opcode with ModRM, and a SIB byte: the step is the
opcode's execution with `temp_rip` after the SIB byte. -/
theorem fde_rex_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hs : x86_decode_sib_p modrm false = true) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 4).setWidth 48)
        (pfOf op 1#4) rex op modrm sib).run σ := by
  have hc0 : Canonical pc := by simpa using hc 0 (by omega)
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 1#4, rex) σ := by
    rw [get_prefixes, get_prefixes_rex_run h hrip hc0 (by simpa using hc 1 (by omega)) hb0 hr1 hr2 1024 (by decide) 15 (by decide) (by decide),
      get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (1#4) : Int) = ((2 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 2 hc0 (by decide) (hc 2 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and, Bool.or_self,
    run_pure, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 2) hb2,
    add_to_iptr_off σ pc 2 1 (hc 2 (by omega)) (by decide) (hc 3 (by omega)), Nat.reduceAdd,
    select_address_size, pfOf_adr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hs]
  simp only [run_bind, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 3) hb3,
    add_to_iptr_off σ pc 3 1 (hc 3 (by omega)) (by decide) (hc 4 (by omega)), Nat.reduceAdd, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 4#64).setWidth 48)
    (pfOf op 1#4) rex op modrm sib).run σ <;> rfl


theorem sib_index_run {σ : XState} {rex sib : BitVec 8} {idx : BitVec 64}
    (hidx : SibIndex σ.regs rex sib idx) :
    (if eq_bits_nat (reg_index (_get_sib_index sib) rex 1#2) 4 = true then (pure 0#64 : SailM _)
      else rgfi (BitVec.toNatInt (reg_index (_get_sib_index sib) rex 1#2))).run σ = .ok idx σ := by
  unfold SibIndex at hidx
  generalize reg_index (_get_sib_index sib) rex 1#2 = ix at hidx ⊢
  rcases hidx with ⟨rfl, rfl⟩ | ⟨hne, hg⟩
  · rfl
  · have : eq_bits_nat ix 4 = false := by
      have : ix.toNat ≠ 4 := fun e => hne (BitVec.eq_of_toNat_eq e)
      simp [eq_bits_nat, BitVec.toNatInt]; omega
    have hrg := rgfi_run ix σ
    rw [hg] at hrg
    simp only [this, Bool.false_eq_true, ↓reduceIte, hrg]

/-- `[base + index*scale + disp8]` (ModRM mod = 01, r/m = 100, SIB byte `sib`); `x` is the
address of the displacement byte. -/
theorem effaddr_sib_disp8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x) {d : BitVec 8}
    (hd : σ.mem[memKey x]? = some d) (rex sib : BitVec 8) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex 4#3 1#2 sib 0#3).run σ =
      .ok (base + (idx <<< (_get_sib_scale sib).toNat) + d.signExtend 64, 1) σ := by
  have hx' : Sail.BitVec.signExtend (x.setWidth 48) 64 = x := hx
  have hrg := rgfi_run (reg_index (_get_sib_base sib) rex 0#2) σ
  rw [hbase] at hrg
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, x86_effective_addr_from_sib,
    rime_size1_run h hrip hx hd, hrg, hx', sib_index_run hidx]
  simp only [Sail.BitVec.signExtend, bits_of_int_sib]

/-- `[base + index*scale + disp32]` (ModRM mod = 10, r/m = 100, SIB byte `sib`); `x` is the
address of the first displacement byte. -/
theorem effaddr_sib_disp32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hd : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k))
    (rex sib : BitVec 8) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex 4#3 2#2 sib 0#3).run σ =
      .ok (base + (idx <<< (_get_sib_scale sib).toNat) + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hx0 : Canonical x := by simpa using hx 0 (by omega)
  have hx' : Sail.BitVec.signExtend (x.setWidth 48) 64 = x := hx0
  have hrg := rgfi_run (reg_index (_get_sib_base sib) rex 0#2) σ
  rw [hbase] at hrg
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, x86_effective_addr_from_sib,
    rime_size4_run h hrip hx f hd 1 (by decide) ":X", hrg, hx', sib_index_run hidx]
  simp only [Sail.BitVec.signExtend, bits_of_int_sib]

end KrakenRefinement.Model
