import KrakenRefinement.Model.Forms.NarrowMem.Decode
import KrakenRefinement.Model.Lib.Zmm

/-!
# E10 legacy SSE, model side: prefixes, decode and the exception check

The legacy SSE forms of A-SSE (EXTEND-ABC §1.3) are `[pre] [REX] 0F op ModRM`, where `pre` is
nothing (`movups`, `movaps`), `66` (`movdqa`, `paddd`, `pshufd`) or `F3` (`movdqu`).

* `pfF3`, `get_prefixes_F3_run`, `pre_F3_run`, `pre_F3_rex_run`: the `F3` prefix scan (the model
  records it in the `rep` field); `pf66_rep`, `pfF3_*`: the prefix-vector fields;
* `sse_decode_rr`: after any prefix scan `hpre`, the decode of `0F op ModRM` with a register
  `rm` operand (mod = 11, no SIB) up to `two_byte_opcode_execute`;
* `chk_exc_legacy_run`: the model's exception check `chk_exc_fn ":LEGACY" …` passes under
  `UserMode64` (CR0.TS = CR0.EM = 0, CR4.OSFXSR = 1, no LOCK prefix).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Sse

/-- The prefix vector after a scan of an `F3` prefix ending at opcode `op`, `n` bytes scanned. -/
def pfF3 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt (_update_prefixes_rep 0#52 0xF3#8) op) n

macro "pfX_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pfF3, pf66, pfOf, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt,
    _get_prefixes_adr, _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep,
    _update_prefixes_num, _update_prefixes_nxt, _update_prefixes_opr, _update_prefixes_rep,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pfF3_lck (op n) : _get_prefixes_lck (pfF3 op n) = 0 := by pfX_field
theorem pfF3_num (op n) : _get_prefixes_num (pfF3 op n) = n := by pfX_field
theorem pfF3_nxt (op n) : _get_prefixes_nxt (pfF3 op n) = op := by pfX_field
theorem pfF3_adr (op n) : _get_prefixes_adr (pfF3 op n) = 0 := by pfX_field
theorem pfF3_seg (op n) : _get_prefixes_seg (pfF3 op n) = 0 := by pfX_field
theorem pfF3_opr (op n) : _get_prefixes_opr (pfF3 op n) = 0 := by pfX_field
theorem pfF3_rep (op n) : _get_prefixes_rep (pfF3 op n) = 0xF3#8 := by pfX_field
theorem pf66_rep (op n) : _get_prefixes_rep (pf66 op n) = 0 := by pfX_field

variable [SailChoice]

/-- A repeat prefix `F3` at `x`: recorded in `rep`, the REX byte is reset, continue. -/
theorem get_prefixes_F3_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) (hb : σ.mem[memKey x]? = some 0xF3#8)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (hc2 : cnt ≤ 15)
    (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
        (_update_prefixes_rep pf 0xF3#8) 0#8 (cnt - 1)).run σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hcode : get_one_byte_prefix_array_code 0xF3#8 = 1 := by decide
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
    hcode, add_to_iptr_run σ 1 hx (by decide) hx1, BitVec.reduceBEq,
    check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
  rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
  cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
    (_update_prefixes_rep pf 0xF3#8) 0#8 (cnt - 1)).run σ <;> rfl

theorem pre_F3_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0xF3#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfF3 op 1#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_F3_run h hrip (canonical_of_offsets hc) (hc 1 (by omega)) hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre_F3_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0xF3#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some rex)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfF3 op 2#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_F3_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_rex_run h hrip hc1 hc2 hb1 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

/-- Decode of `0F op ModRM` after a `p`-byte prefix scan `hpre`, with a register `rm` operand
(mod = 11, hence no SIB byte). -/
theorem sse_decode_rr {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 3 ≤ 15)
    (hc : ∀ k ≤ p + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op modrm : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = 0x0F#8)
    (hadr : _get_prefixes_adr pf = 0#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 2))]? = some modrm)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) op = true)
    (hcr : (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false)
    (hmod : _get_modr_m_mod modrm = 3#2) :
    (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 3)).setWidth 48) pf
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op modrm 0#8).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_pre_plain_run h hrip p (by omega) (fun k hk => hc k (by omega)) hpre hnum hnxt hadr
    (by decide) (by decide) (by decide), dispatch_0F]
  exact twobyte_modrm_run h hrip (p + 1) (fun k hk => hc k (by omega)) hadr hb1 hb2 hmp hcr hns _

/-- The model's exception check `chk_exc_fn ":LEGACY"` passes in any state whose `ctrs` has
CR0 = `0x80050033` (TS = EM = 0) and CR4.OSFXSR = 1, whatever the other bits of CR4 and the
other entries (XCR0 = `ctrs[16]` included) hold: no LOCK prefix, feature flags the constant 1. -/
theorem chk_exc_legacy_run_of_ctrs {σ : XState} {c : Vector (BitVec 64) 17}
    (hc : σ.regs.get? .ctrs = some c) (h0 : c[0] = 0x8005_0033)
    (hos : (_get_cr4bits_osfxsr (Mk_cr4bits (Sail.BitVec.zeroExtend (loghead_bits 22 c[4]) 33))
      == 0#1) = false) (ty : String)
    (hty : (ty == ":TYPE-VEX-GPR" || ty == ":TYPE-13") = false) (ff : List String)
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (rex op modrm sib : BitVec 8) :
    (chk_exc_fn ":LEGACY" ty ff .Mode_64bit pf rex op modrm sib).run σ = .ok () σ := by
  have h1 : (":LEGACY" == ":VEX") = false := by decide
  have hff : feature_flags_fn ff = 1 := by
    induction ff with
    | nil => rfl
    | cons x xs ih => simp [feature_flags_fn, feature_flag_fn, ih]
  have h0' : c[0]! = 0x8005_0033 := by rw [← h0]; simp
  have h4' : c[4]! = c[4] := by simp
  have hts : (_get_cr0bits_ts (Mk_cr0bits (loghead_bits 32 (0x8005_0033 : BitVec 64))) == 1#1)
    = false := by decide
  have hem : (_get_cr0bits_em (Mk_cr0bits (loghead_bits 32 (0x8005_0033 : BitVec 64))) == 1#1)
    = false := by decide
  simp only [chk_exc_fn, h1, Bool.false_and, hty, Bool.false_eq_true, ↓reduceIte, run_bind,
    readReg_run hc, hlck, hff, h0', h4', hos, hts, hem, Bool.and_false]
  rfl

/-- The model's exception check for the legacy (non-VEX) SSE forms passes under `UserMode64`:
CR0.TS = CR0.EM = 0 and CR4.OSFXSR = 1 (`userInitVal`), no LOCK prefix, and the feature flags are
the constant 1. -/
theorem chk_exc_legacy_run {σ : XState} (h : UserMode64 σ) (ty : String)
    (hty : (ty == ":TYPE-VEX-GPR" || ty == ":TYPE-13") = false) (ff : List String)
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (rex op modrm sib : BitVec 8) :
    (chk_exc_fn ":LEGACY" ty ff .Mode_64bit pf rex op modrm sib).run σ = .ok () σ :=
  chk_exc_legacy_run_of_ctrs h.ctrs rfl (by decide) ty hty ff hlck rex op modrm sib

end KrakenRefinement.Model.Sse
