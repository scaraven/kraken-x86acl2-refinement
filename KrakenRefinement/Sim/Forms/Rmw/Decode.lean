import KrakenRefinement.Sim.Forms.Rmw.Enc
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI

/-!
# Stage S4 (read-modify-write): fetch and decode of a one-byte-opcode memory form

`mem_decode`: the bytes `pre REX opc ModRM [SIB] [disp] T` (`AShape`, from `enc_ashape_ix`) of a
form of width `w` (`pre`, REX.W from `Enc.opsz w`) with a register `rg` (or a `/digit`) in the
ModRM `reg` field and the memory operand `[b + ix + e]` in `rm`: the model fetches and decodes
them to `one_byte_opcode_execute` with `temp_rip = pc + M` (`M` the bytes up to ModRM/SIB), its
prefix vector has no `lock`, segment or address-size override and the `66` prefix exactly at
`W16`, REX.W is set exactly at `W64`, the ModRM byte names a memory operand, the effective address
at `pc + M` is Kraken's address with `d ≤ 4` displacement bytes, and the tail `T` follows.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

omit [SailChoice] in
theorem opsz_pre (w : Width) : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
  cases w <;> simp [Enc.opsz]

omit [SailChoice] in
theorem opsz_W (w : Width) : (Enc.opsz w).2 = decide (w = .W64) := by cases w <;> rfl

theorem mem_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} {rc : Enc.RegCode} {opc : UInt8}
    (hfa : OpFacts opc) {L : Labels} {a : Int64} {b : Reg64} {ix : Option AddrIndex}
    {e : ConstExpr} {rx T bs : List UInt8} (hT4 : T.length ≤ 4)
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b))
      rc.needRex rc.noRex = some rx)
    (hsh : AShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) rc.num b ix e T bs) (hok : IxOk ix)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ pf M d modrm sib,
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx) opc.toBitVec modrm sib).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = decide (w = .W64) ∧
      logbitp_bits 2 (rxv rx) = decide (8 ≤ rc.num) ∧
      (rc.needRex = true → rxv rx ≠ 0#8) ∧ (rc.noRex = true → rxv rx = 0#8) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧ (_get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) ∧
      _get_modr_m_reg modrm = BitVec.ofNat 3 rc.num ∧ d ≤ 4 ∧
      bs.length = M + d + T.length ∧ bs.length ≤ 15 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48) (rxv rx)
        (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (@krAddrIx L kr b ix e ⟨a, a + Int64.ofNat bs.length⟩, (d : Int)) σ ∧
      ∀ j < T.length, σ.mem[memKey (pc + BitVec.ofNat 64 (M + d) + BitVec.ofNat 64 j)]? =
        some ((T[j]?.getD 0).toBitVec) := by
  have hrxl := rx_len hrex
  obtain ⟨hW, hR, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hregs
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases opsz_pre w with h | h <;> simp [h]
  have hPl : ((Enc.opsz w).1 ++ rx ++ [opc]).length ≤ 3 := by simp; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1)
    (opsz_pre w) hrx ⟨t, by simp [ht]⟩ hbytes sN (by omega)
    (fun j hj => hcan j (by omega)) hfa.code hfa.nrex hfa.vex hfa.evex hfa.mp hmbm hsib
    (((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN) rfl
  refine ⟨pf, ((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN, n, _, sb, hfde, hlck, hadr, hseg,
    hopr, by rw [hW, opsz_W], hR, fun h => hnd h, fun h => rex_noforbid hrex h, hmod3, hnr, hreg,
    hn, by omega, by omega, hea _ rfl, ?_⟩
  intro j hj
  have hXl : X.length = ((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN + n := by
    have := congrArg List.length hXT; simp at this hl ⊢; omega
  have := bytes_tail hXT hbytes j hj
  rwa [hXl] at this

end KrakenRefinement.Sim.Rmw
