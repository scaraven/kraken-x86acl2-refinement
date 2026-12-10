import KrakenRefinement.Sim.Forms.Xchg.MRAny
import KrakenRefinement.Sim.Lib.AddrAny32
import KrakenRefinement.Model.Forms.Xchg.Exec32

/-!
# Stage T1 (`xchg`): `xchg [m], r` at address size 32, every encodable operand

`XchgMR32Any w`: `xchg [m], r` at width `w`, address size 32 (`67`), `m` with a base register or
none (absolute `[disp32]`, index-only `[x*s + disp32]`); a `rip` base is in no predicate here
(eip-relative has no Kraken encoding, `memMod .W32` refuses it). The proof is
`instrSim_xchgMRAny` (`Xchg/MRAny.lean`) with S7's address-size-32 swaps (EXTEND-2, "How to
extend a memory form to address size 32 with any operand"): `enc_gshape32`, `operand_any32` and
`decode_one32` (through `mem_decode_any32`), the model run `xchg_mem_run67` (`p4 = true`), and
Kraken's address `krAddrAny32` (the 32-bit sum, zero-extended). The address is computed once,
before `r` is written, on both sides; an `rsp` index is covered only vacuously through
`Encodable`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Xchg
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.Xchg

/-- `xchg [m], r` at width `w`, address size 32, `m` with a base register or none. -/
def XchgMR32Any (w : Width) (i : Instr) : Prop :=
  ∃ (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w),
    i = .regular .W32 w (.xchg (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) r)

section Kraken
variable [Host]

theorem xchg_mA32_all (k : Nat) {w : Width} (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W32 w (.xchg (.mem mA) r)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (krAddrAny32 dat.regs mA ⟨Host.addrOf k, nxt k⟩) w.bytes =
        some bs ∧
      (dat.store (krAddrAny32 dat.regs mA ⟨Host.addrOf k, nxt k⟩) (w := w) (dat.regs.get r)
        fun d' => .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P := by
  replace h := instrEffect_op h
  simp only [Operation.interp, RegOrMem.interp] at h
  exact loadW_all h


/-- The converse of `xchg_mA32_all`, for a concrete run. -/
theorem xchg_mA32_intro (k : Nat) {w : Width} (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (krAddrAny32 dat.regs mA ⟨Host.addrOf k, nxt k⟩) w.bytes = some bs)
    (h : (dat.store (krAddrAny32 dat.regs mA ⟨Host.addrOf k, nxt k⟩) (w := w) (dat.regs.get r)
        fun d' => .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P) :
    (instrEffect k (.regular .W32 w (.xchg (.mem mA) r)) dat).All P := by
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  exact loadW_intro hl h

end Kraken

section Decode
variable [SailChoice]

/-- `mem_decode_any` at address size 32: the bytes `67 pre REX opc ModRM [SIB] [disp]` of any
encodable operand `A` (no `rip` base), the effective address at `p4 = true` Kraken's
`krAddrAny32`. -/
theorem mem_decode_any32 {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} {rc : Enc.RegCode} {opc : UInt8}
    (hfa : OpFacts opc) {L : Labels} {a : Int64} {A : AddrExpr} {rx bs : List UInt8}
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A)
      rc.needRex rc.noRex = some rx)
    (hsh : GShape L a ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]) rc.num
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt) [] bs)
    (hok : AOk A) (hnrip : A.base ≠ some .rip)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ pf M d modrm sib,
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx) opc.toBitVec modrm sib).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = decide (w = .W64) ∧
      logbitp_bits 2 (rxv rx) = decide (8 ≤ rc.num) ∧
      (rc.needRex = true → rxv rx ≠ 0#8) ∧ (rc.noRex = true → rxv rx = 0#8) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      _get_modr_m_reg modrm = BitVec.ofNat 3 rc.num ∧ d ≤ 4 ∧
      bs.length = M + d ∧ bs.length ≤ 15 ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48) (rxv rx)
        (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨a, a + Int64.ofNat bs.length⟩, (d : Int)) σ := by
  have hrxl := rx_len hrex
  obtain ⟨hW, hR, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hregs
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases opsz_pre w with h | h <;> simp [h]
  have hPl : ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length ≤ 4 := by simp; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := (Enc.opsz w).1)
    (opsz_pre w) hrx ⟨t, by simp [ht]⟩ hbytes sN (by omega)
    (fun j hj => hcan j (by omega)) hfa.code hfa.nrex hfa.vex hfa.evex hfa.mp hmbm hsib
    (([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN) rfl
  have hl1 : bs.length = ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN + n := by
    simp only [List.length_nil, Nat.add_zero] at hl; exact hl
  refine ⟨pf, ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN, n,
    (Enc.modrm md rc.num (rmG A)).toBitVec, sb, ?_, hlck, hadr, hseg, hopr, ?_, hR,
    fun h => hnd h, fun h => rex_noforbid hrex h, hmod3, hreg, hn, hl1, ?_, hea _ rfl⟩
  · exact hfde
  · rw [hW, opsz_W]
  · omega

end Decode

theorem instrSim_xchgMR32Any (w : Width) : InstrSimFor Enc.enc (XchgMR32Any w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, r, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (enc_xchg_mA .W32 w mA r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hopx, hb86⟩ := xOpc_facts w
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
    hd, hl, hl15, hea⟩ :=
    mem_decode_any32 hm hrip hfa hrex hsh hok hnrip hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := xchg_mA32_all k mA r s.data _ hstep
  have hA' : krAddrAny32 s.data.regs mA ⟨Host.addrOf k, nxt k⟩ = @krAddrAny32 _ s.data.regs mA
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb hwin
  obtain ⟨-, hQ, hC⟩ := storeW_all hstep
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  rw [← hreg] at hnc
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 bs.length) := hcan _ (Nat.le_refl _)
  rw [hl] at hcan
  have hx := xchg_mem_run67 hm hrip M d hd (by omega) hcan hopx hlck hseg hadr (wsz w)
    (wsz_cases w) (xsize hb86 hW hopr) hmod3 hea hcw _ hmb (hnc.read σ s.data.regs (hA _))
    (hnc.write _ s.data.regs _ hlog (hA _))
  rw [← hl] at hx
  have hrun := (hfde.trans hx).trans (write_iptr_run hcanL (by
    show (gprSet σ.regs _ _).get? _ = _
    rw [log_gprSet]; exact hlog))
  have hn8 : wsz w ≤ 8 := by rcases wsz_cases w with h | h | h | h <;> omega
  refine sim_storeN_gpr_rip hn8 hR he r.base hwin hrun hQ
    (by simp only [bytes_wsz, res_toInt]) ?_ rfl rfl rfl (by simp [nxt, hpc, hlen]) hC.1
  show s.data.regs.set r _ = _
  rw [rbAcc_wsz, setWidth_res_all, set_all]

end KrakenRefinement.Sim.Xchg
