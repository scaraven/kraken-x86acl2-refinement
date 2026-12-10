import KrakenRefinement.Sim.Forms.Xchg.MR
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage T1 (`xchg`): `xchg [m], r` with any address-size-64 operand

`XchgMRAny w`: `xchg [m], r` at width `w`, address size 64, `m` any operand `mA : AddrExpr`
(a base register, `rip`, or none: absolute `[disp32]` and index-only `[x*s + disp32]`). The proof
is `instrSim_xchgMR` (`Xchg/MR.lean`) with S7's operand swaps (EXTEND-2, "How to extend a memory
form to all modes"): `enc_gshape` for `enc_ashape_ix`, `operand_any` for `operand_ix` (through
`mem_decode_any`, the `GShape` twin of `Rmw.mem_decode` for a form without a tail), Kraken's
address `krAddrAny` for `kA`. As in the base-register form, both sides compute the address once,
from the registers before the instruction, and use it for the load and the store; `rip`-relative
addresses are relative to the end of the instruction on both sides (no immediate follows).
Operands the encoder refuses (an `rsp` index, `rip` with an index) are in the predicate and are
covered only vacuously through `Encodable`, as in S7's `…Any` forms.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Xchg
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Xchg

/-- `xchg [m], r` at width `w`, address size 64, any operand `m`. -/
def XchgMRAny (w : Width) (i : Instr) : Prop :=
  ∃ (mA : AddrExpr) (r : Reg w), i = .regular .W64 w (.xchg (.mem mA) r)

theorem enc_xchg_mA {L : Labels} {a : Int64} {h : Enc.Hint} (aw w : Width) (mA : AddrExpr)
    (r : Reg w) :
    Enc.encodeAt L a h (.regular aw w (.xchg (.mem mA) r)) =
      (Enc.memMod aw h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [xOpc w] [[]]) >>=
        Enc.firstFit L a := by
  cases w <;> simp [Enc.encodeAt, Enc.operationForms, Enc.xchgOp, Enc.opsz, Enc.byteOr, xOpc]

section Kraken
variable [Host]

theorem xchg_mA_all (k : Nat) {w : Width} (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (.xchg (.mem mA) r)) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (krAddrAny dat.regs mA ⟨Host.addrOf k, nxt k⟩) w.bytes =
        some bs ∧
      (dat.store (krAddrAny dat.regs mA ⟨Host.addrOf k, nxt k⟩) (w := w) (dat.regs.get r)
        fun d' => .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P := by
  replace h := instrEffect_op h
  simp only [Operation.interp, RegOrMem.interp] at h
  exact loadW_all h


/-- The converse of `xchg_mA_all`, for a concrete run. -/
theorem xchg_mA_intro (k : Nat) {w : Width} (mA : AddrExpr) (r : Reg w) (dat : MachineData)
    (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (krAddrAny dat.regs mA ⟨Host.addrOf k, nxt k⟩) w.bytes = some bs)
    (h : (dat.store (krAddrAny dat.regs mA ⟨Host.addrOf k, nxt k⟩) (w := w) (dat.regs.get r)
        fun d' => .done ⟨{ d' with regs := d'.regs.set r (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          nxt k⟩).All P) :
    (instrEffect k (.regular .W64 w (.xchg (.mem mA) r)) dat).All P := by
  apply instrEffect_op_intro
  simp only [Operation.interp, RegOrMem.interp]
  exact loadW_intro hl h

end Kraken

section Decode
variable [SailChoice]

/-- `Rmw.mem_decode` for any address-size-64 operand `A` (`GShape`, `operand_any`) of a form
without bytes after the displacement. -/
theorem mem_decode_any {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} {rc : Enc.RegCode} {opc : UInt8}
    (hfa : OpFacts opc) {L : Labels} {a : Int64} (hpa : a.toBitVec = pc) {A : AddrExpr}
    {rx bs : List UInt8}
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A)
      rc.needRex rc.noRex = some rx)
    (hsh : GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) rc.num A [] bs) (hok : AOk A)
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
      _get_modr_m_mod modrm ≠ 3#2 ∧
      _get_modr_m_reg modrm = BitVec.ofNat 3 rc.num ∧ d ≤ 4 ∧
      bs.length = M + d ∧ bs.length ≤ 15 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48) (rxv rx)
        (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (@krAddrAny L kr A ⟨a, a + Int64.ofNat bs.length⟩, (d : Int)) σ := by
  have hrxl := rx_len hrex
  obtain ⟨hW, hR, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip hpa hsh hbytes hcan (rxv rx) hB hX hok hregs
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases opsz_pre w with h | h <;> simp [h]
  have hPl : ((Enc.opsz w).1 ++ rx ++ [opc]).length ≤ 3 := by simp; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1)
    (opsz_pre w) hrx ⟨t, by simp [ht]⟩ hbytes sN (by omega)
    (fun j hj => hcan j (by omega)) hfa.code hfa.nrex hfa.vex hfa.evex hfa.mp hmbm hsib
    (((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN) rfl
  exact ⟨pf, ((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN, n, _, sb, hfde, hlck, hadr, hseg,
    hopr, by rw [hW, opsz_W], hR, fun h => hnd h, fun h => rex_noforbid hrex h, hmod3, hreg,
    hn, by simpa using hl, by simp at hl; omega, hea _ 0#3 rfl rfl⟩

end Decode

theorem instrSim_xchgMRAny (w : Width) : InstrSimFor Enc.enc (XchgMRAny w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_xchg_mA .W64 w mA r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hopx, hb86⟩ := xOpc_facts w
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
    hd, hl, hl15, hea⟩ :=
    mem_decode_any hm hrip hfa (by rw [hpc]; rfl) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := xchg_mA_all k mA r s.data _ hstep
  have hA' : krAddrAny s.data.regs mA ⟨Host.addrOf k, nxt k⟩ = @krAddrAny _ s.data.regs mA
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
  have hx := xchg_mem_run hm hrip M d hd (by omega) hcan hopx hlck hseg hadr (wsz w) (wsz_cases w)
    (xsize hb86 hW hopr) hmod3 hea hcw _ hmb (hnc.read σ s.data.regs (hA _))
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
