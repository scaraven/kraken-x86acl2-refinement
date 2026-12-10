import KrakenRefinement.Sim.Forms.T4.BtcMK
import KrakenRefinement.Sim.Forms.T4.Shxd16M
import KrakenRefinement.Model.Forms.T4.BtcM
import KrakenRefinement.Model.Forms.Sse.ArithMem

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.T4
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Bt
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.NarrowImul

/-!
# Stage T4 (round 3): `btc [m], imm8` at 16, 32 and 64 bits

`instrSim_btcMI w`: Kraken's `btc [b + ix + e], imm8` (address size 64, width 16, 32 or 64) is
simulated by one model step. The bytes are `[66] [REX] 0F BA ModRM(/7) [SIB] [disp] ib`
(`forms_btcm`, `enc_ashape_ix`), decoded by BitCount's `decode_mem` (prefix `[]` or `66`, mandatory
prefix `0`, `btc_ba_dec`); the model runs `x86_bt_bts_btr_btc_0f_ba` on memory
(`rmw_btc_ba_run`; its effective address takes one immediate byte, which changes nothing off
rip-relative addressing, `effective_addr_imm`). Kraken (`btcm_all`) loads the word, complements
bit `imm8 mod width`, stores it and sets CF to the old bit, keeps ZF and leaves PF AF SF OF
undefined (∀); the simulated outcome takes the model's four drawn bits, and `rmw_finish_res`
closes the step. `S_t4BtcM` (three cells) enters `S_ext` through `S_A` (`Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.T4

/-- `btc [b + ix + e], imm8` at width `w`, address size 64. -/
def BtcMI (w : Width) (i : Instr) : Prop :=
  ∃ b ix e ce, i = .regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩) (.imm ce))

/-- A one-bit vector is `bool_to_bits` of its bit. -/
theorem bool_bits_bit (p : BitVec 1) : bool_to_bits (p.getLsbD 0) = p := by
  revert p; decide

theorem instrSim_btcMI (w : Width) (hw : w = .W16 ∨ w = .W32 ∨ w = .W64) :
    InstrSimFor Enc.enc (BtcMI w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, ce, rfl⟩ := hS
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl | rfl <;> decide
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl | rfl <;> simp [Enc.opsz]
  have hpreOk : PreOk (Enc.opsz w).1 := by
    rcases hpre with h | h <;> rw [h] <;> simp [PreOk]
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (forms_btcm hw8 b ix e ce) hbs
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hA
  replace hreg : _get_modr_m_reg (Enc.modrm md (Enc.digit 7).num (rmB b ix)).toBitVec = 7#3 := by
    rw [hreg]; rfl
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> rw [h] <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = ((Enc.opsz w).1 ++ rx ++ [(0x0f : UInt8), 0xba]).length + 1 + sN :=
    ⟨_, rfl⟩
  obtain ⟨hTv, -⟩ := tail_num hT
  have hT1 : T.length = 1 := by rw [hTv]; simp [Enc.leBytes]
  have hl' : bs.length = M + n + 1 := by rw [hM]; rw [hT1] at hl; exact hl
  have hM15 : M + n + 1 ≤ 15 := by simp at hM; omega
  have hMl : ((Enc.opsz w).1 ++ rx ++ [(0x0f : UInt8), 0xba]).length + 1 + sN ≤ bs.length := by
    rw [← hM]; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip hpreOk hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by omega)) 0#8 (btc_ba_dec _ hpre) rfl hmbm hsib M hM
  obtain ⟨hs0, ha0, hl0, -, -, ho0⟩ := pfAll_fields hpreOk pn
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some (BitVec.ofInt 8 (@ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
        (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) := by
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this; omega
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hXl, BitVec.add_zero, hTv, leBytes_one] at this
    exact this
  -- Kraken's step
  obtain ⟨bs1, hl1, hstep⟩ := btcm_all k w b ix e ce s.data _
    (by rcases hw with rfl | rfl | rfl <;> decide) hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  have e1 : @ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩ =
      @ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
        (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [nxt, ctxAt, hlen]
  have hj : immBit k ce w.bits = (BitVec.ofInt 8 (@ConstExpr.interp! _ ce
      ⟨(ctxAt Enc.enc hints k).addr,
        (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt).toNat % (8 * wsz w) := by
    rw [wsz_bits, ← e1, Int64.toInt, Sim.AluImm.ofInt8_toInt]
    rfl
  rw [hj] at hstep
  generalize (BitVec.ofInt 8 (@ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) = ib at hib hstep
  have hea' := hea M hM
  rw [Model.Sse.effective_addr_imm _ _ _ _ _ 0#3 1#3 hnr] at hea'
  have hpcl : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
      s.pc.toBitVec + BitVec.ofNat 64 (M + n + 1) := by rw [← hlen, hl']
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hsz : ∀ σ', (select_operand_size .Mode_64bit false (rxv rx) false
      (pfAll (Enc.opsz w).1 pn) false false false).run σ' = .ok ((wsz w : Nat) : Int) σ' := by
    intro σ'
    rcases hw with rfl | rfl | rfl
    · exact size16 (by simpa [Enc.opsz] using hW) (by simpa [Enc.opsz] using ho0) σ'
    · exact select_operand_size_norexw (by simpa [Enc.opsz] using hW)
        (by simpa [Enc.opsz] using ho0) σ'
    · exact select_operand_size_rexw (by simpa [Enc.opsz] using hW) _ σ'
  have hsz248 : wsz w = 2 ∨ wsz w = 4 ∨ wsz w = 8 := by
    rcases hw with rfl | rfl | rfl <;> simp [wsz]
  obtain ⟨p, a, s', o, cs, hrun⟩ := rmw_btc_ba_run (mp := 0#8) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hs0 ha0 hl0 (wsz w) hsz248 hsz hmod3 hreg hea' hcw _ hmb hib hf
  have h8 : 8 * wsz w ≤ 64 := by rcases hsz248 with h | h | h <;> omega
  have hr : rbAcc (wsz w) (fun j => (bs1[j]?.getD 0).toBitVec) (wsz w) =
      (x.setWidth 64).setWidth (8 * wsz w) := by
    rw [← hacc, BitVec.setWidth_setWidth_of_le _ h8, BitVec.setWidth_eq]
  refine rmw_finish_res hR he k _ _ _ hf cs hwin ?_ hpc
    (hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, s'.getLsbD 0, o.getLsbD 0⟩)
  rw [hfde, show (0xba : UInt8).toBitVec = 0xBA#8 from rfl, hrun, hpcl, hr]
  have hjw : ib.toNat % (8 * wsz w) < w.bits := by rw [← wsz_bits]; exact Nat.mod_lt _ (by omega)
  have hcf : (BitVec.setWidth (8 * wsz w) (BitVec.setWidth 64 x)).getLsbD (ib.toNat % (8 * wsz w))
      = x.getLsbD (ib.toNat % (8 * wsz w)) := by
    simp only [BitVec.getLsbD_setWidth]
    have : ib.toNat % (8 * wsz w) < 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h8
    simp [this, Nat.mod_lt _ (show 0 < 8 * wsz w by omega)]
  have hfl : btFlags f (bool_to_bits (x.getLsbD (ib.toNat % (8 * wsz w)))) p a s' o =
      stUpd f ⟨x.getLsbD (ib.toNat % (8 * wsz w)), p.getLsbD 0, a.getLsbD 0,
        s.data.status.zf, s'.getLsbD 0, o.getLsbD 0⟩ := by
    rw [btFlags_eq, stUpd, hfz]
    simp only [bool_bits_bit]
  rw [hcf, hfl]
  rcases hw with rfl | rfl | rfl <;>
  · simp only [wsz, Width.bits, Nat.reduceMul, BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl

/-- The instructions of batch T4 `btc [m], imm8` (widths 16, 32, 64). -/
def S_t4BtcM (i : Instr) : Prop :=
  BtcMI .W16 i ∨ BtcMI .W32 i ∨ BtcMI .W64 i

theorem instrSim_t4BtcM : InstrSimFor Enc.enc S_t4BtcM :=
  instrSim_or (instrSim_btcMI .W16 (.inl rfl)) <|
    instrSim_or (instrSim_btcMI .W32 (.inr (.inl rfl))) (instrSim_btcMI .W64 (.inr (.inr rfl)))

end KrakenRefinement.Sim.T4
