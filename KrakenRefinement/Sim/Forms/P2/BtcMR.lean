import KrakenRefinement.Sim.Forms.P2.BtcMRK
import KrakenRefinement.Sim.Forms.T4.BtcM
import KrakenRefinement.Model.Forms.P2.BtcMR

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.P2
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Bt
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.NarrowImul
open KrakenRefinement.Sim.T4

namespace KrakenRefinement.Sim.P2

/-- `btc [b + ix + e], r` at width `w`, address size 64 (bit-string addressing). -/
def BtcMR (w : Width) (i : Instr) : Prop :=
  ∃ b ix e r, i = .regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg (.low r w))))

theorem get_low64 (m : Reg64s) (r : Reg64) : m.get (.low r .W64) = m.get64 r := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

/-- The encoder's candidates for `btc [b + ix + e], r`. -/
theorem forms_btcmr {L : Labels} {a : Int64} {h : Enc.Hint} {w : Width} (hw : w ≠ .W8)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg r)))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [0x0f, 0xbb] [[]]) >>=
        Enc.firstFit L a := by
  simp [Enc.encodeAt, Enc.operationForms, Enc.btcAnyOp, hw]

/-- Decode facts of `0F BB` without or with `66`. -/
theorem btc_bb_dec (pre : List UInt8) (hpre : pre = [] ∨ pre = [0x66]) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (0xbb : UInt8).toBitVec
        (pfAll pre n) = 0#8 ∧
      two_byte_opcode_modr_m_p .Mode_64bit 0#8 (0xbb : UInt8).toBitVec = true := by
  rcases hpre with rfl | rfl <;> revert n <;> decide

theorem instrSim_btcMR (w : Width) (hw : w = .W16 ∨ w = .W32 ∨ w = .W64) :
    InstrSimFor Enc.enc (BtcMR w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, r, rfl⟩ := hS
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl | rfl <;> decide
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl | rfl <;> simp [Enc.opsz]
  have hpreOk : PreOk (Enc.opsz w).1 := by
    rcases hpre with h | h <;> rw [h] <;> simp [PreOk]
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (forms_btcmr hw8 b ix e (.low r w)) hbs
  have hrc : Enc.regCode (.low r w) = { num := Enc.regNum r } := by
    rcases hw with rfl | rfl | rfl <;> rfl
  rw [hrc] at hsh hrex
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hA
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hT0 : T = [] := tail_nil hT
  subst hT0
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> rw [h] <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = ((Enc.opsz w).1 ++ rx ++ [(0x0f : UInt8), 0xbb]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hl' : bs.length = M + n := by rw [hM]; simpa using hl
  have hM15 : M + n ≤ 15 := by simp at hM; omega
  have hMl : ((Enc.opsz w).1 ++ rx ++ [(0x0f : UInt8), 0xbb]).length + 1 + sN ≤ bs.length := by
    rw [← hM]; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip hpreOk hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by omega)) 0#8 (btc_bb_dec _ hpre) rfl hmbm hsib M hM
  obtain ⟨hs0, ha0, -, -, -, ho0⟩ := pfAll_fields hpreOk pn
  -- Kraken's step
  obtain ⟨bs1, hl1, hstep⟩ := btcmr_all k w b ix e (.low r w) s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  generalize hy : s.data.regs.get (.low r w) = y at hl1 hcw hmb hwin hstep
  generalize krAddrIx s.data.regs b ix e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ = A at hl1 hcw hmb hwin hstep hea
  have hjw := btcBit_lt w y.toInt
  generalize hj : btcBit w y.toInt = j at hjw
  have hj' : (y.toInt.fmod w.bits).toNat = j := hj
  rw [hj'] at hstep
  have hWA : btcWord A y = btcWord' A w y.toInt := rfl
  rw [hWA] at hcw hmb hwin hstep
  have hea' := hea M hM
  have hpcl : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
      s.pc.toBitVec + BitVec.ofNat 64 (M + n) := by rw [← hlen, hl']
  have hsz248 : wsz w = 2 ∨ wsz w = 4 ∨ wsz w = 8 := by
    rcases hw with rfl | rfl | rfl <;> simp [wsz]
  have hjb : j < 8 * wsz w := by rw [wsz_bits]; exact hjw
  have hj8 : j / 8 < wsz w := by omega
  have hyb : -(2 ^ 63 : Int) ≤ y.toInt ∧ y.toInt < 2 ^ 63 := by
    have h1 := y.toInt_lt
    have h2 := y.le_toInt
    rcases hw with rfl | rfl | rfl <;> simp at h1 h2 <;> omega
  have haddr := btc_byte_addr A w y.toInt
  rw [hj] at haddr
  have hcX : Canonical (BitVec.ofInt 64 (A.toInt + y.toInt / 8)) := by
    rw [haddr]; exact hcw _ hj8
  have hmem : σ.mem[memKey (BitVec.ofInt 64 (A.toInt + y.toInt / 8))]? =
      some ((fun i => (bs1[i]?.getD 0).toBitVec) (j / 8)) := by
    rw [haddr]; exact hmb _ hj8
  have hrange := btc_byte_range A y.toInt hyb hcX
  have hbit : (y.toInt % 8).toNat = j % 8 := by rw [btc_byte_bit w, hj]
  have hmemEq := wrN_one_btc (by rcases hsz248 with h | h | h <;> omega) σ.mem
    (btcWord' A w y.toInt) (fun i => (bs1[i]?.getD 0).toBitVec) hmb hjb
  have hcf : (rbAcc (wsz w) (fun i => (bs1[i]?.getD 0).toBitVec) (wsz w)).getLsbD j =
      ((bs1[j / 8]?.getD 0).toBitVec).getLsbD (j % 8) := getLsbD_rbAcc _ _ hjb
  have hsz : ∀ σ', (select_operand_size .Mode_64bit false (rxv rx) false
      (pfAll (Enc.opsz w).1 pn) false false false).run σ' = .ok ((wsz w : Nat) : Int) σ' := by
    intro σ'
    rcases hw with rfl | rfl | rfl
    · exact size16 (by simpa [Enc.opsz] using hW) (by simpa [Enc.opsz] using ho0) σ'
    · exact select_operand_size_norexw (by simpa [Enc.opsz] using hW)
        (by simpa [Enc.opsz] using ho0) σ'
    · exact select_operand_size_rexw (by simpa [Enc.opsz] using hW) _ σ'
  have hidx := (regIdx_bit (k := 2#2) r hRb).1
  have hsrc : (rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg (Enc.modrm md ({ num := Enc.regNum r } : Enc.RegCode).num
        (rmB b ix)).toBitVec)
        (rxv rx) 2#2) (rxv rx)).run σ = .ok ((s.data.regs.get (.low r w)).setWidth 64) σ := by
    rw [hreg]
    rcases hw with rfl | rfl | rfl
    · rw [show ((wsz .W16 : Nat) : Int) = 2 from rfl, rgfi_size2_run, hidx, hA r,
        NarrowMem.get_low16]
    · rw [show ((wsz .W32 : Nat) : Int) = 4 from rfl, rgfi_size4_run, hidx, hA r, get_low32]
    · rw [show ((wsz .W64 : Nat) : Int) = 8 from rfl, rgfi_size8_run, hidx, hA r, get_low64,
        BitVec.setWidth_eq]
  subst hy
  generalize s.data.regs.get (.low r w) = y at *
  -- the offset at the model's width `8 * wsz w`
  have hcast : 8 * wsz w = w.bits := wsz_bits w
  have hy1 : (y.cast hcast.symm).toInt = y.toInt := by
    generalize hcast.symm = hc; revert hc; generalize 8 * wsz w = m; intro hc; subst hc; rfl
  have hy2 : (y.cast hcast.symm).setWidth 64 = y.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [← hy2] at hsrc
  rw [← hy1] at hrange hcX hmem
  obtain ⟨p, a, s', o, cs, hrun⟩ := rmw_btc_bb_run (mp := 0#8) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hs0 ha0 (wsz w) hsz248 hsz hmod3 hsrc hea' hrange hcX hmem hf
  rw [hy1, hbit, haddr, hmemEq] at hrun
  refine rmw_finish_res hR he k _ _ _ hf cs hwin ?_ hpc
    (hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, s'.getLsbD 0, o.getLsbD 0⟩)
  rw [hfde, show (0xbb : UInt8).toBitVec = 0xBB#8 from rfl, hrun, hpcl]
  have h8 : 8 * wsz w ≤ 64 := by rcases hsz248 with h | h | h <;> omega
  have hx : ∀ i < w.bits, x.getLsbD i =
      (rbAcc (wsz w) (fun i => (bs1[i]?.getD 0).toBitVec) (wsz w)).getLsbD i := by
    intro i hi
    have := congrArg (fun v : BitVec 64 => v.getLsbD i) hacc
    simp only [BitVec.getLsbD_setWidth] at this
    rw [← wsz_bits] at hi
    have hi64 : i < 64 := by omega
    simp [hi64] at this
    exact this.symm
  have hv : rbAcc (wsz w) (fun i => (bs1[i]?.getD 0).toBitVec) (wsz w) ^^^ 1#(8 * wsz w) <<< j =
      BitVec.setWidth (8 * wsz w) (BitVec.setWidth 64 (x ^^^ 1#w.bits <<< j)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : i < 64 := by omega
    have hiw : i < w.bits := by rw [← wsz_bits]; exact hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi64, hi, decide_true,
      Bool.true_and, getLsbD_one_shl j hi, getLsbD_one_shl j hiw, hx i hiw]
  have hfl : btFlags f (bool_to_bits (((bs1[j / 8]?.getD 0).toBitVec).getLsbD (j % 8))) p a s' o =
      stUpd f ⟨x.getLsbD j, p.getLsbD 0, a.getLsbD 0, s.data.status.zf, s'.getLsbD 0,
        o.getLsbD 0⟩ := by
    rw [btFlags_eq, stUpd, hfz, hx j hjw, hcf]
    simp only [bool_bits_bit]
  rw [hv]
  simp only [hfl]
/-- The instructions of batch P2, `btc [m], r` (widths 16, 32, 64, address size 64). -/
def S_p2BtcMR (i : Instr) : Prop :=
  BtcMR .W16 i ∨ BtcMR .W32 i ∨ BtcMR .W64 i

theorem instrSim_p2BtcMR : InstrSimFor Enc.enc S_p2BtcMR :=
  instrSim_or (instrSim_btcMR .W16 (.inl rfl)) <|
    instrSim_or (instrSim_btcMR .W32 (.inr (.inl rfl))) (instrSim_btcMR .W64 (.inr (.inr rfl)))

end KrakenRefinement.Sim.P2
