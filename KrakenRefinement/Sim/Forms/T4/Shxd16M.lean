import KrakenRefinement.Sim.Forms.T4.Shxd16MK
import KrakenRefinement.Sim.Forms.Rmw.ShxdMem
import KrakenRefinement.Sim.Forms.Rmw.ShiftMemN
import KrakenRefinement.Sim.Forms.BitCount.MemDecode
import KrakenRefinement.Sim.Forms.NarrowImul.Sim
import KrakenRefinement.Model.Forms.T4.Shxd16M

/-!
# Stage T4 (round 3): `shld`/`shrd word [m], r16, imm8|cl`

`instrSim_shxdM16 l`: Kraken's `shld` (`l`) or `shrd word [b + ix + e], r16, c` (address size 64,
count `imm8` or `cl`) is simulated by one model step, at every masked count (0..31). The bytes are
`66 [REX] 0F op ModRM [SIB] [disp] [ib]` (`forms_shxd` at width 16, `enc_ashape_ix`), decoded by
BitCount's `decode_mem` with prefix `66` (mandatory prefix `0`, `shxd_66_mem`); the model runs
`x86_shld_shrd` at operand size 2 on memory (`rmw_shxd16_ib_run`, `rmw_shxd16_cl_run`): load 2
bytes at the effective address, the spec, the flags, and the store of the low word of `v` (the
spec's result, or the handler's `undef_read` draw above count 16). `xagree16` makes the model's
outcome one of Kraken's (`ShxdKOut16`), and `rmw_finish_wur` closes the step as in S4b.
`S_t4Shxd16M` (four cells: `shld`/`shrd` by imm8 and by `cl`) is the batch; it enters `S_ext`
through `S_A`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Shift2 KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.T4
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Sim.T4

/-- `shld` (`l`) / `shrd word [b + ix + e], r16, c`, address size 64, any count expression. -/
def ShxdM16 (l : Bool) (i : Instr) : Prop :=
  ∃ b ix e r c,
    i = .regular .W64 .W16 (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r .W16) c)

/-- `shld` (`l`) / `shrd word [b + ix + e], r16, imm8`, address size 64. -/
def ShxdMI16 (l : Bool) (i : Instr) : Prop :=
  ∃ b ix e r ce,
    i = .regular .W64 .W16
      (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r .W16) (.imm8 ce))

/-- `shld` (`l`) / `shrd word [b + ix + e], r16, cl`, address size 64. -/
def ShxdMCL16 (l : Bool) (i : Instr) : Prop :=
  ∃ b ix e r,
    i = .regular .W64 .W16 (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r .W16) .cl)

theorem shxd_66_mem (l : Bool) (c : ShiftCountExpr) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (Rmw.shxdByte l c).toBitVec
        (pfAll [0x66] n) = 0#8 ∧
      two_byte_opcode_modr_m_p .Mode_64bit 0#8 (Rmw.shxdByte l c).toBitVec = true := by
  cases c <;> (simp only [Rmw.shxdByte]; revert n; cases l <;> decide)

theorem instrSim_shxdM16 (l : Bool) : InstrSimFor Enc.enc (ShxdM16 l) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, r, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ :=
    enc_ashape_ix (forms_shxd l (w := .W16) (by decide) b ix e r c) hbs
  have hrc : Enc.regCode (.low r .W16) = { num := Enc.regNum r } := rfl
  rw [hrc] at hsh hrex
  change AShape _ _ ([0x66] ++ rx ++ [0x0f, Rmw.shxdByte l c]) (Enc.regNum r) b ix e T bs at hsh
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  replace hW : logbitp_bits 3 (rxv rx) = false := by simpa [Enc.opsz] using hW
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hfc, hfp, hfa', hfz, hfs, hfo⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hA
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n + T.length := by simp at hl; omega
  have hT1 : T.length ≤ 1 := by
    cases c with
    | cl => simp [tail_nil hT]
    | imm8 ce => rw [(tail_num hT).1]; simp [Enc.leBytes]
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip (pre := [0x66]) (Or.inr (Or.inr (Or.inl rfl))) hrx
    ⟨t, ht⟩ hbytes sN (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) 0#8
    (shxd_66_mem l c) (Rmw.shxdByte_cr l c) hmbm hsib M (by simp; omega)
  rw [Rmw.shxdByte_bv] at hfde
  obtain ⟨hs0, ha0, hl0, -, -, ho0⟩ := pfAll_fields (Or.inr (Or.inr (Or.inl rfl))) pn
  simp only [List.mem_singleton, ite_true] at ho0
  have htail : ∀ j < T.length, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((T[j]?.getD 0).toBitVec) := by
    intro j hj
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this; omega
    have := bytes_tail hXT hbytes j hj
    rwa [hXl] at this
  -- Kraken's step
  obtain ⟨bs1, hl1, hstep⟩ := shxd16_mem_all k l b ix e r c s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hsz := size16 hW ho0
  have hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_reg (Enc.modrm md (Enc.regNum r) (rmB b ix)).toBitVec) (rxv rx) 2#2)
      (rxv rx)).run σ = .ok ((s.data.regs.get (.low r .W16)).setWidth 64) σ := by
    rw [hreg, show ((2 : Nat) : Int) = 2 from rfl, rgfi_size2_run,
      (regIdx_bit (k := 2#2) r hRb).1, hA r, NarrowMem.get_low16]
  have hacc := rbAcc_wsz .W16 bs1
  replace hacc : (rbAcc 2 (fun j => (bs1[j]?.getD 0).toBitVec) 2).setWidth 64 =
      (BitVec.ofInt Width.W16.bits (Int.ofBytes bs1)).setWidth 64 := hacc
  generalize BitVec.ofInt Width.W16.bits (Int.ofBytes bs1) = x at hstep hacc
  generalize s.data.regs.get (.low r .W16) = y at hstep hsrc
  have hcm : cmask (rxv rx) = 31 := by rw [cmask, hW]; rfl
  -- The common finish, from the model's count `c6` (equal to Kraken's) and the model's run.
  have fin : ∀ c6 : BitVec 6,
      c6.toNat = c.interpMasked s.data ⟨Host.addrOf k, nxt k⟩ .W16 →
      (∀ {res : BitVec 64} {u : Bool} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) c6 f).run σ' =
          .ok (res, u, out, undef) σ') →
        ∃ v : BitVec 64, (u = false → v = res) ∧
        WurStore (x86_fetch_decode_execute ()) σ f out undef
          (wrN 2 σ.mem (@krAddrIx _ s.data.regs b ix e
            ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr +
              Int64.ofNat bs.length⟩) (v.setWidth (8 * 2)))
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro c6 hc6 hrun
    have hlt : c6.toNat < 32 := by
      rw [hc6, interpM_eqN .W16 (.inr rfl)]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨res, u, out, undef, hspec, hK⟩ :=
      xagree16 l x y c6 hlt f s.data.status hfc hfp hfa' hfz hfs hfo
    obtain ⟨v, hv, hW⟩ := hrun hspec
    refine rmw_finish_wur (w := .W16) (out := out) (undef := undef) hR he k _ (v.setWidth 16) hf
      hwin ?_ hcanL hpc (fun cf pf af zf sf of hWb => hstep _ _ ?_)
    · rw [res_wsz .W16]; exact hW
    · rw [← hc6]; exact hK v hv cf pf af zf sf of hWb
  have hpcl : ∀ j, bs.length = M + n + j →
      s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
        s.pc.toBitVec + BitVec.ofNat 64 (M + n + j) := by
    intro j hj; rw [← hlen, hj]
  cases c with
  | cl =>
    have hT0 : T = [] := tail_nil hT
    subst hT0
    have hcx := hA .rcx
    refine fin (Sail.BitVec.truncate (bits_of_int (cmask (rxv rx)) 256 &&&
      Sail.BitVec.zeroExtend ((s.data.regs.get64 .rcx).setWidth 8) 256) 6) ?_
      fun hspec => ?_
    · rw [hcm, cnt_mask31, interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp]
      congr 2
    · rw [hpcl 0 (by simpa using hl'), Nat.add_zero]
      obtain ⟨v, hv, hW⟩ := rmw_shxd16_cl_run l hm hrip M n hn (by simp at hl'; omega)
        (fun j hj => hcan j (by simp at hl'; omega)) hs0 ha0 hl0 hsz hmod3 hnr
        (hea M (by simp; omega)) hcw _ hmb hsrc hcx hf
        (fun σ' => by rw [hacc]; exact hspec σ')
      exact ⟨v, hv, WurStore.of_run hfde hW⟩
  | imm8 ce =>
    obtain ⟨hTv, -⟩ := tail_num hT
    have hT1' : T.length = 1 := by rw [hTv]; simp [Enc.leBytes]
    have hib := htail 0 (by omega)
    rw [BitVec.add_zero, hTv, leBytes_one] at hib
    have e1 : @ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩ =
        @ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
      simp only [nxt, ctxAt, hlen]
    refine fin (Sail.BitVec.truncate (bits_of_int (cmask (rxv rx)) 256 &&&
      Sail.BitVec.zeroExtend (BitVec.ofInt 8 (@ConstExpr.interp! _ ce
        ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) 256) 6) ?_
      fun hspec => ?_
    · rw [hcm, cnt_mask31, interpM_eqN .W16 (.inr rfl), ShiftCountExpr.interp, e1, Int64.toInt,
        Sim.AluImm.ofInt8_toInt, Shift2.take_eq_setWidth]
    · rw [hpcl 1 (by omega)]
      obtain ⟨v, hv, hW⟩ := rmw_shxd16_ib_run l hm hrip M n hn (by omega)
        (fun j hj => hcan j (by omega)) hs0 ha0 hl0 hsz hmod3 hnr
        (hea M (by simp; omega)) hcw _ hmb hsrc
        (by rw [← Nat.add_zero (M + n)] at hib; simpa using hib) hf
        (fun σ' => by rw [hacc]; exact hspec σ')
      exact ⟨v, hv, WurStore.of_run hfde hW⟩

theorem instrSim_shxdMI16 (l : Bool) : InstrSimFor Enc.enc (ShxdMI16 l) :=
  fun hints k i s σ Q hk hS hpop hpc he hR hstep => instrSim_shxdM16 l hints k i s σ Q hk
    (by obtain ⟨b, ix, e, r, ce, rfl⟩ := hS; exact ⟨b, ix, e, r, _, rfl⟩)
    hpop hpc he hR hstep

theorem instrSim_shxdMCL16 (l : Bool) : InstrSimFor Enc.enc (ShxdMCL16 l) :=
  fun hints k i s σ Q hk hS hpop hpc he hR hstep => instrSim_shxdM16 l hints k i s σ Q hk
    (by obtain ⟨b, ix, e, r, rfl⟩ := hS; exact ⟨b, ix, e, r, _, rfl⟩) hpop hpc he hR hstep

/-- The instructions of batch T4 `shld`/`shrd` at width 16 with a memory destination. -/
def S_t4Shxd16M (i : Instr) : Prop :=
  ShxdMI16 true i ∨ ShxdMCL16 true i ∨ ShxdMI16 false i ∨ ShxdMCL16 false i

theorem instrSim_t4Shxd16M : InstrSimFor Enc.enc S_t4Shxd16M :=
  instrSim_or (instrSim_shxdMI16 true) <| instrSim_or (instrSim_shxdMCL16 true) <|
    instrSim_or (instrSim_shxdMI16 false) (instrSim_shxdMCL16 false)

end KrakenRefinement.Sim.T4
