import KrakenRefinement.Sim.Forms.RmwAny.Unary
import KrakenRefinement.Sim.Forms.Rmw.ShiftMem

/-!
# Stage T5: `rol ror rcl rcr shl shr sar [m]` at 32 and 64 bits, any address-size-64 operand

`SopMAny o w`: S4's `SopM` with the memory operand any `mA : AddrExpr`. The proof is S4's
(`Sim/Forms/Rmw/ShiftMem.lean`) with the operand bridge of `RmwAny/Alu.lean`; the `C1 ib` form
runs `rmw_grp2_ib_run_k`, whose effective address is taken at the one immediate byte.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `o [mA], c` at width `w`, address size 64. -/
def SopMAny (o : SOp) (w : Width) (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 w (o.mk (.mem mA) c)

theorem instrSim_sopMAny (o : SOp) (w : Width) (hw : w = .W32 ∨ w = .W64)
    (hag : ∀ [SailChoice], SAgree o w) : InstrSimFor Enc.enc (SopMAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨hok, -, opc, T, rx, hrex, hsh, hcnt⟩ := enc_sop_mAny o hw8 mA c hbs
  have hopc : opc = 0xD1 ∨ opc = 0xD3 ∨ opc = 0xC1 := by
    cases c with
    | cl => exact .inr (.inl hcnt.1)
    | imm8 ce => rcases hcnt with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hT4 : T.length ≤ 4 := by
    cases c with
    | cl => rw [hcnt.2]; simp
    | imm8 ce => rcases hcnt with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [Enc.leBytes]
  obtain ⟨hfa, hbf⟩ := sop_opc_facts hopc hw
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hfc, hfp, hfa', hfz, hfs, hfo⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hreg,
    hd, hl, hl15, hea, htail⟩ := mem_decode_any hm hrip hfa (by rw [hpc]; rfl) hT4 hrex hsh hok
        hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := sop_mem_any k o mA c s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hsz : ∀ σ', (select_operand_size .Mode_64bit false (rxv rx) false pf false false
      false).run σ' = .ok ((wsz w : Nat) : Int) σ' := by
    intro σ'
    have := select_size_uall hbf hW hopr σ'
    unfold ByteFlagU at hbf
    rw [hbf] at this
    simpa [hw8] using this
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  have hcm : cmask (rxv rx) = if decide (w = .W64) = true then 63 else 31 := by
    rw [cmask, hW]
  -- The common finish, from the model's count `c6` (equal to Kraken's) and the model's run.
  have fin : ∀ c6 : BitVec 6,
      c6.toNat = c.interpMasked s.data ⟨Host.addrOf k, nxt k⟩ w →
      (∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX o.digit (wsz w) (x.setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        WurStore (x86_fetch_decode_execute ()) σ f out undef
          (wrN (wsz w) σ.mem (@krAddrAny _ s.data.regs mA
            ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr +
              Int64.ofNat bs.length⟩) (res.setWidth (8 * wsz w)))
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro c6 hc6 hrun
    have hlt : c6.toNat < w.bits := by
      rw [hc6]; exact kmask_lt w hw _ _ _
    obtain ⟨res, out, undef, hspec, hK⟩ := hag x c6 hlt f s.data.status hfc hfp hfa' hfz hfs hfo
    refine rmw_finish_wur (out := out) (undef := undef) hR he k _ (res.setWidth w.bits) hf hwin ?_
        hcanL hpc
      (fun cf pf af zf sf of hWb => hstep _ _ ?_)
    · rw [res_wsz]; exact hrun hspec
    · rw [← hc6]; exact hK cf pf af zf sf of hWb
  have hpcl : ∀ j, bs.length = M + d + j →
      s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
        s.pc.toBitVec + BitVec.ofNat 64 (M + d + j) := by
    intro j hj; rw [← hlen, hj]
  cases c with
  | cl =>
    obtain ⟨rfl, rfl⟩ := hcnt
    simp only [List.length_nil, Nat.add_zero] at hl
    have hcx := hA .rcx
    refine fin (Sail.BitVec.truncate (bits_of_int (cmask (rxv rx)) 256 &&&
      Sail.BitVec.zeroExtend ((s.data.regs.get64 .rcx).setWidth 8) 256) 6) ?_
      fun hspec => WurStore.of_run hfde ?_
    · rw [hcm, cnt_mask, interpM_eq w hw, ShiftCountExpr.interp]
      congr 2
    · rw [hpcl 0 (by simpa using hl), Nat.add_zero]
      exact rmw_grp2_cl_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg hadr
        hlck (wsz w) (wsz_cases w) hsz hmod3 o.digit (sop_digit o) hreg (hea 0#3 rfl) hcw _ hmb hcx
            hf
        (fun σ' => by rw [hacc]; exact hspec σ')
  | imm8 ce =>
    rcases hcnt with ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩
    · simp only [List.length_nil, Nat.add_zero] at hl
      refine fin (Sail.BitVec.truncate (bits_of_int (cmask (rxv rx)) 256 &&& 1#256) 6) ?_
        fun hspec => WurStore.of_run hfde ?_
      · rw [hcm, cnt_one, interpM_eq w hw, ShiftCountExpr.interp]
        rw [hlen] at hv
        have : (@ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩).toBitVec = 1#64 := by
          have h1 := BitVec.ofInt_toInt (x := (@ConstExpr.interp! _ ce
            ⟨Host.addrOf k, nxt k⟩).toBitVec)
          rw [show (@ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩).toBitVec.toInt = 1 from hv]
            at h1
          exact h1.symm
        rw [this]; split <;> rfl
      · rw [hpcl 0 (by simpa using hl), Nat.add_zero]
        exact rmw_grp2_one_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
          hadr hlck (wsz w) (wsz_cases w) hsz hmod3 o.digit (sop_digit o) hreg (hea 0#3 rfl) hcw _
              hmb hf
          (fun σ' => by rw [hacc]; exact hspec σ')
    · have hT1 : (Enc.leBytes (@ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt 1).length = 1 := by
        simp [Enc.leBytes]
      rw [hT1] at hl
      have hib := htail 0 (by rw [hT1]; omega)
      rw [BitVec.add_zero, leBytes_one] at hib
      have e1 : @ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩ =
          @ConstExpr.interp! _ ce ⟨(ctxAt Enc.enc hints k).addr,
            (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
        simp only [nxt, ctxAt, hlen]
      refine fin (Sail.BitVec.truncate (bits_of_int (cmask (rxv rx)) 256 &&&
        Sail.BitVec.zeroExtend (BitVec.ofInt 8 (@ConstExpr.interp! _ ce
          ⟨(ctxAt Enc.enc hints k).addr,
            (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) 256) 6) ?_
        fun hspec => WurStore.of_run hfde ?_
      · rw [hcm, cnt_mask, interpM_eq w hw, ShiftCountExpr.interp, e1, Int64.toInt,
          Sim.AluImm.ofInt8_toInt, Shift2.take_eq_setWidth]
      · rw [hpcl 1 hl]
        exact rmw_grp2_ib_run_k hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
          hadr hlck (wsz w) (wsz_cases w) hsz hmod3 o.digit (sop_digit o) hreg
          (hea 1#3 (by rw [hT1]; rfl)) hcw _ hmb hib hf (fun σ' => by rw [hacc]; exact hspec σ')

end KrakenRefinement.Sim.Rmw
