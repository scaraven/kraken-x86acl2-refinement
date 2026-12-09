import KrakenRefinement.Sim.Forms.Rmw.ShiftAgree64
import KrakenRefinement.Sim.Forms.Rmw.ShiftMEnc
import KrakenRefinement.Sim.Forms.Rmw.FinishWur
import KrakenRefinement.Sim.Forms.Rmw.UnaryMem

/-!
# Stage S4: `rol ror rcl rcr shl shr sar [m]` at 32 and 64 bits

`instrSim_sopM o w`: Kraken's `o [b + ix + e], count` (address size 64, count 1, `imm8` or `cl`)
at width 32 or 64 is simulated by one model step. The model runs the `D1`, `C1` or `D3` handler
with a memory operand (`rmw_grp2_one_run`, `rmw_grp2_ib_run`, `rmw_grp2_cl_run`): it loads the
operand at the effective address, masks the count (`cmask`), runs the group-2 spec, writes the
flags (`write_user_rflags`, undefined bits from the choice source) and stores the result at the
same address. The spec's result against Kraken's outcomes is `SAgree` (`ShiftAgree32/64`); the
store and flags are closed by `rmw_finish_wur`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- `o [b + ix + e], c` at width `w`, address size 64. -/
def SopM (o : SOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)

set_option exponentiation.threshold 512 in
theorem cnt_mask (W : Bool) (y : BitVec 8) :
    (Sail.BitVec.truncate (bits_of_int (if W = true then 63 else 31) 256 &&&
      Sail.BitVec.zeroExtend y 256) 6).toNat = y.toNat &&& (if W = true then 63 else 31) := by
  have h31 : (get_slice_int 256 31 0).toNat = 31 := by decide
  have h63 : (get_slice_int 256 63 0).toNat = 63 := by decide
  cases W <;> simp only [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, bits_of_int,
    BitVec.toNat_and, BitVec.toNat_setWidth, h31, h63, Bool.false_eq_true, ↓reduceIte] <;>
    rw [Nat.and_comm]
  · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod]; omega

set_option exponentiation.threshold 512 in
theorem cnt_one (W : Bool) :
    (Sail.BitVec.truncate (bits_of_int (if W = true then 63 else 31) 256 &&& 1#256) 6).toNat =
      1 := by
  cases W <;> decide

theorem sop_opc_facts {opc : UInt8} (ho : opc = 0xD1 ∨ opc = 0xD3 ∨ opc = 0xC1) {w : Width}
    (hw : w = .W32 ∨ w = .W64) : OpFacts opc ∧ ByteFlagU opc w := by
  rcases ho with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlagU; decide⟩

theorem sop_digit (o : SOp) : Digit o.digit := by
  cases o <;> simp [Digit, SOp.digit]

theorem res_wsz (w : Width) (res : BitVec 64) :
    ((res.setWidth w.bits).setWidth 64).setWidth (8 * wsz w) = res.setWidth (8 * wsz w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := wsz_bits w
  have h64 : i < 64 := by rcases wsz_cases w with h | h | h | h <;> omega
  simp [BitVec.getLsbD_setWidth, h64, show i < w.bits by omega]

theorem WurStore.of_run [SailChoice] {a b : SailM Unit} {σ : XState} (h : a.run σ = b.run σ)
    {f out undef : BitVec 32} {m : Std.ExtHashMap Nat (BitVec 8)} {nrip : BitVec 64}
    (hb : WurStore b σ f out undef m nrip) : WurStore a σ f out undef m nrip := by
  obtain ⟨c, p, a', z, s, o, cs, h1, h2, h3, h4, h5, h6, h7⟩ := hb
  exact ⟨c, p, a', z, s, o, cs, h1, h2, h3, h4, h5, h6, h.trans h7⟩

/-- Kraken's masked count at width 32 or 64. -/
theorem interpM_eq [Kraken.Labels] (w : Width) (hw : w = .W32 ∨ w = .W64) (c : ShiftCountExpr)
    (dat : MachineData) (p : Std.Rco Int64) :
    c.interpMasked dat p w = (c.interp dat p).toNat &&& (if decide (w = .W64) = true then 63 else 31) := by
  rcases hw with rfl | rfl <;> rfl

theorem kmask_lt [Kraken.Labels] (w : Width) (hw : w = .W32 ∨ w = .W64) (c : ShiftCountExpr) (dat : MachineData)
    (p : Std.Rco Int64) : c.interpMasked dat p w < w.bits := by
  rcases hw with rfl | rfl <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem instrSim_sopM (o : SOp) (w : Width) (hw : w = .W32 ∨ w = .W64)
    (hag : ∀ [SailChoice], SAgree o w) : InstrSimFor Enc.enc (SopM o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨hok, -, opc, T, rx, hrex, hsh, hcnt⟩ := enc_sop_m o hw8 b ix e c hbs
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
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hnr, hreg,
    hd, hl, hl15, hea, htail⟩ := mem_decode hm hrip hfa hT4 hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := sop_mem_all k o b ix e c s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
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
          (wrN (wsz w) σ.mem (@krAddrIx _ s.data.regs b ix e
            ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr +
              Int64.ofNat bs.length⟩) (res.setWidth (8 * wsz w)))
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro c6 hc6 hrun
    have hlt : c6.toNat < w.bits := by
      rw [hc6]; exact kmask_lt w hw _ _ _
    obtain ⟨res, out, undef, hspec, hK⟩ := hag x c6 hlt f s.data.status hfc hfp hfa' hfz hfs hfo
    refine rmw_finish_wur (out := out) (undef := undef) hR he k _ (res.setWidth w.bits) hf hwin ?_ hcanL hpc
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
        hlck (wsz w) (wsz_cases w) hsz hmod3 o.digit (sop_digit o) hreg hea hcw _ hmb hcx hf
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
          hadr hlck (wsz w) (wsz_cases w) hsz hmod3 o.digit (sop_digit o) hreg hea hcw _ hmb hf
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
        exact rmw_grp2_ib_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
          hadr hlck (wsz w) (wsz_cases w) hsz hmod3 hnr o.digit (sop_digit o) hreg hea hcw _ hmb
          hib hf (fun σ' => by rw [hacc]; exact hspec σ')

end KrakenRefinement.Sim.Rmw
