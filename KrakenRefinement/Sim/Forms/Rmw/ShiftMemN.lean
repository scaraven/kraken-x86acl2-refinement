import KrakenRefinement.Sim.Forms.Rmw.ShiftMem
import KrakenRefinement.Sim.Forms.Rmw.ShiftMNEnc
import KrakenRefinement.Sim.Forms.Rmw.ShiftAgreeN
import KrakenRefinement.Sim.Forms.Rot816.Classify
import KrakenRefinement.Model.Forms.Rmw.Shift8M

/-!
# Stage S4: `rol ror rcl rcr shl shr sar [m]` at 8 and 16 bits

`instrSim_sopMN o w`: Kraken's `o [b + ix + e], count` (address size 64) at width 8 or 16 is
simulated by one model step, for the counts `NCount o w` admits: every count (1, `imm8`, `cl`)
for `shl shr sar`; for the rotates only a literal `imm8` whose masked value (`rotCount`) is at
most the rotation width (`nBound`: 8 or 16 for `rol`/`ror`, 9 or 17 for `rcl`/`rcr`), because the
model's narrow rotation was wrong above it until the round 4 stage P4 translator fix (issue I-6,
which `test/hw/s4` showed for `imm8` as well as `cl` counts; `S_rmwShiftNAll` now has every count). The model runs the `D0`/`C0`/`D2` handler at width 8 (`rmw_grp2b_*_run`) and the
`D1`/`C1`/`D3` handler under `66` at width 16 (`rmw_grp2_*_run`); both mask the count to 5 bits.
The spec's result against Kraken's outcomes is `SAgreeN` (`ShiftAgreeN.lean`); the store and
flags are closed by `rmw_finish_wur`, as in `instrSim_sopM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The counts admitted for a narrow group-2 memory cell: every count for `shl shr sar`; a
literal `imm8` whose masked value is at most `nBound o w` for the rotates. -/
def NCount (o : SOp) (w : Width) (c : ShiftCountExpr) : Prop :=
  match o with
  | .shl | .shr | .sar => True
  | _ => ∃ v, c = .imm8 (.int64 v) ∧ Rot816.rotCount v ≤ nBound o w

/-- `o [b + ix + e], c` at width `w`, address size 64, with an admitted count. -/
def SopMN (o : SOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c) ∧ NCount o w c

/-- Kraken's masked count at width 8 or 16. -/
theorem interpM_eqN [Kraken.Labels] (w : Width) (hw : w = .W8 ∨ w = .W16) (c : ShiftCountExpr)
    (dat : MachineData) (p : Std.Rco Int64) :
    c.interpMasked dat p w = (c.interp dat p).toNat &&& 31 := by
  rcases hw with rfl | rfl <;> rfl

/-- Kraken's masked count of a literal count at width 8 or 16 is `rotCount`. -/
theorem interpMasked_int64N [Host] (k : Nat) (dat : MachineData) (v : Int64) {w : Width}
    (hw : w = .W8 ∨ w = .W16) :
    (ShiftCountExpr.imm8 (.int64 v)).interpMasked dat ⟨Host.addrOf k, nxt k⟩ w =
      Rot816.rotCount v := by
  rcases hw with rfl | rfl <;> rfl

theorem ncount_le [Host] {o : SOp} {w : Width} (hw : w = .W8 ∨ w = .W16) {c : ShiftCountExpr}
    (hc : NCount o w c) (k : Nat) (dat : MachineData) :
    c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w < 32 ∧
      c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w ≤ nBound o w := by
  have hlt : c.interpMasked dat ⟨Host.addrOf k, nxt k⟩ w < 32 := by
    rw [interpM_eqN w hw]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨hlt, ?_⟩
  cases o
  all_goals first
    | (simp only [nBound]; omega)
    | (obtain ⟨v, rfl, hv⟩ := hc
       rw [interpMasked_int64N k dat v hw]
       exact hv)

theorem sopN_opc_facts {w : Width} (hw : w = .W8 ∨ w = .W16) {opc : UInt8}
    (ho : opc = UInt8.ofNat (if w = .W8 then 0xD2 else 0xD3) ∨
      opc = UInt8.ofNat (if w = .W8 then 0xD0 else 0xD1) ∨
      opc = UInt8.ofNat (if w = .W8 then 0xC0 else 0xC1)) : OpFacts opc ∧ ByteFlagU opc w := by
  rcases ho with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlagU; decide⟩

set_option exponentiation.threshold 512 in
theorem cnt_mask31 (y : BitVec 8) :
    (Sail.BitVec.truncate (bits_of_int 31 256 &&& Sail.BitVec.zeroExtend y 256) 6).toNat =
      y.toNat &&& 31 :=
  cnt_mask false y

set_option exponentiation.threshold 512 in
theorem cnt_one31 :
    (Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6).toNat = 1 := cnt_one false

theorem instrSim_sopMN (o : SOp) (w : Width) (hw : w = .W8 ∨ w = .W16)
    (hag : ∀ [SailChoice], SAgreeN o w) : InstrSimFor Enc.enc (SopMN o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl, hnc⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, opc, T, rx, hrex, hsh, hcnt⟩ := enc_sop_mw o w b ix e c hbs
  have hopc : opc = UInt8.ofNat (if w = .W8 then 0xD2 else 0xD3) ∨
      opc = UInt8.ofNat (if w = .W8 then 0xD0 else 0xD1) ∨
      opc = UInt8.ofNat (if w = .W8 then 0xC0 else 0xC1) := by
    cases c with
    | cl => exact .inl hcnt.1
    | imm8 ce => rcases hcnt with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hT4 : T.length ≤ 4 := by
    cases c with
    | cl => rw [hcnt.2]; simp
    | imm8 ce => rcases hcnt with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [Enc.leBytes]
  obtain ⟨hfa, hbf⟩ := sopN_opc_facts hw hopc
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hfc, hfp, hfa', hfz, hfs, hfo⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hnr, hreg,
    hd, hl, hl15, hea, htail⟩ := mem_decode hm hrip hfa hT4 hrex hsh hok hbytes hcan hA
  obtain ⟨hc32, hcb⟩ := ncount_le hw hnc k s.data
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
  have hsz16 : w = .W16 → ∀ σ', (select_operand_size .Mode_64bit false (rxv rx) false pf false
      false false).run σ' = .ok ((wsz w : Nat) : Int) σ' := by
    rintro rfl σ'
    have := select_size_uall hbf hW hopr σ'
    unfold ByteFlagU at hbf
    rw [hbf] at this
    simpa using this
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  have hcm : cmask (rxv rx) = 31 := by
    rw [cmask, hW]; rcases hw with rfl | rfl <;> rfl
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
    obtain ⟨res, out, undef, hspec, hK⟩ := hag x c6 (by rw [hc6]; exact hc32)
      (by rw [hc6]; exact hcb) f s.data.status hfc hfp hfa' hfz hfs hfo
    refine rmw_finish_wur (out := out) (undef := undef) hR he k _ (res.setWidth w.bits) hf hwin
      ?_ hcanL hpc (fun cf pf af zf sf of hWb => hstep _ _ ?_)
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
    refine fin (Sail.BitVec.truncate (bits_of_int 31 256 &&&
      Sail.BitVec.zeroExtend ((s.data.regs.get64 .rcx).setWidth 8) 256) 6) ?_
      fun hspec => WurStore.of_run hfde ?_
    · rw [cnt_mask31, interpM_eqN w hw, ShiftCountExpr.interp]
      congr 2
    · rw [hpcl 0 (by simpa using hl), Nat.add_zero]
      rcases hw with rfl | rfl
      · have hacc1 : (rbAcc 1 (fun j => (bs1[j]?.getD 0).toBitVec) 1).setWidth 64 =
            x.setWidth 64 := hacc
        exact rmw_grp2b_cl_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
          hadr hlck hmod3 o.digit (sop_digit o) hreg hea hcw _ hmb hcx hf
          (fun σ' => by rw [hacc1]; exact hspec σ')
      · exact rmw_grp2_cl_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
          hadr hlck (wsz .W16) (wsz_cases .W16) (hsz16 rfl) hmod3 o.digit (sop_digit o) hreg hea
          hcw _ hmb hcx hf (fun σ' => by rw [hacc, hcm]; exact hspec σ')
  | imm8 ce =>
    rcases hcnt with ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩
    · simp only [List.length_nil, Nat.add_zero] at hl
      refine fin (Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6) ?_
        fun hspec => WurStore.of_run hfde ?_
      · rw [cnt_one31, interpM_eqN w hw, ShiftCountExpr.interp]
        rw [hlen] at hv
        have : (@ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩).toBitVec = 1#64 := by
          have h1 := BitVec.ofInt_toInt (x := (@ConstExpr.interp! _ ce
            ⟨Host.addrOf k, nxt k⟩).toBitVec)
          rw [show (@ConstExpr.interp! _ ce ⟨Host.addrOf k, nxt k⟩).toBitVec.toInt = 1 from hv]
            at h1
          exact h1.symm
        rw [this]; rfl
      · rw [hpcl 0 (by simpa using hl), Nat.add_zero]
        rcases hw with rfl | rfl
        · have hacc1 : (rbAcc 1 (fun j => (bs1[j]?.getD 0).toBitVec) 1).setWidth 64 =
              x.setWidth 64 := hacc
          exact rmw_grp2b_one_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
            hadr hlck hmod3 o.digit (sop_digit o) hreg hea hcw _ hmb hf
            (fun σ' => by rw [hacc1]; exact hspec σ')
        · exact rmw_grp2_one_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
            hadr hlck (wsz .W16) (wsz_cases .W16) (hsz16 rfl) hmod3 o.digit (sop_digit o) hreg
            hea hcw _ hmb hf (fun σ' => by rw [hacc, hcm]; exact hspec σ')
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
      refine fin (Sail.BitVec.truncate (bits_of_int 31 256 &&&
        Sail.BitVec.zeroExtend (BitVec.ofInt 8 (@ConstExpr.interp! _ ce
          ⟨(ctxAt Enc.enc hints k).addr,
            (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) 256) 6) ?_
        fun hspec => WurStore.of_run hfde ?_
      · rw [cnt_mask31, interpM_eqN w hw, ShiftCountExpr.interp, e1, Int64.toInt,
          Sim.AluImm.ofInt8_toInt, Shift2.take_eq_setWidth]
      · rw [hpcl 1 hl]
        rcases hw with rfl | rfl
        · have hacc1 : (rbAcc 1 (fun j => (bs1[j]?.getD 0).toBitVec) 1).setWidth 64 =
              x.setWidth 64 := hacc
          exact rmw_grp2b_ib_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
            hadr hlck hmod3 hnr o.digit (sop_digit o) hreg hea hcw _ hmb hib hf
            (fun σ' => by rw [hacc1]; exact hspec σ')
        · exact rmw_grp2_ib_run hm hrip M d hd (by omega) (fun j hj => hcan j (by omega)) hseg
            hadr hlck (wsz .W16) (wsz_cases .W16) (hsz16 rfl) hmod3 hnr o.digit (sop_digit o) hreg
            hea hcw _ hmb hib hf (fun σ' => by rw [hacc, hcm]; exact hspec σ')

end KrakenRefinement.Sim.Rmw
