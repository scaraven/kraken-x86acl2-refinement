import KrakenRefinement.Sim.Forms.RmwAny.ShiftN
import KrakenRefinement.Sim.Forms.Rmw.ShxdMem

/-!
# Stage T5: `shld`/`shrd [m], r, imm8|cl` at 32 and 64 bits, any address-size-64 operand

`ShxdMAny l w`: S4b's `ShxdM` with the memory operand any `mA : AddrExpr`. The proof is S4b's
(`Sim/Forms/Rmw/ShxdMem.lean`) with S7's `enc_gshape`, `operand_any` and `gshape_split` for
`enc_ashape_ix`, `operand_ix` and `cshape_split`, Kraken's address `kAny`, and the model runs
`rmw_shxd_ib_run_k`/`rmw_shxd_cl_run_k` (effective address at the immediate's length).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Shift2 KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `shld` (`l`) or `shrd [mA], r, c` at width `w`, address size 64. -/
def ShxdMAny (l : Bool) (w : Width) (i : Instr) : Prop :=
  ∃ mA r c, i = .regular .W64 w (shxdOperation l (.mem mA) (.low r w) c)

theorem instrSim_shxdMAny (l : Bool) (w : Width) (hw : w = .W32 ∨ w = .W64)
    (hag : ∀ [SailChoice], XAgree l w) : InstrSimFor Enc.enc (ShxdMAny l w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, r, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (forms_shxdAny l hw8 mA r c) hbs
  have hpre : (Enc.opsz w).1 = [] := by rcases hw with rfl | rfl <;> rfl
  have hrc : Enc.regCode (.low r w) = { num := Enc.regNum r } := by
    rcases hw with rfl | rfl <;> rfl
  rw [hpre, hrc] at hsh
  rw [hrc] at hrex
  change GShape _ _ ([] ++ rx ++ [0x0f, shxdByte l c]) (Enc.regNum r) mA T bs at hsh
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [opsz_W] at hW
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hfc, hfp, hfa', hfz, hfs, hfo⟩ := Sim.AluImm.flagsAgree_bits hR.flags hf
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hA
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n + T.length := by simp at hl; omega
  have hT1 : T.length ≤ 1 := by
    cases c with
    | cl => simp [tail_nil hT]
    | imm8 ce => rw [(tail_num hT).1]; simp [Enc.leBytes]
  have hl15 : bs.length ≤ 15 := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega))
    (fun pn => by rw [shxdByte_bv]; exact shxd_op_facts l (cntImm c) pn) (shxdByte_cr l c)
    hmbm hsib M (by simp; omega)
  rw [shxdByte_bv] at hfde
  have htail : ∀ j < T.length, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((T[j]?.getD 0).toBitVec) := by
    intro j hj
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this; omega
    have := bytes_tail hXT hbytes j hj
    rwa [hXl] at this
  -- Kraken's step
  obtain ⟨bs1, hl1, hstep⟩ := shxd_mem_any k hw l mA r c s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hsz : ∀ σ', (select_operand_size .Mode_64bit false (rxv rx) false (pfOf 0x0F#8 pn) false
      false false).run σ' = .ok ((wsz w : Nat) : Int) σ' := by
    intro σ'
    rcases hw with rfl | rfl
    · exact select_operand_size_norexw (by simpa using hW) (pfOf_opr _ _) σ'
    · exact select_operand_size_rexw (by simpa using hW) _ σ'
  have hsz48 : wsz w = 4 ∨ wsz w = 8 := by rcases hw with rfl | rfl <;> simp [wsz]
  have hsrc := shxd_src_run hw hA (rex := rxv rx) r hRb (σ := σ)
  rw [← hreg] at hsrc
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  generalize s.data.regs.get (.low r w) = y at hstep hsrc
  have hcm : cmask (rxv rx) = if decide (w = .W64) = true then 63 else 31 := by
    rw [cmask, hW]
  -- The common finish, from the model's count `c6` (equal to Kraken's) and the model's run.
  have fin : ∀ c6 : BitVec 6,
      c6.toNat = c.interpMasked s.data ⟨Host.addrOf k, nxt k⟩ w →
      (∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l (wsz w) (x.setWidth 64) (y.setWidth 64) c6 f).run σ' =
          .ok (res, false, out, undef) σ') →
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
    obtain ⟨res, out, undef, hspec, hK⟩ := hag x y c6 hlt f s.data.status hfc hfp hfa' hfz hfs hfo
    refine rmw_finish_wur (out := out) (undef := undef) hR he k _ (res.setWidth w.bits) hf hwin
      ?_ hcanL hpc (fun cf pf af zf sf of hWb => hstep _ _ ?_)
    · rw [res_wsz]; exact hrun hspec
    · rw [← hc6]; exact hK cf pf af zf sf of hWb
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
      fun hspec => WurStore.of_run hfde ?_
    · rw [hcm, cnt_mask, interpM_eq w hw, ShiftCountExpr.interp]
      congr 2
    · rw [hpcl 0 (by simpa using hl'), Nat.add_zero]
      exact rmw_shxd_cl_run_k l hm hrip M n hn (by simp at hl'; omega)
        (fun j hj => hcan j (by simp at hl'; omega)) (pfOf_seg _ _) (pfOf_adr _ _) (pfOf_lck _ _)
        (wsz w) hsz48 hsz hmod3 (hea M _ (by simp; omega) rfl) hcw _ hmb hsrc hcx hf
        (fun σ' => by rw [hacc]; exact hspec σ')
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
      fun hspec => WurStore.of_run hfde ?_
    · rw [hcm, cnt_mask, interpM_eq w hw, ShiftCountExpr.interp, e1, Int64.toInt,
        Sim.AluImm.ofInt8_toInt, Shift2.take_eq_setWidth]
    · rw [hpcl 1 (by omega)]
      exact rmw_shxd_ib_run_k l hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
        (pfOf_seg _ _) (pfOf_adr _ _) (pfOf_lck _ _) (wsz w) hsz48 hsz hmod3
        (hea M _ (by simp; omega) (by rw [hT1']; rfl)) hcw _ hmb hsrc
        (by rw [← Nat.add_zero (M + n)] at hib; simpa using hib) hf
        (fun σ' => by rw [hacc]; exact hspec σ')

end KrakenRefinement.Sim.Rmw
