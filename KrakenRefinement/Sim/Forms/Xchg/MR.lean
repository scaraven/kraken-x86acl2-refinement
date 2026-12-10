import KrakenRefinement.Sim.Forms.Xchg.RR
import KrakenRefinement.Sim.Forms.Rmw.AluMR

/-!
# Stage T1 (`xchg`): `xchg [b + ix + e], r` at every width, address size 64

`instrSim_xchgMR w`: the encoder emits `86`/`87 /r` with `r` in `reg` and the memory operand in
`r/m` (`enc_xchg_mr`; never the accumulator form, and never a `lock` prefix). The model
(`xchg_mem_run`) loads `w` bytes at the effective address, reads `r`, stores `r`'s low bytes at the
same address and then writes the loaded value to `r`. Kraken (`xchg_mr_all`) loads at the same
address (`kA`, computed from the registers before the instruction), stores `r` there and writes
the loaded value to `r`, in the same order. If `r` is the base or index register, both sides
computed the address before writing `r`, so the store and the load use the same address on both
sides. `sim_storeN_gpr_rip` is the simulation step for "store, then write one GPR, then `rip`".
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Xchg
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.Xchg

theorem enc_xchg_mr {L : Labels} {a : Int64} {h : Enc.Hint} (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (.xchg (.mem ⟨some (.reg b), ix, e⟩) r)) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [xOpc w] [[]]) >>=
        Enc.firstFit L a := by
  cases w <;> simp [Enc.encodeAt, Enc.operationForms, Enc.xchgOp, Enc.opsz, Enc.byteOr, xOpc]

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step storing the `n` bytes of `v` at `a`, then writing GPR `r` with `vr`, then
`rip`; Kraken stores at the same address, writes the same register and keeps the rest. -/
theorem sim_storeN_gpr_rip {n : Nat} (hn : n ≤ 8) (hR : R E hints s σ) (he : Encodable E hints)
    (r : Reg64) {a pc vr : BitVec 64} {v : BitVec (8 * n)}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (gprSet σ.regs r vr).insert .rip pc, mem := wrN n σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt)
    (hregs : s'.data.regs = s.data.regs.set64 r vr) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  have hfr : ∀ q, ¬ Tracked q → ((gprSet σ.regs r vr).insert .rip pc).get? q = σ.regs.get? q :=
    fun q hq => by
      rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
        get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hq r).symm]
  have hfl : ((gprSet σ.regs r vr).insert .rip pc).get? .rflags = σ.regs.get? .rflags := by
    rw [get?_insert_ne (by decide), rflags_gprSet]
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, frame_of_storeN hwin rfl hfr hf (hfl.trans hf) rfl,
    sameDom_storeN hwin hd⟩
  refine R.of_storeN hn hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf hfl) ⟨?_, hcan⟩ ?_
  · refine RegsAgree.set hR.regs r vr hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf (hfl.trans hf) rfl

end Post

theorem instrSim_xchgMR (w : Width) : InstrSimFor Enc.enc (XchgMR w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_xchg_mr w b ix e r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hopx, hb86⟩ := xOpc_facts w
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := xchg_mr_all k b ix e r s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb hwin
  obtain ⟨-, hQ, hC⟩ := storeW_all hstep
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  rw [← hreg] at hnc
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 bs.length) := hcan _ (Nat.le_refl _)
  simp only [List.length_nil, Nat.add_zero] at hl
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
