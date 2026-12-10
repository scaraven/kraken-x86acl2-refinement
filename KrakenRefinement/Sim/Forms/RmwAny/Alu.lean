import KrakenRefinement.Sim.Forms.RmwAny.Kraken
import KrakenRefinement.Sim.Forms.RmwAny.Enc
import KrakenRefinement.Model.Forms.RmwAny.ExecK
import KrakenRefinement.Sim.Forms.Rmw.AluMI

/-!
# Stage T5: `op [m], r`, `op r, [m]`, `op [m], imm` for `add or and sub xor cmp test` at any
address-size-64 operand

`BopMRAny o w`, `BopRMAny o w`, `BopMIAny o w`: S4's `BopMR`, `BopRM`, `BopMI` with the memory
operand any `mA : AddrExpr` (base register with an optional index, rip-relative, absolute, index
only). The proofs are S4's (`instrSim_bopMR` …) with S7's operand bridge: `GShape` for `AShape`
(`enc_gshape`, `ff_gshape`), `mem_decode_any` for `mem_decode`, Kraken's address `kAny` for `kA`,
and, for `op [m], imm`, the model run `rmw_ei_run_k` whose effective address is taken at the
immediate's length (rip-relative: relative to the end of the instruction).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `op [mA], r` at width `w`, address size 64, any operand `mA`. -/
def BopMRAny (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ mA r, i = .regular .W64 w (o.mk (.mem mA) (.regOrMem (.reg r)))

/-- `op r, [mA]` at width `w`, address size 64, any operand `mA`. -/
def BopRMAny (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ r mA, i = .regular .W64 w (o.mk (.reg r) (.regOrMem (.mem mA)))

/-- `op [mA], imm` at width `w`, address size 64, any operand `mA`. -/
def BopMIAny (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 w (o.mk (.mem mA) (.imm c))

theorem kAny_ctx {hints : Nat → Enc.enc.Hint} [Host] (k : Nat) (regs : Reg64s) (mA : AddrExpr)
    {bs : List UInt8} (hlen : bs.length = Host.layout.instrSize k) :
    kAny k regs mA = krAddrAny regs mA
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
  simp only [kAny, nxt, ctxAt, hlen]

theorem instrSim_bopMRAny (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopMRAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_bop_mrAny o w mA r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts_all o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
    hd, hl, hl15, hea, -⟩ :=
    mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := bop_mr_any k o mA r s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  obtain ⟨out, undef, hspec, hflags⟩ :=
    bop_spec_all o w (BitVec.ofInt w.bits (Int.ofBytes bs1)) (s.data.regs.get r) f
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  refine rmw_finish hR he o k _ _ _ hf hflags hwin ?_ hcanL hpc hstep
  rw [hfde, ← hlen]
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [hl]
  rw [hl] at hcan
  rw [← hreg] at hnc
  have hx := rmw_eg_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
    (select_size_all hbf hW hopr) hmod3 o.n (n_ne_38 o)
    (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) (hea 0#3 rfl) hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact hspec σ')
  rw [hl] at hx
  exact hx

theorem instrSim_bopRMAny (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopRMAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_bop_rmAny o w r mA) hbs
  have hT0 := tail_nil hT
  subst hT0
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hlog := hm.log_register_writes
  obtain ⟨bs1, hl1, hstep⟩ := bop_rm_any k o r mA s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  by_cases ht : o = .test
  · subst ht
    simp only [↓reduceIte] at hsh
    obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts_all .test w
    obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
      hd, hl, hl15, hea, -⟩ :=
      mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok hbytes hcan hA
    have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
    rw [← hreg] at hnc
    obtain ⟨out, undef, hspec, hflags⟩ :=
      bop_spec_all .test w (BitVec.ofInt w.bits (Int.ofBytes bs1)) (s.data.regs.get r) f
    refine rr_finish_all hR .test k r _ hf
      (fun σ hσ => by simpa only [kst_test_comm] using hflags σ hσ) ?_ hcanL hpc hstep
    rw [hfde, ← hlen]
    simp only [List.length_nil, Nat.add_zero] at hl
    rw [hl] at hcan ⊢
    exact rmw_eg_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (select_size_all hbf hW hopr) hmod3 BOp.test.n (n_ne_38 _)
      (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) (hea 0#3 rfl) hcw _ hmb
      hf (hnc.read σ s.data.regs (hA _))
      (fun σ' => by rw [rbAcc_wsz]; exact hspec σ')
  · simp only [ht, ↓reduceIte] at hsh
    obtain ⟨hfa, hisGE, hnum, hbf⟩ := geOpc_facts_all o ht w
    obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
      hd, hl, hl15, hea, -⟩ :=
      mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok hbytes hcan hA
    have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
    rw [← hreg] at hnc
    obtain ⟨out, undef, hspec, hflags⟩ :=
      bop_spec_all o w (s.data.regs.get r) (BitVec.ofInt w.bits (Int.ofBytes bs1)) f
    refine rr_finish_all hR o k r _ hf hflags ?_ hcanL hpc hstep
    rw [hfde, ← hlen]
    simp only [List.length_nil, Nat.add_zero] at hl
    rw [hl] at hcan ⊢
    refine rmw_ge_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (select_size_all hbf hW hopr) hmod3 o.n
      (fun sr tr => by rw [dispatch_ge _ _ _ _ _ _ _ hisGE hlck, hnum]) (hea 0#3 rfl) hcw _ hmb
      hf (hnc.read σ s.data.regs (hA _))
      (fun σ' => by rw [rbAcc_wsz]; exact hspec σ') ?_
    rw [writes_ge o ht]
    cases hwr : o.writes
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hnc.write σ s.data.regs _ hlog (hA _), setWidth_res_all]

theorem isz_bits {isz : Nat} (h : isz = 1 ∨ isz = 2 ∨ isz = 4) (v : Int) :
    (bits_of_int (isz : Int) 3).toNat = (Enc.leBytes v isz).length := by
  rw [leBytes_length]; rcases h with rfl | rfl | rfl <;> rfl

theorem instrSim_bopMIAny (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopMIAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, opc, isz, rx, hrex, hsh, hmi⟩ := enc_bop_miAny o w mA c hbs
  generalize hv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hsh hmi
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hisz : isz = 1 ∨ isz = 2 ∨ isz = 4 := by
    rcases hmi with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩
    · cases w <;> simp [fsz]
    · exact .inl rfl
  have hfa : OpFacts opc := by
    rcases hmi with ⟨rfl, -, -⟩ | ⟨-, -, rfl, -, -⟩
    · cases w <;> cases o <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact op83_facts
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hreg,
    hd, hl, hl15, hea, htail⟩ :=
    mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp; omega) hrex hsh hok hbytes hcan hA
  have hea' := hea _ (isz_bits hisz v)
  obtain ⟨bs1, hl1, hstep⟩ := bop_mi_any k o mA c s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
  rw [immW_eq (hints := hints) k w c hlen, hv] at hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  obtain ⟨out, undef, hspec, hflags⟩ :=
    bop_spec_all o w (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v) f
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  refine rmw_finish hR he o k _ _ _ hf hflags hwin ?_ hcanL hpc hstep
  rw [hfde, ← hlen]
  simp only [leBytes_length] at hl htail
  rw [hl] at hcan hea' hcw hmb ⊢
  have hrd : (rme_size .Mode_64bit isz (s.pc.toBitVec + BitVec.ofNat 64 (M + d)) 1 ":X" false
      { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (BitVec.ofInt (8 * isz) v) 256) σ := by
    rw [Rep.rme_sizeN_run hm hrip isz (by omega)
      (fun j hj => by rw [add_ofNat_add_ofNat]; exact hcan _ (by omega)) _ htail 1 (by decide),
      rbAcc_leBytes]
  have hsp : ∀ σ', (gpr_arith_logic_spec (wsz w) o.n
      ((rbAcc (wsz w) (fun j => (bs1[j]?.getD 0).toBitVec) (wsz w)).setWidth 64)
      (bits_of_int (loghead_int (ash_left_int ((wsz w : Nat) : Int) 3)
        (BitVec.ofInt (8 * isz) v).toInt) 64) f).run σ' =
      .ok ((o.res (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)).setWidth 64,
        out, undef) σ' := by
    intro σ'; rw [rbAcc_wsz, imm_b hmi]; exact hspec σ'
  rcases hmi with ⟨rfl, rfl, -⟩ | ⟨ht, hw8, rfl, rfl, -⟩
  · exact rmw_ei_run_k hm hrip M d (fsz w) hd (by cases w <;> simp [fsz])
      (by cases w <;> simp [fsz]) (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size_all o w hW hopr σ').1)
      (fun σ' => (ei_size_all o w hW hopr σ').2) hmod3 o.n
      (fun sr tr => gi_dispatch_mem o w pf (rxv rx) modrm sib hlck hreg sr tr) hea' hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
  · exact rmw_ei_run_k hm hrip M d 1 hd (by decide) (by decide)
      (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').1)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').2) hmod3 o.n
      (fun sr tr => dispatch83_mem o pf (rxv rx) modrm sib hlck hreg ht sr tr) hea' hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp

end KrakenRefinement.Sim.Rmw
