import KrakenRefinement.Sim.Forms.Rmw.Finish

/-!
# Stage S4: `op [m], r` and `op r, [m]` for `add or and sub xor cmp test` at every width

`instrSim_bopMR o w`: Kraken's `op [b + ix + e], r` (address size 64) at width `w` is simulated
by one model step. The model runs the E-G handler (`00 08 20 28 30 38 84` / `+1`), which loads
`wsz w` bytes at the effective address, computes `gpr_arith_logic_spec`, writes the result back
to the same address (not for `cmp`/`test`), the flags and `rip`; `rmw_finish` closes the step.

`instrSim_bopRM o w`: `op r, [m]`. The model runs the G-E handler (`02 0A 22 2A 32 3A` / `+1`),
which loads the memory operand as the source and writes the register (not for `cmp`); `test r, [m]`
has no G-E form and is encoded and decoded as the E-G `84`/`85` with the operands swapped, `and`
being commutative. `rr_finish_all` closes the step.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- `op [b + ix + e], r` at width `w`, address size 64. -/
def BopMR (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e r, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg r)))

/-- `op r, [b + ix + e]` at width `w`, address size 64. -/
def BopRM (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 w (o.mk (.reg r) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

theorem egOpc_facts_all (o : BOp) (w : Width) :
    OpFacts (egOpc o w) ∧ IsEG (egOpc o w).toBitVec ∧ egNum (egOpc o w).toBitVec = o.n ∧
      ByteFlag (egOpc o w) w := by
  cases w <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsEG; decide,
      by decide, by unfold ByteFlag; decide⟩

theorem geOpc_facts_all (o : BOp) (ho : o ≠ .test) (w : Width) :
    OpFacts (geOpc o w) ∧ IsGE (geOpc o w).toBitVec ∧ geNum (geOpc o w).toBitVec = o.n ∧
      ByteFlag (geOpc o w) w := by
  cases w <;> cases o <;> first | exact absurd rfl ho |
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsGE; decide,
      by decide, by unfold ByteFlag; decide⟩

theorem rbAcc_wsz (w : Width) (bs : List UInt8) :
    (rbAcc (wsz w) (fun j => (bs[j]?.getD 0).toBitVec) (wsz w)).setWidth 64 =
      (BitVec.ofInt w.bits (Int.ofBytes bs)).setWidth 64 := by
  cases w <;> rw [rbAccN_ofBytes] <;> rfl

theorem instrSim_bopMR (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopMR o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_bop_mr o w b ix e r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts_all o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := bop_mr_all k o b ix e r s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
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
    (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) hea hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact hspec σ')
  rw [hl] at hx
  exact hx

theorem instrSim_bopRM (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopRM o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_bop_rm o w r b ix e) hbs
  have hT0 := tail_nil hT
  subst hT0
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hlog := hm.log_register_writes
  obtain ⟨bs1, hl1, hstep⟩ := bop_rm_all k o r b ix e s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  by_cases ht : o = .test
  · subst ht
    simp only [↓reduceIte] at hsh
    obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts_all .test w
    obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
      hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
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
      (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) hea hcw _ hmb hf
      (hnc.read σ s.data.regs (hA _))
      (fun σ' => by rw [rbAcc_wsz]; exact hspec σ')
  · simp only [ht, ↓reduceIte] at hsh
    obtain ⟨hfa, hisGE, hnum, hbf⟩ := geOpc_facts_all o ht w
    obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
      hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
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
      (fun sr tr => by rw [dispatch_ge _ _ _ _ _ _ _ hisGE hlck, hnum]) hea hcw _ hmb hf
      (hnc.read σ s.data.regs (hA _))
      (fun σ' => by rw [rbAcc_wsz]; exact hspec σ') ?_
    rw [writes_ge o ht]
    cases hwr : o.writes
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hnc.write σ s.data.regs _ hlog (hA _), setWidth_res_all]

end KrakenRefinement.Sim.Rmw
