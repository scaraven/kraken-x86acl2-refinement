import KrakenRefinement.Sim.Forms.Rmw.CarrySpec
import KrakenRefinement.Sim.Forms.Rmw.FinishSt
import KrakenRefinement.Sim.Forms.Rmw.AluMI
import KrakenRefinement.Sim.Forms.AluCarry.Status

/-!
# Stage S4: `adc`/`sbb` with a memory operand at every width

`instrSim_copMR o w` (`op [m], r`), `instrSim_copRM o w` (`op r, [m]`), `instrSim_copMI o w`
(`op [m], imm`) for `o` in `adc sbb` (`COp`), every width, address size 64, memory operand
`[b + ix + e]`. The model runs the E-G (`10 11 18 19`), G-E (`12 13 1A 1B`) and E-I
(`80 81 83 /2|/3`) handlers through the size-generic run lemmas `rmw_eg_run`, `rmw_ge_run`,
`rmw_ei_run` (the ones of the other ALU forms, operation numbers 2 and 6), computes with
`cop_spec_all` (carry-in `cfIn f`, equal to Kraken's carry by `R`), and closes with
`rmw_finish_st` (memory destination: the store at the address it loaded from) or
`rr_finish_st` (register destination).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- `op [b + ix + e], r` at width `w`, address size 64 (`adc`, `sbb`). -/
def CopMR (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e r, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg r)))

/-- `op r, [b + ix + e]` at width `w`, address size 64. -/
def CopRM (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 w (o.mk (.reg r) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

/-- `op [b + ix + e], imm` at width `w`, address size 64. -/
def CopMI (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

/-- The encoder's bytes of `op [b + ix + e], imm` (`adc`, `sbb`): `enc_bop_mi` with `/2`, `/3`. -/
theorem enc_cop_mi {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ opc isz rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      AShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num b ix e
        (Enc.leBytes (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt isz) bs ∧
      MiOk .add w opc isz (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt := by
  obtain ⟨hn, opc, tl, hform, hff⟩ := enc_cop_mi_ff o w b ix e c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_ashape_ix hff
  refine ⟨hok, hn, opc, ?_⟩
  rcases hform with ⟨rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
  · cases w <;> obtain ⟨rfl, hv⟩ := tail_num hT
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, sext32_64 _ hv⟩⟩
  · obtain ⟨rfl, hv⟩ := tail_num hT
    refine ⟨1, rx, hrex, hsh, .inr ⟨by decide, hw, rfl, rfl, ?_⟩⟩
    cases w
    · exact absurd rfl hw
    · refine sext8_16 _ ?_
      simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hv
    · refine Sim.AluImm.imm8_32 _ ?_
      simpa [Width.bits, show (Width.W32 != Width.W64) = true from rfl] using hv
    · exact sext8_64 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hv)

theorem rmwMem_cop (o : COp) (sz : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (ea r : BitVec 64) :
    rmwMem o.n sz m ea r = wrN sz m ea (r.setWidth (8 * sz)) := by
  cases o <;> rfl

/-- The model's flags write of `adc`/`sbb`, in `rmw_finish_st`'s shape. -/
theorem cop_flags_st [SailChoice] {f : BitVec 32} (st : StatusFlags) :
    ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (_ : Unit) (cs : SailChoice.src.α),
      (write_user_rflags (stUpd f st) 0#32).run σ =
        .ok () { σ with regs := σ.regs.insert .rflags (stUpd f st), choiceState := cs } :=
  fun σ hσ => ⟨(), σ.choiceState, cop_flags st σ hσ⟩

theorem instrSim_copMR (o : COp) (w : Width) : InstrSimFor Enc.enc (CopMR o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_cop_mr o w b ix e r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf⟩ := cegOpc_facts o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hc := Sim.AluCarry.cfIn_eq h0
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := cop_mr_all k o b ix e r s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  refine rmw_finish_st hR he k _ _ (fun _ : Unit => o.kst _ _ _) hf (cop_flags_st _) hwin ?_
    hcanL hpc (fun _ => hstep)
  rw [hfde, ← hlen]
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [hl]
  rw [hl] at hcan
  rw [← hreg] at hnc
  have hx := rmw_eg_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
    (select_size_all hbf hW hopr) hmod3 o.n (by cases o <;> rfl)
    (fun sr tr => dispatch_ceg o w sr tr pf _ modrm sib hlck) hea hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact cop_spec_all o w _ _ f _ hc σ')
  rw [hl, rmwMem_cop] at hx
  exact hx

theorem instrSim_copRM (o : COp) (w : Width) : InstrSimFor Enc.enc (CopRM o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_cop_rm o w r b ix e) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf⟩ := cgeOpc_facts o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hc := Sim.AluCarry.cfIn_eq h0
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hlog := hm.log_register_writes
  obtain ⟨bs1, hl1, hstep⟩ := cop_rm_all k o r b ix e s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, -, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  rw [← hreg] at hnc
  refine rr_finish_st hR k r _ (fun _ : Unit => o.kst _ _ _) hf (cop_flags_st _) ?_ hcanL hpc
    (fun _ => hstep)
  rw [hfde, ← hlen]
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [hl] at hcan ⊢
  refine rmw_ge_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
    (select_size_all hbf hW hopr) hmod3 o.n
    (fun sr tr => dispatch_cge o w sr tr pf _ modrm sib hlck) hea hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact cop_spec_all o w _ _ f _ hc σ') ?_
  have h8 : (o.n == 8) = false := by cases o <;> rfl
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  rw [hnc.write σ s.data.regs _ hlog (hA _), setWidth_res_all]

theorem instrSim_copMI (o : COp) (w : Width) : InstrSimFor Enc.enc (CopMI o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, opc, isz, rx, hrex, hsh, hmi⟩ := enc_cop_mi o w b ix e c hbs
  generalize hv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hsh hmi
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hc := Sim.AluCarry.cfIn_eq h0
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hisz : isz = 1 ∨ isz = 2 ∨ isz = 4 := by
    rcases hmi with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩
    · cases w <;> simp [fsz]
    · exact .inl rfl
  have hfa : OpFacts opc := by
    rcases hmi with ⟨rfl, -, -⟩ | ⟨-, -, rfl, -, -⟩
    · cases w <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact op83_facts
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hnr, hreg,
    hd, hl, hl15, hea, htail⟩ :=
    mem_decode hm hrip hfa (by simp; omega) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := cop_mi_all k o b ix e c s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
  rw [immW_eq (hints := hints) k w c hlen, hv] at hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  refine rmw_finish_st hR he k _ _ (fun _ : Unit => o.kst _ _ _) hf (cop_flags_st _) hwin ?_
    hcanL hpc (fun _ => hstep)
  rw [hfde, ← hlen]
  simp only [leBytes_length] at hl htail
  rw [hl] at hcan hea hcw hmb ⊢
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
      .ok ((o.res (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)
          s.data.status.cf).setWidth 64,
        stUpd f (o.kst (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)
          s.data.status.cf), 0#32) σ' := by
    intro σ'; rw [rbAcc_wsz, imm_b hmi]; exact cop_spec_all o w _ _ f _ hc σ'
  rcases hmi with ⟨rfl, rfl, -⟩ | ⟨-, hw8, rfl, rfl, -⟩
  · have hx := rmw_ei_run hm hrip M d (fsz w) hd (by cases w <;> simp [fsz])
      (by cases w <;> simp [fsz]) (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size_all .add w hW hopr σ').1)
      (fun σ' => (ei_size_all .add w hW hopr σ').2) hmod3 hnr o.n
      (fun sr tr => gi_dispatch_memC o w pf (rxv rx) modrm sib hlck hreg sr tr) hea hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
    rw [rmwMem_cop] at hx
    exact hx
  · have hx := rmw_ei_run hm hrip M d 1 hd (by decide) (by decide)
      (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').1)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').2) hmod3 hnr o.n
      (fun sr tr => dispatch83_memC o pf (rxv rx) modrm sib hlck hreg sr tr) hea hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
    rw [rmwMem_cop] at hx
    exact hx

end KrakenRefinement.Sim.Rmw
