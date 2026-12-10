import KrakenRefinement.Sim.Forms.RmwAny.Alu

/-!
# Stage T5: `adc`/`sbb` with a memory operand at any address-size-64 operand

`CopMRAny o w`, `CopRMAny o w`, `CopMIAny o w`: S4's `CopMR`, `CopRM`, `CopMI` (`adc`, `sbb`)
with the memory operand any `mA : AddrExpr`. The proofs are S4's (`Sim/Forms/Rmw/Carry.lean`)
with the operand bridge of `RmwAny/Alu.lean` (`enc_gshape`, `ff_gshape`, `mem_decode_any`,
`kAny`, `rmw_ei_run_k`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `op [mA], r` at width `w`, address size 64 (`adc`, `sbb`). -/
def CopMRAny (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ mA r, i = .regular .W64 w (o.mk (.mem mA) (.regOrMem (.reg r)))

/-- `op r, [mA]` at width `w`, address size 64. -/
def CopRMAny (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ r mA, i = .regular .W64 w (o.mk (.reg r) (.regOrMem (.mem mA)))

/-- `op [mA], imm` at width `w`, address size 64. -/
def CopMIAny (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 w (o.mk (.mem mA) (.imm c))

theorem instrSim_copMRAny (o : COp) (w : Width) : InstrSimFor Enc.enc (CopMRAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_cop_mrAny o w mA r) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf⟩ := cegOpc_facts o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hc := Sim.AluCarry.cfIn_eq h0
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok
        hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := cop_mr_any k o mA r s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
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
    (fun sr tr => dispatch_ceg o w sr tr pf _ modrm sib hlck) (hea 0#3 rfl) hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact cop_spec_all o w _ _ f _ hc σ')
  rw [hl, rmwMem_cop] at hx
  exact hx

theorem instrSim_copRMAny (o : COp) (w : Width) : InstrSimFor Enc.enc (CopRMAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_cop_rmAny o w r mA) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf⟩ := cgeOpc_facts o w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hc := Sim.AluCarry.cfIn_eq h0
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hlog := hm.log_register_writes
  obtain ⟨bs1, hl1, hstep⟩ := cop_rm_any k o r mA s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, hR2, hnd, hfb, hmod3, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok
        hbytes hcan hA
  have hnc := ncorr_enc_all r (rex := rxv rx) (k := 2#2) hR2 hnd hfb
  rw [← hreg] at hnc
  refine rr_finish_st hR k r _ (fun _ : Unit => o.kst _ _ _) hf (cop_flags_st _) ?_ hcanL hpc
    (fun _ => hstep)
  rw [hfde, ← hlen]
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [hl] at hcan ⊢
  refine rmw_ge_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
    (select_size_all hbf hW hopr) hmod3 o.n
    (fun sr tr => dispatch_cge o w sr tr pf _ modrm sib hlck) (hea 0#3 rfl) hcw _ hmb hf
    (hnc.read σ s.data.regs (hA _))
    (fun σ' => by rw [rbAcc_wsz]; exact cop_spec_all o w _ _ f _ hc σ') ?_
  have h8 : (o.n == 8) = false := by cases o <;> rfl
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  rw [hnc.write σ s.data.regs _ hlog (hA _), setWidth_res_all]

theorem instrSim_copMIAny (o : COp) (w : Width) : InstrSimFor Enc.enc (CopMIAny o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, opc, isz, rx, hrex, hsh, hmi⟩ := enc_cop_miAny o w mA c hbs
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
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hreg,
    hd, hl, hl15, hea, htail⟩ :=
    mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp; omega) hrex hsh hok hbytes hcan hA
  have hea' := hea _ (isz_bits hisz v)
  obtain ⟨bs1, hl1, hstep⟩ := cop_mi_any k o mA c s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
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
      .ok ((o.res (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)
          s.data.status.cf).setWidth 64,
        stUpd f (o.kst (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)
          s.data.status.cf), 0#32) σ' := by
    intro σ'; rw [rbAcc_wsz, imm_b hmi]; exact cop_spec_all o w _ _ f _ hc σ'
  rcases hmi with ⟨rfl, rfl, -⟩ | ⟨-, hw8, rfl, rfl, -⟩
  · have hx := rmw_ei_run_k hm hrip M d (fsz w) hd (by cases w <;> simp [fsz])
      (by cases w <;> simp [fsz]) (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size_all .add w hW hopr σ').1)
      (fun σ' => (ei_size_all .add w hW hopr σ').2) hmod3 o.n
      (fun sr tr => gi_dispatch_memC o w pf (rxv rx) modrm sib hlck hreg sr tr) hea' hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
    rw [rmwMem_cop] at hx
    exact hx
  · have hx := rmw_ei_run_k hm hrip M d 1 hd (by decide) (by decide)
      (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').1)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').2) hmod3 o.n
      (fun sr tr => dispatch83_memC o pf (rxv rx) modrm sib hlck hreg sr tr) hea' hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
    rw [rmwMem_cop] at hx
    exact hx

end KrakenRefinement.Sim.Rmw
