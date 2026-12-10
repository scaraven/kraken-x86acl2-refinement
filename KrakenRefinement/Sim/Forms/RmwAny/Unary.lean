import KrakenRefinement.Sim.Forms.RmwAny.Carry
import KrakenRefinement.Sim.Forms.Rmw.UnaryMem

/-!
# Stage T5: `inc dec neg not [m]` at any address-size-64 operand

`UopMAny u w`: S4's `UopM` with the memory operand any `mA : AddrExpr`. The proof is S4's
(`Sim/Forms/Rmw/UnaryMem.lean`) with the operand bridge of `RmwAny/Alu.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `u [mA]` at width `w`, address size 64. -/
def UopMAny (u : UOp) (w : Width) (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 w (u.mk (.mem mA))

theorem instrSim_uopMAny (u : UOp) (w : Width) : InstrSimFor Enc.enc (UopMAny u w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (enc_uop_memAny u w mA) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf, hid, hnn⟩ := uOpc_facts_all u w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode_any hm hrip hfa (by rw [hpc]; rfl) (by simp) hrex hsh hok
        hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := uop_mem_any k u mA s.data _ hstep
  rw [kAny_ctx (hints := hints) k _ mA hlen] at hl1 hstep
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  rw [bytes_wsz] at hcw hmb
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hsz := select_size_uall hbf hW hopr
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  have hacc := rbAcc_wsz w bs1
  generalize BitVec.ofInt w.bits (Int.ofBytes bs1) = x at hstep hacc
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [hl] at hcan
  cases u
  · refine rmw_finish_st hR he k _ _ (fun _ : Unit => UOp.inc.kst x s.data.status) hf
      (cop_flags_st _) hwin ?_ hcanL hpc (fun _ => hstep)
    have hx := rmw_incdec_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      hsz hmod3 (fun sr tr => dispatch_incdec _ _ _ _ _ _ _ (hid (.inl rfl))
        (by rw [hreg]; decide) hlck) (hea 0#3 rfl) hcw _ hmb hf (fun σ' => by
          rw [hreg, show (BitVec.ofNat 3 (Enc.digit UOp.inc.digit).num == 0#3) = true from rfl,
            hacc, one_setWidth_all w]
          simp only [↓reduceIte]
          exact arith_spec_all .add (.inl rfl) w _ _ f σ')
    rw [hcf, stUpd_cf, ← inc_kst_all] at hx
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx]; simp only [BOp.res, UOp.res, BitVec.add_comm 1 x]
  · refine rmw_finish_st hR he k _ _ (fun _ : Unit => UOp.dec.kst x s.data.status) hf
      (cop_flags_st _) hwin ?_ hcanL hpc (fun _ => hstep)
    have hx := rmw_incdec_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      hsz hmod3 (fun sr tr => dispatch_incdec _ _ _ _ _ _ _ (hid (.inr rfl))
        (by rw [hreg]; decide) hlck) (hea 0#3 rfl) hcw _ hmb hf (fun σ' => by
          rw [hreg, show (BitVec.ofNat 3 (Enc.digit UOp.dec.digit).num == 0#3) = false from rfl,
            hacc, one_setWidth_all w]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact arith_spec_all .sub (.inr rfl) w _ _ f σ')
    rw [hcf, stUpd_cf, ← dec_kst_all] at hx
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx]; simp only [BOp.res, UOp.res]
  · refine rmw_finish_keep hR he k _ (UOp.not.res x) hwin ?_ hcanL
      hpc hstep
    have hx := rmw_not_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      hsz hmod3 (by rw [hreg]; rfl) (fun sr tr => dispatch_notneg _ _ _ _ _ _ _ (hnn (.inl rfl))
        (by rw [hreg]; decide) hlck) (hea 0#3 rfl) hcw _ hmb hf
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx, not_wsz w _ x hacc]; rfl
  · refine rmw_finish_st hR he k _ _ (fun _ : Unit => UOp.neg.kst x s.data.status) hf
      (cop_flags_st _) hwin ?_ hcanL hpc (fun _ => hstep)
    have hx := rmw_neg_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      hsz hmod3 (by rw [hreg]; rfl) (fun sr tr => dispatch_notneg _ _ _ _ _ _ _ (hnn (.inr rfl))
        (by rw [hreg]; decide) hlck) (hea 0#3 rfl) hcw _ hmb hf (fun σ' => by
          rw [hacc, zero_setWidth_all w]
          exact arith_spec_all .sub (.inr rfl) w _ _ f σ')
    rw [hacc, neg_cf_all, stUpd_cf, ← neg_kst_all x s.data.status] at hx
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx]; simp [BOp.res, UOp.res]

end KrakenRefinement.Sim.Rmw
