import KrakenRefinement.Sim.Forms.Rmw.UnaryK
import KrakenRefinement.Sim.Forms.Rmw.Carry

/-!
# Stage S4: `inc dec neg not [m]` at every width

`instrSim_uopM u w`: Kraken's `u [b + ix + e]` (address size 64) at width `w` is simulated by one
model step. The model runs the `FE`/`FF` (`inc`, `dec`) or `F6`/`F7` (`neg`, `not`) handler with
a memory operand (`rmw_incdec_run`, `rmw_neg_run`, `rmw_not_run`): it loads `wsz w` bytes at the
effective address, computes (the `add`/`sub` spec, `arith_spec_all`, the one the register forms
use), writes the flags (not for `not`) and the result back at the same address.
`rmw_finish_st` closes `inc dec neg`; `rmw_finish_keep` (no flags written) closes `not`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- `u [b + ix + e]` at width `w`, address size 64. -/
def UopM (u : UOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e, i = .regular .W64 w (u.mk (.mem ⟨some (.reg b), ix, e⟩))

/-- The read-modify-write library lemma for an operation that writes no flags: the store at the
address it loaded from, `rip`, Kraken's status unchanged. -/
theorem rmw_finish_keep [SailChoice] {E : Encoder} {hints : Nat → E.Hint} [Host]
    {s : MachineState} {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ)
    (he : Encodable E hints) {w : Width} (k : Nat) (A : BitVec 64) (v : BitVec w.bits)
    (hwin : ∀ j < w.bytes, A + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        { σ with mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w)) })
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : (s.data.store A (w := w) v fun d' => .done ⟨d', nxt k⟩).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) = (nxt k).toBitVec := by
    simp [nxt, hpc]
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w)) } := by
    rw [hrun]; exact write_iptr_run hcan hlog
  obtain ⟨-, hQ, hC⟩ := storeW_all hstep
  have hn8 : wsz w ≤ 8 := by rcases wsz_cases w with h | h | h | h <;> omega
  rw [bytes_wsz] at hwin
  exact sim_storeN_rip hn8 hR he hwin hrun2 hQ (by simp only [bytes_wsz, res_toInt]) rfl rfl rfl
    rfl hpc' hC.1

theorem not_wsz (w : Width) (a : BitVec (8 * wsz w)) (x : BitVec w.bits)
    (h : a.setWidth 64 = x.setWidth 64) :
    ~~~a = ((~~~x).setWidth 64).setWidth (8 * wsz w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := wsz_bits w
  have h64 : i < 64 := by rcases wsz_cases w with h | h | h | h <;> omega
  have hh := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_setWidth, h64, decide_true, Bool.true_and] at hh
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hi, h64, hh, decide_true,
    Bool.true_and, show i < w.bits by omega]

theorem instrSim_uopM (u : UOp) (w : Width) : InstrSimFor Enc.enc (UopM u w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (enc_uop_mem u w b ix e) hbs
  have hT0 := tail_nil hT
  subst hT0
  obtain ⟨hfa, hbf, hid, hnn⟩ := uOpc_facts_all u w
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, -, hreg,
    hd, hl, hl15, hea, -⟩ := mem_decode hm hrip hfa (by simp) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := uop_mem_all k u b ix e s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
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
        (by rw [hreg]; decide) hlck) hea hcw _ hmb hf (fun σ' => by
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
        (by rw [hreg]; decide) hlck) hea hcw _ hmb hf (fun σ' => by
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
        (by rw [hreg]; decide) hlck) hea hcw _ hmb hf
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx, not_wsz w _ x hacc]; rfl
  · refine rmw_finish_st hR he k _ _ (fun _ : Unit => UOp.neg.kst x s.data.status) hf
      (cop_flags_st _) hwin ?_ hcanL hpc (fun _ => hstep)
    have hx := rmw_neg_run hm hrip M d hd (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      hsz hmod3 (by rw [hreg]; rfl) (fun sr tr => dispatch_notneg _ _ _ _ _ _ _ (hnn (.inr rfl))
        (by rw [hreg]; decide) hlck) hea hcw _ hmb hf (fun σ' => by
          rw [hacc, zero_setWidth_all w]
          exact arith_spec_all .sub (.inr rfl) w _ _ f σ')
    rw [hacc, neg_cf_all, stUpd_cf, ← neg_kst_all x s.data.status] at hx
    rw [← hl] at hx
    rw [hfde, ← hlen]
    rw [hx]; simp [BOp.res, UOp.res]

end KrakenRefinement.Sim.Rmw
