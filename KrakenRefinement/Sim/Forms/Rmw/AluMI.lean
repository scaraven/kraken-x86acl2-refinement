import KrakenRefinement.Sim.Forms.Rmw.ImmMI

/-!
# Stage S4: `op [m], imm` for `add or and sub xor cmp test` at every width

`instrSim_bopMI o w`: Kraken's `op [b + ix + e], imm` (address size 64) at width `w` is simulated
by one model step. The model runs the E-I handler (`80 81 83`, `test`: `F6 F7 /0`): it loads
`wsz w` bytes at the effective address, reads the immediate after the displacement, sign-extends
it to the operand size, computes `gpr_arith_logic_spec`, writes the result back to the same
address (not for `cmp`/`test`), the flags and `rip`; `rmw_finish` closes the step.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Model.Narrow
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- `op [b + ix + e], imm` at width `w`, address size 64. -/
def BopMI (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem instrSim_bopMI (o : BOp) (w : Width) : InstrSimFor Enc.enc (BopMI o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, opc, isz, rx, hrex, hsh, hmi⟩ := enc_bop_mi o w b ix e c hbs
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
  obtain ⟨pf, M, d, modrm, sib, hfde, hlck, hadr, hseg, hopr, hW, -, -, -, hmod3, hnr, hreg,
    hd, hl, hl15, hea, htail⟩ :=
    mem_decode hm hrip hfa (by simp; omega) hrex hsh hok hbytes hcan hA
  obtain ⟨bs1, hl1, hstep⟩ := bop_mi_all k o b ix e c s.data _ hstep
  have hA' : kA k s.data.regs b ix e = @krAddrIx _ s.data.regs b ix e
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
    simp only [kA, nxt, ctxAt, hlen]
  rw [hA'] at hl1 hstep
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
      .ok ((o.res (BitVec.ofInt w.bits (Int.ofBytes bs1)) (BitVec.ofInt w.bits v)).setWidth 64,
        out, undef) σ' := by
    intro σ'; rw [rbAcc_wsz, imm_b hmi]; exact hspec σ'
  rcases hmi with ⟨rfl, rfl, -⟩ | ⟨ht, hw8, rfl, rfl, -⟩
  · exact rmw_ei_run hm hrip M d (fsz w) hd (by cases w <;> simp [fsz]) (by cases w <;> simp [fsz])
      (by omega) hcan hseg hadr (wsz w) (wsz_cases w) (fun σ' => (ei_size_all o w hW hopr σ').1)
      (fun σ' => (ei_size_all o w hW hopr σ').2) hmod3 hnr o.n
      (fun sr tr => gi_dispatch_mem o w pf (rxv rx) modrm sib hlck hreg sr tr) hea hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp
  · exact rmw_ei_run hm hrip M d 1 hd (by decide) (by decide)
      (by omega) hcan hseg hadr (wsz w) (wsz_cases w)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').1)
      (fun σ' => (ei_size83_all w hw8 hW hopr σ').2) hmod3 hnr o.n
      (fun sr tr => dispatch83_mem o pf (rxv rx) modrm sib hlck hreg ht sr tr) hea hcw _ hmb hrd
      (imm_z _ hisz v) rfl hf hsp

end KrakenRefinement.Sim.Rmw
