import KrakenRefinement.Sim.Forms.AluImm.ShiftEnc
import KrakenRefinement.Sim.Forms.AluImm.ShiftKraken

/-!
# Stage C2 (B2 `AluImm`): `rol`/`shl`/`shr r64, imm8` and `shl`/`shr r64, cl`

* `ShiftI64 op` (`RolI64`, `ShlI64`, `ShrI64`): `op r64, imm8`, any register, any count
  expression; encodings `REX.W D1 /k` (count 1) and `REX.W C1 /k ib`;
* `ShiftCL64 op` (`ShlCL64`, `ShrCL64`): `op r64, cl`, `REX.W D3 /k`.
Kraken's count is the count byte masked to 6 bits, the model's the same byte truncated to 6 bits.
Per count (0, 1, at least 2) the model's spec result (`ShiftSpec`) and Kraken's successor agree;
flags Kraken leaves undefined are the model's draws (`sim_wur_gpr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `rol`/`shl`/`shr` on a 64-bit register with an immediate count. -/
def RolI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.rol (.reg (.low d .W64)) (.imm8 e))

def ShlI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.shl (.reg (.low d .W64)) (.imm8 e))

def ShrI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.shr (.reg (.low d .W64)) (.imm8 e))

/-- `shl`/`shr` on a 64-bit register by `cl`. -/
def ShlCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.shl (.reg (.low d .W64)) .cl)

def ShrCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.shr (.reg (.low d .W64)) .cl)

theorem count_and63 (y : BitVec 8) : (y.setWidth 6).toNat = y.toNat &&& 63 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem ofInt8_toInt (y : BitVec 64) : BitVec.ofInt 8 y.toInt = y.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have := y.isLt
  split <;> omega

/-! ## The common start: bytes, decode, count -/

section Start
variable [Host] [SailChoice]

theorem shift64_imm_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {e : ConstExpr} {op : Operation .W64} (kd : Nat) (hkd : kd = 0 ∨ kd = 4 ∨ kd = 5)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W64)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpec kd 8 A c6 f).run σ' = .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by omega
  have hshape := enc_shift64_imm (h := hints k) (aw := aw) kd hkd8 hop hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 =
      (x.toBitVec.setWidth 8).toNat &&& 63 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode kd hkd8 d
  rcases hshape with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · refine ⟨1#6, ?_, _, (rexRB .rax d).toBitVec, hd, fun hspec => ?_⟩
    · rw [hx]
      have : x.toBitVec = 1#64 := by
        have h1 := BitVec.ofInt_toInt (x := x.toBitVec)
        rw [show x.toBitVec.toInt = 1 from hv] at h1
        exact h1.symm
      rw [this]; rfl
    · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
      have h2 := hbytes 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
      exact shift64_one_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
        kd hkd hreg hf (by rw [hd]; exact hA) hspec
  · have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    refine ⟨x.toBitVec.setWidth 6, ?_, _, (rexRB .rax d).toBitVec, hd, fun hspec => ?_⟩
    · rw [hx, ← count_and63]
      apply congrArg BitVec.toNat
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
    · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
      have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
        List.cons_append, List.nil_append] at h0 h1 h2 h3
      have h3' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3)]? =
          some (x.toBitVec.setWidth 8) := by
        rw [h3, ← hib]
        simp [Enc.leBytes]
      have e6 : (x.toBitVec.setWidth 8).setWidth 6 = x.toBitVec.setWidth 6 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
      have := shift64_ib_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 h3' hr1 hr2
        hmod kd hkd hreg hf (by rw [hd]; exact hA) (by rw [e6]; exact hspec)
      simpa using this

theorem shift64_cl_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {op : Operation .W64} (kd : Nat) (hkd : kd = 0 ∨ kd = 4 ∨ kd = 5)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W64)) .cl >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpec kd 8 A c6 f).run σ' = .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by omega
  have hb := enc_shift64_cl (h := hints k) (aw := aw) kd hkd8 hop hbs
  subst hb
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode kd hkd8 d
  refine ⟨(s.data.regs.get64 .rcx).setWidth 6, ?_, _, (rexRB .rax d).toBitVec, hd,
    fun hspec => ?_⟩
  · rw [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ← count_and63]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, Reg64s.get64, hi, show i < 8 by omega]
  · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
    have h2 := hbytes 2 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
    exact shift64_cl_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
      kd hkd hreg hf (by rw [hd]; exact hA) hcx hspec

end Start

/-! ## Per operation: the model's spec against Kraken's effect, per count class -/

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis. -/
scoped macro "wur_simp" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for shift `kd` ends in `write_user_rflags`, the GPR write and `write_iptr`. -/
abbrev ShiftPre (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpec kd 8 (s.data.regs.get64 d) c6 f).run σ' = .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx res rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem rol64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre 0 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.rol (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rol_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain ⟨hQ, hC⟩ := (rol_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsb, bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [hfp, hfa, hfz, hfs]

theorem shl64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre 4 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.shl (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shl_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result, bne_comm]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl_eff_ge2 k aw d c s.data _ hc6 h2 h64).1 hstep af o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result, shiftLeft_pred_msb _ (by omega : 1 ≤ c6.toNat) h64]

theorem shr64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre 5 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.shr (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shr_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr_eff_ge2 k aw d c s.data _ hc6 h2 h64).1 hstep af o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]

end Core

/-! ## The five forms -/

theorem instrSim_rolI64 : InstrSimFor Enc.enc RolI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift64_imm_start (aw := aw) (d := d) (e := e) 0
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  exact rol64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shlI64 : InstrSimFor Enc.enc ShlI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift64_imm_start (aw := aw) (d := d) (e := e) 4
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  exact shl64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrI64 : InstrSimFor Enc.enc ShrI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift64_imm_start (aw := aw) (d := d) (e := e) 5
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  exact shr64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shlCL64 : InstrSimFor Enc.enc ShlCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift64_cl_start (k := k) (aw := aw) (d := d) 4
    (by decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 .rcx)
    hf
  exact shl64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrCL64 : InstrSimFor Enc.enc ShrCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift64_cl_start (k := k) (aw := aw) (d := d) 5
    (by decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 .rcx)
    hf
  exact shr64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.AluImm
