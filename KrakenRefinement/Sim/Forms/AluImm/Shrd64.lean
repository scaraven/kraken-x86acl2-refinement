import KrakenRefinement.Sim.Forms.AluImm.Shift64
import KrakenRefinement.Sim.Forms.Add
import KrakenRefinement.Model.Forms.AluImm.Shrd

/-!
# Stage C2 (B2 `AluImm`): `shrd r64, r64, cl` (`Shrd64` of the plan)

`Shrd64`: `shrd r64, r64, cl` for every pair of registers, encoded `REX.W 0F AD /r` with the
source in ModRM `reg` and the destination in `rm` (`enc_shrd64`). Both sides mask the count
(`cl`) to 6 bits, so it is below 64 and the result is always defined: the low 64 bits of
`(src ++ dst) >>> count`. Per count (0, 1, at least 2) the model's `shrd_spec` result and
Kraken's successor agree; AF (and OF from count 2) are Kraken's universal choices and the
model's draws (`sim_wur_gpr`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `shrd r64, r64, cl`. -/
def Shrd64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)

/-- The encoder's bytes for `shrd r64, r64, cl`. -/
theorem enc_shrd64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)) = some bs) :
    bs = [rexRB r d, 0x0F, 0xAD, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.shxdOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.rmMod, Enc.opsz, Enc.lits] at he
  simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
    rex_eq] at he
  simp [Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
  exact he.2.symm

/-! ## Kraken's effect, per count class -/

/- Kraken's value `(((b.append a) >>> n).take 64).setWidth 64` is definitionally `shrdRes a b n`
(`take` is `extractLsb' 0`), so the effect lemmas below close by `Iff.rfl`. -/
section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : ShiftCountExpr.cl.interpMasked dat
    ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 = n)

/-- The common unfolding of the `shrd` effect. -/
local macro "shrd_eff" : tactic => `(tactic| (
  simp only [← get_low64]
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

include hn in
theorem shrd_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shrd_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shrd_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1)
      { cf := (dat.regs.get64 d).getLsbD 0, af,
        of := (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1).msb != (dat.regs.get64 d).msb })
      (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1)) := by
  subst h1
  shrd_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W64.bits) by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shrd_eff_ge2 (h2 : 2 ≤ n) (h64 : n < 64) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat
      (.from_result (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) n)
        { cf := (dat.regs.get64 d).getLsbD (n - 1), af, of := o })
      (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) n)) := by
  shrd_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ (n > Width.W64.bits) from Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le h64
      (Nat.le_refl _))), Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

/-! ## The model's start: fetch, decode and the `cl` count -/

section Start
variable [Host] [SailChoice]

theorem shrd64_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d r : Reg64}
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl)) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shrd_spec 8 A B c6 f).run σ' = .ok (res, false, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hb := enc_shrd64 (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr) (h := hints k)
    (aw := aw) (d := d) (r := r) hbs
  subst hb
  obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
  refine ⟨(s.data.regs.get64 .rcx).setWidth 6, ?_, _, (rexRB r d).toBitVec, hd,
    fun hspec => ?_⟩
  · rw [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ← count_and63]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, Reg64s.get64, hi, show i < 8 by omega]
  · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
    have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3
    exact shrd64_step hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 h3 hr1 hr2 hmod hf
      (by rw [hd]; exact hA) (by rw [hr]; exact hB) hcx hspec

end Start

/-! ## The simulation, per count class -/

/-- `wur_simp` with `shrd`'s count-1 flags. -/
local macro "wur_simp_shrd" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shrdFlags1, shiftFlags, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d r : Reg64}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

theorem shrd64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : ShiftCountExpr.cl.interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ∀ {res : BitVec 64} {out undef : BitVec 32},
      (∀ σ', (shrd_spec 8 (s.data.regs.get64 d) (s.data.regs.get64 r) c6 f).run σ' =
        .ok (res, false, out, undef) σ') →
      (x86_fetch_decode_execute ()).run σ =
        (do write_user_rflags out undef
            write_rgfi_size (bits_of_int 8 4) idx res rex
            write_iptr .Mode_64bit (pc.setWidth 48)).run σ)
    (hstep : (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) .cl))
      s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shrd_eff_zero k aw d r s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    have e0 : shrdRes (s.data.regs.get64 d) (s.data.regs.get64 r) 0 = s.data.regs.get64 d := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [shrdRes, BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append]
      simp [hi]
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_zero _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shrd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, by rw [e0], rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_one _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shrd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrd_eff_one k aw d r s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]
    rw [bne_comm]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_ge2 _ _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shrd at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrd_eff_ge2 k aw d r s.data _ hc6 h2 h64).1 hstep af o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]

end Core

theorem instrSim_shrd64 : InstrSimFor Enc.enc Shrd64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shrd64_start (k := k) (aw := aw) (d := d) (r := r)
    hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) (hR.regs.1 .rcx) hf
  exact shrd64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.AluImm
