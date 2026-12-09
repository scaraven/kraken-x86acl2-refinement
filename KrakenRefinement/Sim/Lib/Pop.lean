import KrakenRefinement.Sim.Lib.Push
import KrakenRefinement.Model.Lib.Pop

/-!
# Layer (b), Stage C1 library use: `pop r64`, and the two-register post-state

* `sim_gpr2_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes GPR `a`,
  then GPR `d`, then `rip` (`pop`; also usable by any form that writes two GPRs in a fixed
  order), with Kraken's successor writing the same two registers in the same order.
* `PopR i`: `pop` into a 64-bit register (any address size). The encoder emits `58+r` for
  rax..rdi and `41 58+r` (REX.B) for r8..r15; the model lemmas are `pop_step_plain` and
  `pop_step_rex`. `pop rsp` is excluded by `¬ PopToRsp` (part of `InstrSimFor`), so the
  destination differs from `rsp` and the canonicity of `rsp + 8`, which the model checks, is
  `CanonSucc`'s rsp conjunct for Kraken's successor.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing GPR `a` with `va`, then GPR `d` with `vd`, then `rip`; Kraken writes
the same two registers in the same order and keeps everything else of its data. -/
theorem sim_gpr2_rip (hR : R E hints s σ) (a d : Reg64) {va vd pc : BitVec 64}
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (gprSet (gprSet σ.regs a va) d vd).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = (s.data.regs.set64 a va).set64 d vd)
    (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  have hfr : ∀ q, ¬ Tracked q →
      ((gprSet (gprSet σ.regs a va) d vd).insert .rip pc).get? q = σ.regs.get? q := fun q hq => by
    rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
      get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hq d).symm,
      get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hq a).symm]
  have hfl : ((gprSet (gprSet σ.regs a va) d vd).insert .rip pc).get? .rflags =
      σ.regs.get? .rflags := by
    rw [get?_insert_ne (by decide), rflags_gprSet, rflags_gprSet]
  -- the intermediate register agreement, after the first write on both sides
  have h1 : RegsAgree { s.data with regs := s.data.regs.set64 a va }
      ({ σ with regs := gprSet σ.regs a va } : XState) :=
    RegsAgree.set hR.regs a va rfl rfl (fun _ => rfl) (get?_zmms_gprSet _ _ _)
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, frame_of_regs rfl hfr hf (hfl.trans hf) rfl,
    fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags hs hdf hfl) ⟨?_, hcan⟩ hdmem rfl
    (UserMode64.of_regs hR.mode hfr hf (hfl.trans hf) rfl)
  · refine RegsAgree.set h1 d vd hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]

end Post

/-- `pop r64`. -/
def PopR (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.pop (.reg (.low r .W64)))

/-- Kraken's step of `pop r64` at directive `k`. -/
theorem pop_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.pop (.reg (.low r .W64)))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W64 (fun v d' => Effects.done
      ⟨{ d' with regs := (d'.regs.set64 .rsp (dat.regs.get64 .rsp + 8)).set64 r v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

/-- The encoder's bytes for `pop r64`. -/
theorem enc_pop {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.pop (.reg (.low r .W64)))) = some bs) :
    bs = if 8 ≤ Enc.regNum r then [0x41, UInt8.ofNat (0x58 + Enc.regNum r % 8)]
      else [UInt8.ofNat (0x58 + Enc.regNum r % 8)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.popOp, Enc.withOpReg, Enc.regCode,
    Enc.lits] at he
  cases r <;> simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve] at he ⊢ <;> exact he.2.symm

/-- Decode facts of the popped register, for every register. -/
theorem pop_decode (r : Reg64) :
    0x58 ≤ (UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec.toNat ≤ 0x5F ∧
    (Enc.regNum r < 8 → popReg (UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec 0#8 = r) ∧
    (8 ≤ Enc.regNum r → popReg (UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec 0x41#8 = r) := by
  cases r <;> decide

theorem instrSim_popR : InstrSimFor Enc.enc PopR := by
  intro _ _ hints k i s σ Q hk hS hnp hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  have hr : r ≠ .rsp := fun h => hnp (by simp [PopToRsp, h, Reg.base])
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_pop hbs
  rw [pop_instrEffect] at hstep
  obtain ⟨bs8, hl8, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 8#64) := by
    have := hC.2
    rw [rspOf, get64_set64_ne _ _ hr, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 8, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 8 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 8 by omega]; exact hsp8
  obtain ⟨ho1, ho2, hplain, hrex⟩ := pop_decode r
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet (gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 8#64)) r
          (BitVec.ofInt 64 (Int.ofBytes bs8))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    rw [← hv]
    by_cases h8 : 8 ≤ Enc.regNum r
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      have := pop_step_rex hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) (by simpa using hbytes 1 (by simp)) (by decide)
        (by decide) ho1 ho2 (hR.regs.1 .rsp) hs _ hmb
      rw [hrex h8] at this
      simpa using this
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      have := pop_step_plain hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) ho1 ho2 (hR.regs.1 .rsp) hs _ hmb
      rw [hplain (by omega)] at this
      simpa using this
  exact sim_gpr2_rip hR .rsp r hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim
