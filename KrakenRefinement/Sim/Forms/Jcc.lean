import KrakenRefinement.Sim.Bridge.Mov
import KrakenRefinement.Model.Forms.Jcc8

/-!
# Layer (b) for `jcc label`

`Jcc i`: a conditional branch to a label (any address and operand size: neither Kraken nor the
encoder reads them). The encoder emits `70+cc rel8` when the offset fits (or under
`rel := .short`) and `0F 80+cc rel32` otherwise (or under `rel := .long`); the model lemmas are
`jcc8_step` and `jcc_step_cc`. The condition goes through `ccHolds_ccNum`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `jcc label`. -/
def Jcc (i : Instr) : Prop := ∃ aw w cc l, i = .regular aw w (.jcc cc l)

/-! ## Kraken side -/

/-- Kraken's step of `jcc cc l` at directive `k`. -/
theorem jcc_instrEffect [Host] (k : Nat) (aw w : Width) (cc : CondCode) (l : String)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.jcc cc l)) dat).All P ↔
    P ⟨dat, if cc.interp dat.status then Labels.label l
      else Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  show (if cc.interp dat.status then Effects.done ⟨dat, Labels.label l⟩
    else Effects.done ⟨dat, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).All P ↔ _
  cases cc.interp dat.status <;> exact Iff.rfl

/-! ## Encoder side -/

set_option linter.unusedSimpArgs false in
theorem enc_jcc {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width}
    {cc : CondCode} {l : String} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.jcc cc l)) = some bs) :
    n = bs.length ∧
    let v := (@ConstExpr.interp L (.sub (.label l) .after_current_instruction)
      ⟨a, a + Int64.ofNat bs.length⟩).toInt
    ((bs = UInt8.ofNat (0x70 + Enc.ccNum cc) :: Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨
     (bs = 0x0F :: UInt8.ofNat (0x80 + Enc.ccNum cc) :: Enc.leBytes v 4 ∧ Enc.inS 32 v)) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.relCands, Enc.lits] at he
  by_cases c8 : Enc.inS 8 (@ConstExpr.interp L (.sub (.label l) .after_current_instruction)
    ⟨a, a + 2⟩).toInt <;>
  by_cases c32 : Enc.inS 32 (@ConstExpr.interp L (.sub (.label l) .after_current_instruction)
    ⟨a, a + 6⟩).toInt <;>
  cases hd : h.rel <;>
  simp [hd, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he <;>
  obtain ⟨rfl, rfl⟩ := he <;>
  simp [c8, c32]

theorem jcc_opcodes (cc : CondCode) :
    0x70 ≤ (UInt8.ofNat (0x70 + Enc.ccNum cc)).toBitVec.toNat ∧
    (UInt8.ofNat (0x70 + Enc.ccNum cc)).toBitVec.toNat ≤ 0x7F ∧
    (UInt8.ofNat (0x70 + Enc.ccNum cc)).toBitVec.setWidth 4 = BitVec.ofNat 4 (Enc.ccNum cc) ∧
    0x80 ≤ (UInt8.ofNat (0x80 + Enc.ccNum cc)).toBitVec.toNat ∧
    (UInt8.ofNat (0x80 + Enc.ccNum cc)).toBitVec.toNat ≤ 0x8F ∧
    (UInt8.ofNat (0x80 + Enc.ccNum cc)).toBitVec.setWidth 4 = BitVec.ofNat 4 (Enc.ccNum cc) := by
  cases cc <;> decide

/-- The branch target the model computes from the encoded offset is the label. -/
theorem rel_target (x lab : Int64) (n : Nat) (hn : n < 2 ^ 64) :
    x.toBitVec + BitVec.ofNat 64 n + BitVec.ofInt 64 (lab - (x + Int64.ofNat n)).toInt =
      lab.toBitVec := by
  rw [← int64_toBitVec, Int64.toBitVec_sub, toBitVec_add_ofNat]
  bv_omega

/-! ## The obligation -/

theorem instrSim_jcc : InstrSimFor Enc.enc Jcc := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, cc, l, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_jcc (h := hints k) hbs
  rw [jcc_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := jcc_opcodes cc
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  -- the new pc, as the model computes it
  let tgt : BitVec 64 := (if cc.interp s.data.status then Labels.label l
    else Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec
  have hfall : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip tgt }) := by
    simp only at hshape
    generalize hvv : (@ConstExpr.interp _ (.sub (.label l) .after_current_instruction)
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt =
        v at hshape
    rcases hshape with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · have h0 := hb' 0 (by simp)
      have h1 := hb' 1 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.add_zero] at h0 h1
      rw [leBytes_one] at h1
      have ht : s.pc.toBitVec + 2#64 + (BitVec.ofInt 8 v).signExtend 64 =
          (Labels.label l).toBitVec := by
        rw [signExtend_ofInt (by decide) (by decide) hv, hpc', ← hvv]
        exact rel_target _ _ 2 (by decide)
      have := jcc8_step hm hrip (fun j hj => hcan j (by simp; omega)) h0 o1 o2 h1 hf
        (fun hc => by rw [ht]; rw [o3, hcond] at hc; simpa [hc] using hC.1)
      rw [ht, o3, hcond] at this
      refine ⟨this.trans ?_⟩
      have h2 : s.pc.toBitVec + 2#64 = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
        rw [← hfall]; rfl
      rw [h2]
      simp only [tgt]
      cases cc.interp s.data.status <;> rfl
    · have h0 := hb' 0 (by simp)
      have h1 := hb' 1 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.add_zero] at h0 h1
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + 2#64 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (2 + j) (by simp; omega)
        rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega] at this
        simpa using this
      have ht : s.pc.toBitVec + 6#64 +
          (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64 =
          (Labels.label l).toBitVec := by
        rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, hpc', ← hvv]
        exact rel_target _ _ 6 (by decide)
      have := jcc_step_cc hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 o4 o5 _ himm
        hf (fun hc => by rw [ht]; rw [o6, hcond] at hc; simpa [hc] using hC.1)
      rw [ht, o6, hcond] at this
      refine ⟨this.trans ?_⟩
      have h6 : s.pc.toBitVec + 6#64 = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
        rw [← hfall]; rfl
      rw [h6]
      simp only [tgt]
      cases cc.interp s.data.status <;> rfl
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR (RegsAgree.keep hR.regs rfl rfl (fun q => ?_) ?_)
      (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · exact Std.ExtDHashMap.get?_insert_self
    · exact userMode64_rip hm _ rfl
  · exact frame_of_regs rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim
