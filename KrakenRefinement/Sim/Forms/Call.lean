import KrakenRefinement.Sim.Bridge.Mov
import KrakenRefinement.Model.Forms.Call

/-!
# Layer (b) for `call rel32`

`Call i`: a relative call `call e` (any address and operand size: neither Kraken nor the encoder
reads them for `.rel`). The encoder always emits `E8 rel32`; the model lemma is `call_step`.
Kraken pushes `p.upper` (the end of the instruction) at `rsp - 8`; the model pushes `pc + 5`
there with `wr64`. The stack window must lie in Kraken's data memory (otherwise Kraken's
`Effects.All` is `False`), which also gives its canonicity.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `call e` with a relative target. -/
def Call (i : Instr) : Prop := ∃ aw w e, i = .regular aw w (.call (.rel e))

/-- Kraken's step of `call e` at directive `k`. -/
theorem call_instrEffect [Host] (k : Nat) (aw w : Width) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.call (.rel e))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W64.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
      (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
      (fun d' => Effects.done ⟨d', Int64.ofBitVec (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) +
        e.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec⟩)).All
      P := Iff.rfl

set_option linter.unusedSimpArgs false in
theorem enc_call {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.call (.rel e))) = some bs) :
    n = bs.length ∧
    let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = 0xE8 :: Enc.leBytes v 4 ∧ Enc.inS 32 v := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.branchOp, Enc.lits] at he
  by_cases c32 : Enc.inS 32 (@ConstExpr.interp L e ⟨a, a + 5⟩).toInt <;>
  simp [c32, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he <;>
  obtain ⟨rfl, rfl⟩ := he <;>
  simp [c32]

theorem bytesv_W64 : Width.W64.bytesv = 8#64 := rfl

theorem instrSim_call : InstrSimFor Enc.enc Call := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_call (h := hints k) hbs
  rw [call_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hl8
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hl8
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  simp only at hshape
  generalize hvv : (@ConstExpr.interp _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hshape
  obtain ⟨rfl, hv⟩ := hshape
  have hsize : Host.layout.instrSize k = 5 := by rw [← hlen]; simp
  have h0 := hb' 0 (by simp)
  simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.add_zero] at h0
  have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + 1#64 + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
    have := hb' (1 + j) (by simp; omega)
    rw [← add_ofNat_add_ofNat, show 1 + j = j + 1 by omega] at this
    simpa using this
  have hret : s.pc.toBitVec + 5#64 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hsize]
  have ht : s.pc.toBitVec + 5#64 +
      (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k) +
        e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec := by
    rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, ← hvv,
      Int64.toBitVec_add, hret, ← int64_toBitVec, ← hlen]
    rfl
  have hrun := call_step hm hrip (fun j hj => hcan j (by simp; omega)) h0 _ himm
    (by rw [ht]; simpa using hC.1) (hR.regs.1 .rsp) (fun j hj => by
      rw [← bytesv_W64]; exact hcw j (by omega))
  rw [ht, hret, ← bytesv_W64] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin rfl⟩
  · refine R.of_store hR he hwin rfl rfl ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ ?_
    · refine RegsAgree.set hR.regs .rsp _ rfl rfl (fun q => ?_) ?_
      · by_cases hq : Reg64.rsp = q
        · subst hq; rw [gprGet?_gprSet_self, gprGet?_gprSet_self]
        · rw [gprGet?_gprSet_ne _ _ hq, gprGet?_gprSet_ne _ _ hq, gprGet?_insert_rip]
      · rw [get?_zmms_gprSet, get?_insert_ne (by decide)]
    · rw [rflags_gprSet, get?_insert_ne (by decide)]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
      simp
    · exact userMode64_rip_gpr hm .rsp _ _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip_gpr _ .rsp _ _
      (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2) hf
      (by rw [rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim
