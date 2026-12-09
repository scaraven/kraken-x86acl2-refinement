import KrakenRefinement.Sim.Forms.Call
import KrakenRefinement.Model.Lib.Push

/-!
# Layer (b), Stage C1 library use: `push r64`

`PushR i`: `push` of a 64-bit register (any address size). The encoder emits `50+r` for
rax..rdi and `41 50+r` (REX.B) for r8..r15; the model lemmas are `push_step_plain` and
`push_step_rex`. Kraken reads the register, sets `rsp := rsp - 8` and stores the value there, so
`push rsp` stores the old `rsp`, as the model does (it reads the register before `write_sptr`).
The stack window must lie in Kraken's data memory, as for `call`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `push r64`. -/
def PushR (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.push (.regOrMem (.reg (.low r .W64))))

theorem push_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.push (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W64.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W64.bytesv) (w := .W64) (dat.regs.get64 r)
      (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All
      P := by
  rw [← get_low64 dat.regs r]
  exact Iff.rfl

/-- The encoder's bytes for `push r64`. -/
theorem enc_push {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.push (.regOrMem (.reg (.low r .W64))))) = some bs) :
    bs = if 8 ≤ Enc.regNum r then [0x41, UInt8.ofNat (0x50 + Enc.regNum r % 8)]
      else [UInt8.ofNat (0x50 + Enc.regNum r % 8)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.pushOp, Enc.withOpReg, Enc.regCode,
    Enc.lits] at he
  cases r <;> simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve] at he ⊢ <;> exact he.2.symm

/-- Decode facts of the pushed register, for every register. -/
theorem push_decode (r : Reg64) :
    0x50 ≤ (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec.toNat ≤ 0x57 ∧
    (Enc.regNum r < 8 → regOfIdx (reg_index (loghead_bits 3
      (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec) 0#8 0b00#2) = r) ∧
    (8 ≤ Enc.regNum r → regOfIdx (reg_index (loghead_bits 3
      (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec) 0x41#8 0b00#2) = r) := by
  cases r <;> decide

theorem instrSim_pushR : InstrSimFor Enc.enc PushR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_push hbs
  rw [push_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hl8
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hl8
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcw j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  obtain ⟨ho1, ho2, hplain, hrex⟩ := push_decode r
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)) .rsp
          (s.data.regs.get64 .rsp - 8#64)
        mem := wr64 σ.mem (s.data.regs.get64 .rsp - 8#64) (s.data.regs.get64 r) } := by
    by_cases h8 : 8 ≤ Enc.regNum r
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      exact push_step_rex hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) (by simpa using hbytes 1 (by simp)) (by decide)
        (by decide) ho1 ho2 (hR.regs.1 .rsp) hs (by rw [hrex h8]; exact hR.regs.1 r)
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      exact push_step_plain hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) ho1 ho2 (hR.regs.1 .rsp) hs
        (by rw [hplain (by omega)]; exact hR.regs.1 r)
  rw [hnext, ← bytesv_W64] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin rfl⟩
  · refine R.of_store hR he hwin rfl rfl ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ ?_
    · refine RegsAgree.set hR.regs .rsp _ rfl rfl (fun q => ?_) ?_
      · by_cases hq : Reg64.rsp = q
        · subst hq; rw [gprGet?_gprSet_self, gprGet?_gprSet_self]
        · rw [gprGet?_gprSet_ne _ _ hq, gprGet?_gprSet_ne _ _ hq, gprGet?_insert_rip]
      · rw [get?_zmms_gprSet, get?_insert_ne (by decide)]
    · rw [rflags_gprSet, get?_insert_ne (by decide)]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    · exact userMode64_rip_gpr hm .rsp _ _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip_gpr _ .rsp _ _
      (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2) hf
      (by rw [rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim

