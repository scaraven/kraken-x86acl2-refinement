import KrakenRefinement.Sim.Forms.Call
import KrakenRefinement.Sim.Forms.Control.Post
import KrakenRefinement.Model.Forms.Control.CallFF

/-!
# B5 `Control`: `call r64`

`CallReg i`: an indirect call through a 64-bit register (any address size; operand size 64 as in
the plan). The encoder emits `FF /2` with mod = 11 for rax..rdi and `41 FF /2` (REX.B) for
r8..r15; the model lemmas are `call_ff_reg_step` and `call_ff_reg_rex_step`. Both sides read the
target register before they decrement `rsp`, so `call rsp` jumps to the old `rsp`. The model
faults on a non-canonical target; Kraken does not check it, so the target's canonicity comes from
`CanonSucc` of Kraken's successor. The stack window must lie in Kraken's data memory, as for the
pilot's `call`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control

namespace KrakenRefinement.Sim.Control

/-- `call r64`. -/
def CallReg (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.call (.reg (.low r .W64)))

/-- Kraken's step of `call r` at directive `k`. -/
theorem callReg_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.call (.reg (.low r .W64)))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W64.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
      (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
      (fun d' => Effects.done ⟨d', Int64.ofBitVec (dat.regs.get64 r)⟩)).All P := by
  rw [← get_low64 dat.regs r]
  exact Iff.rfl

/-- The encoder's bytes for `call r64`. -/
theorem enc_call_reg {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.call (.reg (.low r .W64)))) = some bs) :
    bs = if 8 ≤ Enc.regNum r then [0x41, 0xFF, Enc.modrm 3 2 (Enc.regNum r)]
      else [0xFF, Enc.modrm 3 2 (Enc.regNum r)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.branchOp, Enc.withModRM,
    Enc.regMod, Enc.regCode, Enc.digit, Enc.lits] at he
  cases r <;> simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve] at he ⊢ <;> exact he.2.symm

/-- Decode facts of the ModRM byte of `call r64`, for every register. -/
theorem callReg_decode (r : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 2 (Enc.regNum r)).toBitVec = 3#2 ∧
    _get_modr_m_reg (Enc.modrm 3 2 (Enc.regNum r)).toBitVec = 2#3 ∧
    (Enc.regNum r < 8 → regOfIdx (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 2 (Enc.regNum r)).toBitVec) 0#8 0#2) = r) ∧
    (8 ≤ Enc.regNum r → regOfIdx (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 2 (Enc.regNum r)).toBitVec) 0x41#8 0#2) = r) := by
  cases r <;> decide

theorem instrSim_callReg : InstrSimFor Enc.enc CallReg := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_call_reg hbs
  rw [callReg_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hl8
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hl8
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcw j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  have htc : Canonical (s.data.regs.get64 r) := by simpa using hC.1
  obtain ⟨hmod, hreg, hplain, hrex⟩ := callReg_decode r
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (s.data.regs.get64 r)) .rsp
          (s.data.regs.get64 .rsp - 8#64)
        mem := wr64 σ.mem (s.data.regs.get64 .rsp - 8#64)
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    by_cases h8 : 8 ≤ Enc.regNum r
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      exact call_ff_reg_rex_step hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) (by simpa using hbytes 1 (by simp))
        (by simpa using hbytes 2 (by simp)) (by decide) (by decide) hmod hreg
        (by rw [hrex h8]; exact hR.regs.1 r) htc (hR.regs.1 .rsp) hs
    · simp only [h8, ↓reduceIte] at hshape
      subst hshape
      exact call_ff_reg_step hm hrip (fun j hj => hcan j (by simp; omega))
        (by simpa using hbytes 0 (by simp)) (by simpa using hbytes 1 (by simp)) hmod hreg
        (by rw [hplain (by omega)]; exact hR.regs.1 r) htc (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_call_post hR he hwin hrun hQ (by simp) hC.1

/-! Both encodings occur (census: `ff /2` ×5, `41 ff /2` ×7). -/

example : CallReg (.regular .W64 .W64 (.call (.reg (.low .rbp .W64)))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 2 {} (.regular .W64 .W64 (.call (.reg
      (.low .rbp .W64)))) = some [0xff, 0xd5] ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 3 {} (.regular .W64 .W64 (.call (.reg
      (.low .r11 .W64)))) = some [0x41, 0xff, 0xd3] :=
  ⟨⟨_, _, rfl⟩, by decide +kernel, by decide +kernel⟩

end KrakenRefinement.Sim.Control
