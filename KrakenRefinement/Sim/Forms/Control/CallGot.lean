import KrakenRefinement.Sim.Lib.RipRel
import KrakenRefinement.Sim.Forms.Call
import KrakenRefinement.Sim.Forms.Control.Post
import KrakenRefinement.Model.Forms.Control.CallFF

/-!
# B5 `Control`: `call [rip + e]` (calls through the GOT)

`CallGot i`: an indirect call whose target is the 8 bytes at `[rip + e]` (address and operand
size 64, as in the plan). The encoder's only form is `FF 15 disp32` (ModRM mod = 00, r/m = 101,
no REX), the disp32 holding the value of `e` over the instruction's own range; the model lemma
is `call_ff_rip_step`, whose effective address is `effaddr_rip_at_run` with `L = 2`.

Kraken loads the slot (`Effects.All` is `False` unless its 8 bytes are in Kraken's data memory,
which `R` relates to the model memory), pushes the end of the instruction and jumps to the
loaded value. The model faults on a non-canonical target; Kraken does not check it, so the
target's canonicity comes from `CanonSucc` of Kraken's successor.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control

namespace KrakenRefinement.Sim.Control

/-- `call [rip + e]`. -/
def CallGot (i : Instr) : Prop := ∃ e, i = .regular .W64 .W64 (.call (.mem ⟨some .rip, none, e⟩))

/-- Kraken's step of `call [rip + e]` at directive `k`. -/
theorem callGot_instrEffect [Host] (k : Nat) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, e⟩))) dat).All P ↔
    (dat.load (krAddrRip dat.regs e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
        (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
        (fun d' => Effects.done ⟨d', Int64.ofBitVec t⟩)))).All P := Iff.rfl

/-- The encoder's bytes for `call [rip + e]`. -/
theorem enc_call_got {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, e⟩))) =
      some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = [0xFF, 0x15] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.branchOp] at he
  by_cases c6 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
  simp [Enc.withModRM, Enc.memMod, Enc.digit, Enc.lits, Enc.rex, c6,
    show (Width.W64 != Width.W64) = false from rfl,
    Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes] at he ⊢
  obtain ⟨-, rfl⟩ := he
  simp [c6, Enc.modrm]

theorem instrSim_callGot : InstrSimFor Enc.enc CallGot := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hsh, hin⟩ := enc_call_got hbs
  rw [callGot_instrEffect, krAddrRip_eq] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hb' := bytes_getD hbytes
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hsh hin
  have hl : bs.length = 6 := by rw [hsh]; simp [Enc.leBytes]
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  -- the slot address: Kraken's is the model's
  have hval : s.pc.toBitVec + BitVec.ofNat 64 6 +
      (rbAcc 4 (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) 4).signExtend 64 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec +
        (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec := by
    rw [rbAcc_leBytes, signExtend_ofInt32 _ hin, ← hl, hnext, ← hvv, ← hlen, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have h0 := hb' 0 (by omega)
  have h1 := hb' 1 (by omega)
  rw [hsh] at h0 h1
  have hdisp : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 2 + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
    have := hb' (2 + j) (by rw [hl]; omega)
    rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega, hsh] at this
    simpa [List.getElem?_append_right] using this
  -- the slot read
  obtain ⟨hcs, hms⟩ := MemAgree.load hR.dmem hl8
  rw [← hval] at hcs hms
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  -- the stack window
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcw j (by omega)
  have htc : Canonical (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) := by
    rw [hv]; simpa using hC.1
  have hrun := call_ff_rip_step hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
    (by simpa using h1) _ hdisp hcs _ hms htc (hR.regs.1 .rsp) hs
  rw [show BitVec.ofNat 64 6 = BitVec.ofNat 64 bs.length by rw [hl], hnext, hv,
    ← bytesv_W64] at hrun
  exact sim_call_post hR he hwin hrun hQ (by simp) hC.1

/-! The census form `call *f@GOTPCREL(%rip)`: the slot `gotSlot f` relative to the end of the
instruction. -/

example : CallGot (.regular .W64 .W64 (.call (.mem ⟨some .rip, none,
      .sub (.gotSlot "f") .after_current_instruction⟩))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0x402000⟩ 0x401000 6 {} (.regular .W64 .W64 (.call (.mem
      ⟨some .rip, none, .sub (.gotSlot "f") .after_current_instruction⟩))) =
      some [0xff, 0x15, 0xfa, 0x0f, 0x00, 0x00] :=
  ⟨⟨_, rfl⟩, by decide +kernel⟩

end KrakenRefinement.Sim.Control
