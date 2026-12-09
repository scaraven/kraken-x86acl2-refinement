import KrakenRefinement.Sim.Forms.Jcc
import KrakenRefinement.Model.Forms.Control.Jmp

/-!
# B5 `Control`: `jmp e` with a relative target

`JmpRel i`: an unconditional jump to `e` relative to the end of the instruction (any address and
operand size: neither Kraken nor the encoder reads them for `.rel`). The encoder emits `EB rel8`
when the offset fits (or under `rel := .short`) and `E9 rel32` otherwise (or under
`rel := .long`); the model lemmas are `jmp8_step` and `jmp32_step`. Kraken jumps to
`p.upper + e.interp! p`; the model to the end of the instruction plus the sign-extended offset,
which holds the value of `e` over the same range. The model checks that the target is canonical
(`add_to_iptr`); Kraken does not, so its canonicity comes from `CanonSucc` of Kraken's successor.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control

namespace KrakenRefinement.Sim.Control

/-- `jmp e` with a relative target. -/
def JmpRel (i : Instr) : Prop := ∃ aw w e, i = .regular aw w (.jmp (.rel e))

/-- Kraken's step of `jmp e` at directive `k`. -/
theorem jmpRel_instrEffect [Host] (k : Nat) (aw w : Width) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.jmp (.rel e))) dat).All P ↔
    P ⟨dat, Int64.ofBitVec (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) +
      e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec⟩ :=
  Iff.rfl

/-- The encoder's bytes for `jmp e`: `EB rel8` or `E9 rel32`, the offset holding the value of `e`
over the instruction's own range. -/
theorem enc_jmp_rel {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.jmp (.rel e))) = some bs) :
    n = bs.length ∧
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    ((bs = 0xEB :: Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨
     (bs = 0xE9 :: Enc.leBytes v 4 ∧ Enc.inS 32 v)) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.branchOp, Enc.relCands,
    Enc.lits] at he
  by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt <;>
  by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
  cases hd : h.rel <;>
  simp [hd, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he <;>
  obtain ⟨rfl, rfl⟩ := he <;>
  simp [c8, c32]

theorem instrSim_jmpRel : InstrSimFor Enc.enc JmpRel := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_jmp_rel (h := hints k) hbs
  rw [jmpRel_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hb' := bytes_getD hbytes
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  -- Kraken's target
  let tgt : BitVec 64 := (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) +
      e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec
  have htc : Canonical tgt := by simpa [tgt] using hC.1
  have hend : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  -- the model target, from any offset width `m` holding the value of `e`
  have htgt : ∀ (m : Nat) (x : BitVec m), x.toInt =
      (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
        (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt →
      s.pc.toBitVec + BitVec.ofNat 64 bs.length + x.signExtend 64 = tgt := by
    intro m x hx
    rw [hend, show x.signExtend 64 = BitVec.ofInt 64 x.toInt from rfl, hx, Int64.toInt,
      BitVec.ofInt_toInt]
    simp only [tgt, Int64.toBitVec_add]
    rw [hlen]
    rfl
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip tgt }) := by
    simp only at hshape
    generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
      (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hshape htgt
    rcases hshape with ⟨hbs2, hv⟩ | ⟨hbs2, hv⟩
    · have hl : bs.length = 2 := by rw [hbs2]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      rw [hbs2] at h0 h1
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.add_zero] at h0 h1
      rw [leBytes_one] at h1
      have ht := htgt 8 (BitVec.ofInt 8 v) (by
        rw [BitVec.toInt_ofInt]; simp [Enc.inS] at hv; exact Int.bmod_eq_of_le (by omega) (by omega))
      rw [hl] at ht
      have := jmp8_step hm hrip (fun j hj => hcan j (by omega)) h0 h1 (by rw [ht]; exact htc)
      rw [ht] at this
      exact ⟨this⟩
    · have hl : bs.length = 5 := by rw [hbs2]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      rw [hbs2] at h0
      simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.add_zero] at h0
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + 1#64 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (1 + j) (by omega)
        rw [← add_ofNat_add_ofNat, show 1 + j = j + 1 by omega, hbs2] at this
        simpa using this
      have ht := htgt 32 (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4) (by
        rw [rbAcc_leBytes, BitVec.toInt_ofInt]; simp [Enc.inS] at hv
        exact Int.bmod_eq_of_le (by omega) (by omega))
      rw [hl] at ht
      have := jmp32_step hm hrip (fun j hj => hcan j (by omega)) h0 _ himm (by rw [ht]; exact htc)
      rw [ht] at this
      exact ⟨this⟩
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR (RegsAgree.keep hR.regs rfl rfl (fun q => ?_) ?_)
      (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self]; simp [tgt]
    · exact userMode64_rip hm _ rfl
  · exact frame_of_regs rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

/-! Both encodings occur (census: `eb rel8` ×7, `e9 rel32` ×5). -/

example : JmpRel (.regular .W64 .W64 (.jmp (.rel (.int64 0x10)))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 2 {} (.regular .W64 .W64 (.jmp (.rel
      (.int64 0x10)))) = some [0xeb, 0x10] ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 5 { rel := .long } (.regular .W64 .W64 (.jmp
      (.rel (.int64 0x10)))) = some [0xe9, 0x10, 0x00, 0x00, 0x00] :=
  ⟨⟨_, _, _, rfl⟩, by decide +kernel, by decide +kernel⟩

end KrakenRefinement.Sim.Control
