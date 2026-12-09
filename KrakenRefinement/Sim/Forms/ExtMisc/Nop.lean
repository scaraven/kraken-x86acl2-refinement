import KrakenRefinement.Sim.Forms.NopAlign.Form

/-!
# E4 `ExtMisc`: `nop n` (EXTEND-ABC §1.1, A-10)

`NopN i`: `.nop n` (any length `n`, any address and operand size). Kraken's step is `next s`:
only the pc moves, to the end of the directive. The encoder emits `Enc.nops h.nops n`, the same
NOP padding as for `.nopalign` (`Sim/Forms/NopAlign/Form.lean`), which the model executes as a
sequence of NOPs that only move `rip` (`Model.NopAlign.nops_run`): as many model steps as there
are NOPs (none for `n = 0`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.ExtMisc

/-- `nop n`. -/
def NopN (i : Instr) : Prop := ∃ aw w n, i = .regular aw w (.nop n)

/-- Kraken's step of `.nop n` at directive `k`: the pc moves past the directive. -/
theorem nop_instrEffect [Host] (k : Nat) (aw w : Width) (n : Nat) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.nop n)) dat).All P ↔
    P ⟨dat, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-- The encoder's bytes for `.nop n` are `n` bytes of NOP padding. -/
theorem enc_nop {L : Labels} {addr : Int64} {m : Nat} {h : Enc.Hint} {aw w : Width} {n : Nat}
    {bs : List UInt8} (he : Enc.encode L addr m h (.regular aw w (.nop n)) = some bs) :
    bs = Enc.nops h.nops n := by
  simp only [Enc.encode, Enc.encodeAt] at he
  split at he <;> cases he; rfl

theorem instrSim_nopN : InstrSimFor Enc.enc NopN := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, m, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain rfl := enc_nop (L := inferInstance) (addr := Host.addrOf k) (h := hints k) (aw := aw)
    (w := w) hbs
  rw [Enc.length_nops] at hlen hcan
  rw [nop_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨n, hrun⟩ := KrakenRefinement.Model.NopAlign.nops_run (hints k).nops m hm hR.pc.1
    (hR.regs.1 .rax) hcan
    (fun j hj => bytes_getD hbytes j (by rw [Enc.length_nops]; exact hj))
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 m =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, hlen]
  rw [hpc'] at hrun
  refine ⟨n, _, _, hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR (RegsAgree.keep hR.regs rfl rfl (fun q => ?_) ?_)
      (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · exact Std.ExtDHashMap.get?_insert_self
    · exact userMode64_rip hm _ rfl
  · exact frame_of_regs rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim.ExtMisc
