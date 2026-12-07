import KrakenRefinement.Sim.Bridge.Mov
import KrakenRefinement.Model.Forms.Ret

/-!
# Layer (b) for `ret`

`Ret i`: `ret` (any address and operand size: neither Kraken nor the encoder reads them). The
encoder emits `C3`; the model lemma is `ret_step`. The return address comes from Kraken's 8-byte
load at `rsp` (`load64_all`, `MemAgree.load`); the canonicity of `rsp + 8` and of the return
address, which the model checks, come from `CanonSucc` of Kraken's successor.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `ret`. -/
def Ret (i : Instr) : Prop := ∃ aw w, i = .regular aw w .ret

/-- Kraken's step of `ret` at directive `k`. -/
theorem ret_instrEffect [Host] (k : Nat) (aw w : Width) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w .ret) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W64 (fun ra d' => Effects.done
      ⟨{ d' with regs := d'.regs.set64 .rsp (dat.regs.get64 .rsp + 8) },
        Int64.ofBitVec ra⟩)).All P := Iff.rfl

theorem enc_ret {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width}
    {bs : List UInt8} (he : Enc.encode L a n h (.regular aw w .ret) = some bs) :
    n = bs.length ∧ bs = [0xC3] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.lits] at he
  simp [Enc.firstFit, Enc.resolve] at he
  obtain ⟨rfl, rfl⟩ := he
  simp

theorem instrSim_ret : InstrSimFor Enc.enc Ret := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, rfl⟩ := enc_ret (L := inferInstance) (a := Host.addrOf k) (h := hints k) (aw := aw) (w := w) hbs
  rw [ret_instrEffect] at hstep
  obtain ⟨bs8, hl8, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have h0 := hbytes 0 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 8#64) := by
    have := hC.2
    simp only [rspOf, get64_set64_self] at this
    exact this
  have hrun := ret_step hm hrip (fun j hj => hcan j (by simp; omega)) h0 (hR.regs.1 .rsp)
    (fun j hj => by
      rcases Nat.lt_or_ge j 8 with hj' | hj'
      · exact hcw j (by omega)
      · rw [show j = 8 by omega]; exact hsp8) _ hmb
    (by rw [hv]; simpa using hC.1)
  rw [hv] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · refine RegsAgree.set hR.regs .rsp _ rfl rfl (fun q => ?_) ?_
      · rw [gprGet?_insert_rip]; rfl
      · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
    · rw [get?_insert_ne (by decide), rflags_gprSet]
    · rw [Std.ExtDHashMap.get?_insert_self]
      simp
    · exact userMode64_gpr_rip hm .rsp _ _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl
    exact frame_gpr_rip _ .rsp _ _ (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2

end KrakenRefinement.Sim
