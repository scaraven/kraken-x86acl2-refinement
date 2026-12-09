import KrakenRefinement.Sim.Bridge.Post
import KrakenRefinement.Model.Forms.NopAlign

/-!
# B6 `NopAlign`: alignment padding without a fill byte

`NopAlign i`: `.nopalign a none` (any alignment `a`, any address and operand size). Kraken's
step is `next s`: only the pc moves, to the end of the directive. The encoder emits
`alignBytes h.nops addr a none = Enc.nops h.nops n` with `n = (a - addr mod a) mod a`, for `a`
a power of two (otherwise it fails, and `Encodable` excludes the program). The model executes
those bytes as `n / m` NOPs of `m` bytes and one of `n mod m` bytes (`m` = 10 or 11 by
`h.nops`), each of which only moves `rip` (`Model.NopAlign.nops_run`), so the obligation uses
as many model steps as there are NOPs. `R`, `Frame` and `SameDom` follow as for a step that
writes only `rip`.

An explicit fill byte (`.nopalign a (some p)`) is not in the predicate (issue I-4,
`Statement/Align.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.NopAlign

/-- `.align a` without a fill byte. -/
def NopAlign (i : Instr) : Prop := ∃ aw w a, i = .regular aw w (.nopalign a none)

/-- Kraken's step of `.nopalign a pad` at directive `k`: the pc moves past the directive. -/
theorem nopalign_instrEffect [Host] (k : Nat) (aw w : Width) (a : Nat) (pad : Option Nat)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (.nopalign a pad)) dat).All P ↔
    P ⟨dat, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-- The encoder's bytes for `.nopalign a none` are NOP padding of their own length. -/
theorem enc_nopAlign {L : Labels} {addr : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width} {a : Nat}
    {bs : List UInt8} (he : Enc.encode L addr n h (.regular aw w (.nopalign a none)) = some bs) :
    ∃ m, bs = Enc.nops h.nops m := by
  simp only [Enc.encode, Enc.encodeAt, Enc.alignBytes] at he
  split at he
  · rename_i bs' heq
    obtain rfl : bs' = bs := by split at he <;> cases he; rfl
    split at heq
    · simp at heq
    · exact ⟨_, (Option.some.inj heq).symm⟩
  · simp at he

theorem instrSim_nopAlignForm : InstrSimFor Enc.enc NopAlign := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, a, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨m, rfl⟩ := enc_nopAlign (L := inferInstance) (h := hints k) hbs
  rw [Enc.length_nops] at hlen hcan
  rw [nopalign_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨n, hrun⟩ := KrakenRefinement.Model.NopAlign.nops_run (hints k).nops m hm hR.pc.1 (hR.regs.1 .rax) hcan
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

end KrakenRefinement.Sim.NopAlign
