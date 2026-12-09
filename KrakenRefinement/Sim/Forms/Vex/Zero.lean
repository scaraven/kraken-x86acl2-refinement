import KrakenRefinement.Sim.Forms.Vex.Move
import KrakenRefinement.Model.Forms.Vex.Zero

/-!
# C-5 `vzeroupper` (EXTEND-ABC §1.5)

`vzeroupper` (at any `AvxWidth` tag, which Kraken ignores) under `Enc.encX`: `C5 F8 77`, or with
the hint's `vex3` `C4 E1 78 77`. Kraken (`RegZmms.zeroUpper`) and the model both clear every bit
from 128 up of registers 0 to 15 and leave 16 to 31 unchanged.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Vex

/-- `vzeroupper`, at any width tag and address size. -/
def VZeroUpper (i : Instr) : Prop := ∃ (aw : Width) (w : AvxWidth), i = .avx aw w .vzeroupper

theorem enc_vzeroupper {L : Labels} {c : EncCtx Enc.encX.Hint} {aw : Width} {w : AvxWidth}
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx aw w .vzeroupper) = some bs) :
    bs = Enc.vexPrefix c.hint.2.vex3 false false false 1 false 0 false 0 ++ [0x77] := by
  have he' := encX_avx he
  simp only [Enc.avxForms, Option.bind_eq_bind, Option.bind_some] at he'
  obtain ⟨c', hc, hres⟩ := firstFit_mem he'
  simp only [List.mem_singleton] at hc
  subst hc
  rw [resolve_eq, mapM_lits] at hres
  simp only [Option.map_some, Option.some.injEq] at hres
  rw [← hres, flatten_map_singleton]

theorem zmmVec_zeroUpper (z : RegZmms) : zmmVec z.zeroUpper = zeroUpperVec (zmmVec z) := by
  apply Vector.ext
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
      i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
      i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp [zeroUpperVec, zmmVec, RegZmms.zeroUpper, RegZmms.set512, RegZmms.get512,
    take_eq_setWidth] <;>
    rfl

theorem vzeroupper_effect [Host] (k : Nat) (aw : Width) (w : AvxWidth) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.avx aw w .vzeroupper) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.zeroUpper },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

theorem instrSim_vzeroupper : InstrSimFor Enc.encX VZeroUpper := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_vzeroupper hbs
  rw [vzeroupper_effect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨pf, vp, d, hadr, -, hlck, hd, hdo, hfde⟩ := decode_vex_plain hm hrip (by decide)
    (by decide) hbs' hbytes hcan
  have hL : bs.length ≤ 15 := by
    rw [hbs', vexPrefix_eq]; split <;> simp
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64 bs.length := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (σ.regs.insert .zmms (zmmVec s.data.zmms.zeroUpper)).insert .rip x } := by
    rw [hfde, dispatch_vzeroupper _ _ _ _ _ _ _ _ hd hdo.vvvv hdo.pp hdo.l, run_bind,
      Model.Sse.chk_exc_legacy_run hm _ (by decide) _ hlck]
    simp only
    rw [zmmVec_zeroUpper, hx]
    exact vzeroupper_run hm _ hL hcan hd hdo.l hz
  exact sim_zmm_rip hR hpost hQ rfl rfl rfl rfl rfl (by
    rw [hx, hpc]; generalize bs.length = L; simp) hC.1

end KrakenRefinement.Sim.Vex
