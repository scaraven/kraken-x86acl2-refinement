import KrakenRefinement.Sim.Forms.Rmw.FinishSt
import KrakenRefinement.Sim.Forms.AluImm.WurPost
import KrakenRefinement.Model.Forms.Rmw.Shift

/-!
# Stage S4 (read-modify-write): the library lemma for an operation with undefined flags

`rmw_finish_wur`: the model's step writes the flags `out` with the bits `undef` drawn by the
choice source (`WurStore`, `write_user_rflags out undef`), then `wsz w` bytes of `v` at `A` and
`rip`; Kraken's step, for every status whose bits agree with `out` wherever `undef` is clear
(`WurBits`), stores `v` at the same `A`. The store window is `A .. A + w.bytes - 1`. As
`rmw_finish_st`, it does not mention how `v`, `out` or `undef` were computed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

theorem rmw_finish_wur {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ) (he : Encodable E hints)
    {w : Width} (k : Nat) (A : BitVec 64) (v : BitVec w.bits) {f out undef : BitVec 32}
    (hf : σ.regs.get? .rflags = some f)
    (hwin : ∀ j < w.bytes, A + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : WurStore (x86_fetch_decode_execute ()) σ f out undef
      (wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w)))
      (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ c p a z sf o : Bool, WurBits out undef c p a z sf o →
      ({ s.data with status := ⟨c, p, a, z, sf, o⟩ }.store A (w := w) v
        fun d' => .done ⟨d', nxt k⟩).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) = (nxt k).toBitVec := by
    simp [nxt, hpc]
  obtain ⟨c, p, a, z, sf, o, cs, hc, hp, ha, hz, hs, ho, hr⟩ := hrun
  have hb : WurBits out undef (c.getLsbD 0) (p.getLsbD 0) (a.getLsbD 0) (z.getLsbD 0)
      (sf.getLsbD 0) (o.getLsbD 0) := by
    simp only [WurBits, bool_to_bits_getLsbD]
    exact ⟨hc, hp, ha, hz, hs, ho⟩
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (updFlags f (bool_to_bits (c.getLsbD 0))
          (bool_to_bits (p.getLsbD 0)) (bool_to_bits (a.getLsbD 0)) (bool_to_bits (z.getLsbD 0))
          (bool_to_bits (sf.getLsbD 0)) (bool_to_bits (o.getLsbD 0)))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w))
        choiceState := cs } := by
    rw [hr]
    simp only [bool_to_bits_getLsbD]
    exact write_iptr_run hcan (by rw [get?_insert_ne (by decide)]; exact hlog)
  obtain ⟨-, hQ, hC⟩ := storeW_all (hstep _ _ _ _ _ _ hb)
  have hn8 : wsz w ≤ 8 := by rcases wsz_cases w with h | h | h | h <;> omega
  rw [bytes_wsz] at hwin
  exact sim_storeN_flags_rip hn8 hR he hf _ _ _ _ _ _ cs hwin hrun2 hQ
    (by simp only [bytes_wsz, res_toInt]) rfl rfl rfl rfl hpc' hC.1

end KrakenRefinement.Sim.Rmw
