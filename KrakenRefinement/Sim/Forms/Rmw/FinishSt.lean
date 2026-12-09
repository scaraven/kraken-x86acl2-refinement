import KrakenRefinement.Sim.Forms.Rmw.Finish

/-!
# Stage S4 (read-modify-write): the library lemma for an arbitrary pure operation

`rmw_finish` (`Finish.lean`) is stated over `BOp`. The two lemmas here take the operation's
result `v` and its status `st a` directly, so any operation that always writes its destination
(`adc`, `sbb`, and the later unary and shift families) is a thin instantiation:
* `rmw_finish_st`: the destination is memory. The model's step is a flags action `F` (which,
  for some value `a` of whatever Kraken leaves undefined, stores `stUpd f (st a)`), then
  `write_iptr`, on the state whose memory has the `wsz w` bytes of `v` written at `A`; Kraken's
  step, for every `a`, sets the status `st a` and stores `v` at the same `A`. The store window
  is `A .. A + w.bytes - 1` (`hwin`, from Kraken's load of the same window).
* `rr_finish_st`: the destination is the register `d` (for `op r, [m]`).
Neither lemma mentions how `v` or `st` were computed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

theorem rmw_finish_st {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ) (he : Encodable E hints)
    {w : Width} (k : Nat) (A : BitVec 64) (v : BitVec w.bits) {α : Type}
    (st : α → StatusFlags) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {F : SailM Unit}
    (hflags : ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (a : α) (cs : SailChoice.src.α),
      F.run σ = .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st a)),
                                 choiceState := cs })
    (hwin : ∀ j < w.bytes, A + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do F
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        { σ with mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w)) })
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ a : α, ({ s.data with status := st a }.store A (w := w) v
      fun d' => .done ⟨d', nxt k⟩).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) = (nxt k).toBitVec := by
    simp [nxt, hpc]
  have hfW : ({ σ with mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w)) } :
      XState).regs.get? .rflags = some f := hf
  obtain ⟨a, cs, hfl⟩ := hflags _ hfW
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (stUpd f (st a))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w))
        choiceState := cs } := by
    rw [hrun, run_bind, hfl]
    exact write_iptr_run hcan (by rw [get?_insert_ne (by decide)]; exact hlog)
  obtain ⟨-, hQ, hC⟩ := storeW_all (hstep a)
  have hn8 : wsz w ≤ 8 := by rcases wsz_cases w with h | h | h | h <;> omega
  rw [bytes_wsz] at hwin
  exact sim_storeN_flags_rip hn8 hR he hf _ _ _ _ _ _ cs hwin hrun2 hQ
    (by simp only [bytes_wsz, res_toInt]) rfl rfl rfl rfl hpc' hC.1

theorem rr_finish_st {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R E hints s σ) {w : Width} (k : Nat) (d : Reg w)
    (v : BitVec w.bits) {α : Type} (st : α → StatusFlags) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {F : SailM Unit}
    (hflags : ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (a : α) (cs : SailChoice.src.α),
      F.run σ = .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (st a)),
                                 choiceState := cs })
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do F
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        { σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d v) })
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ a : α,
      Q ⟨{ s.data with status := st a, regs := s.data.regs.set d v }, nxt k⟩ ∧
        CanonSucc ⟨{ s.data with status := st a, regs := s.data.regs.set d v }, nxt k⟩) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hfW : ({ σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d v) } :
      XState).regs.get? .rflags = some f := by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hf
  obtain ⟨a, cs, hfl⟩ := hflags _ hfW
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d.base (nmerge s.data.regs d v)).insert
          .rflags (stUpd f (st a))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        choiceState := cs } := by
    rw [hrun, run_bind, hfl]
    exact write_iptr_run hcan (by
      rw [get?_insert_ne (by decide),
        get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
      exact hlog)
  obtain ⟨hQ, hC⟩ := hstep a
  exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ cs hrun2 hQ (set_all _ _ _) rfl rfl rfl rfl
    (by simp [nxt, hpc]) hC.1

end KrakenRefinement.Sim.Rmw
