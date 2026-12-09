import KrakenRefinement.Sim.Forms.Rmw.Decode

/-!
# Stage S4 (read-modify-write): the library lemma

`rmw_finish` is the one lemma every read-modify-write (and memory `cmp`/`test`) form ends with.
Its hypotheses:
* the model's step reaches `write_user_rflags out undef; write_iptr` on the state whose memory is
  `rmwMem o.n (wsz w) σ.mem A ((o.res x y).setWidth 64)`: the `wsz w` bytes of Kraken's result
  written at the address `A` it was loaded from (`rmw_eg_run`, `rmw_ei_run`), nothing written for
  `cmp`/`test`;
* the flags write stores Kraken's status `o.kst x y af` for some AF (`bop_spec_all`);
* Kraken's step is `memNext k o A x y af s.data` for every AF (`bop_mr_all`, `bop_mi_all`): the
  status, then the store of `o.res x y` at the same `A`, which succeeds only inside Kraken's data
  memory.
Its conclusion is `InstrSimFor`'s: a one-step model run to a state related by `R` to Kraken's
outcome, with `MemAgree` kept by `R.of_storeN` (the store window is the loaded window; the
loaded bytes are not needed after the load). The value `x` loaded and the AF value are arbitrary,
so the lemma is width- and operation-generic and every cell is an instantiation.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rmw
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

omit [SailChoice] in
theorem bytes_wsz (w : Width) : w.bytes = wsz w := by cases w <;> rfl

omit [SailChoice] in
theorem res_toInt (w : Width) (v : BitVec w.bits) :
    ((v.setWidth 64).setWidth (8 * wsz w)).toInt = v.toInt := by
  cases w <;> exact congrArg BitVec.toInt (setWidth_res_all _ v)

/-- The library lemma for an arbitrary pure operation whose destination is memory: the model's
flags action `F` then `write_iptr` on the state with `v` written at `A`, against Kraken's status
`st a` and store of `v` at the same `A`, for every `a`. -/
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

/-- `rmw_finish_st` for `BOp`, with the no-store branch of `cmp`/`test`. -/
theorem rmw_finish {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R E hints s σ) (he : Encodable E hints) (o : BOp)
    {w : Width} (k : Nat) (A : BitVec 64) (x y : BitVec w.bits) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {out undef : BitVec 32}
    (hflags : ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
      (write_user_rflags out undef).run σ =
        .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (o.kst x y af)),
                        choiceState := cs })
    (hwin : ∀ j < w.bytes, A + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        { σ with mem := rmwMem o.n (wsz w) σ.mem A ((o.res x y).setWidth 64) })
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ af : Bool, (memNext k o A x y af s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) = (nxt k).toBitVec := by
    simp [nxt, hpc]
  unfold rmwMem at hrun
  rw [writes_eg] at hrun
  cases hwr : o.writes
  · simp only [hwr, Bool.not_false, ↓reduceIte] at hrun
    obtain ⟨af, cs, hfl⟩ := hflags σ hf
    have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := (σ.regs.insert .rflags (stUpd f (o.kst x y af))).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
          choiceState := cs } := by
      rw [hrun, run_bind, hfl]
      exact write_iptr_run hcan (by rw [get?_insert_ne (by decide)]; exact hlog)
    have h := hstep af
    simp only [memNext, hwr, Bool.false_eq_true, ↓reduceIte, Effects.All] at h
    obtain ⟨hQ, hC⟩ := h
    exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun2 hQ rfl rfl rfl rfl rfl hpc' hC.1
  · simp only [hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
    refine rmw_finish_st hR he k A (o.res x y) (o.kst x y) hf hflags hwin hrun hcan hpc
      fun af => ?_
    have h := hstep af
    simpa only [memNext, hwr, ↓reduceIte] using h

omit [SailChoice] in
/-- `Reg64s.set` at any width writes the merged 64-bit value (`set_narrow` at every width). -/
theorem set_all {w : Width} (m : Reg64s) (r : Reg w) (v : BitVec w.bits) :
    m.set r v = m.set64 r.base (nmerge m r v) := by
  cases w <;> cases r <;> simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self]

/-- `rr_finish` (stage E8) at every width: the end of a form whose destination is a register. -/
theorem rr_finish_all {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R E hints s σ) (o : BOp) {w : Width}
    (k : Nat) (d : Reg w) (y : BitVec w.bits) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {out undef : BitVec 32}
    (hflags : ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
      (write_user_rflags out undef).run σ =
        .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (o.kst (s.data.regs.get d) y af)),
                        choiceState := cs })
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        (if o.writes then
            { σ with
              regs := gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d) y)) }
          else σ))
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ af : Bool, Q (bopNext k o d y af s.data) ∧ CanonSucc (bopNext k o d y af s.data)) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : ∀ af, s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
      (bopNext k o d y af s.data).pc.toBitVec := by
    intro af; simp [bopNext, hpc]
  cases hwr : o.writes
  · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨af, cs, hfl⟩ := hflags σ hf
    have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := (σ.regs.insert .rflags (stUpd f (o.kst (s.data.regs.get d) y af))).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
          choiceState := cs } := by
      rw [hrun, run_bind, hfl]
      exact write_iptr_run hcan (by rw [get?_insert_ne (by decide)]; exact hlog)
    obtain ⟨hQ, hC⟩ := hstep af
    exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun2 hQ (by simp [bopNext, hwr]) rfl rfl rfl rfl
      (hpc' af) hC.1
  · simp only [hwr, ↓reduceIte] at hrun
    have hfW : ({ σ with
          regs := gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d) y)) } :
        XState).regs.get? .rflags = some f := by
      rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hf
    obtain ⟨af, cs, hfl⟩ := hflags _ hfW
    have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := ((gprSet σ.regs d.base
            (nmerge s.data.regs d (o.res (s.data.regs.get d) y))).insert
            .rflags (stUpd f (o.kst (s.data.regs.get d) y af))).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
          choiceState := cs } := by
      rw [hrun, run_bind, hfl]
      exact write_iptr_run hcan (by
        rw [get?_insert_ne (by decide),
          get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
        exact hlog)
    obtain ⟨hQ, hC⟩ := hstep af
    exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ cs hrun2 hQ
      (by simp only [bopNext, hwr, ↓reduceIte]; exact set_all _ _ _) rfl rfl rfl rfl
      (hpc' af) hC.1

end KrakenRefinement.Sim.Rmw
