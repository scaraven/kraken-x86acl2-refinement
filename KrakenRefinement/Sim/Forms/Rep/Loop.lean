import KrakenRefinement.Sim.Forms.Rep.Iter

/-!
# String instructions: the `rep` loop (EXTEND-ABC §3.1, B-1)

A `rep` string instruction is one Kraken step and `count + 1` model steps: one per iteration
(`movs_iter`, `stos_iter`, the model's rip staying at the instruction) and a last one at count
zero that only moves rip on (`movs_zero`, `stos_zero`). `rep_loop` composes them by induction on
the count.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Rep KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rep

set_option linter.unusedSimpArgs false

theorem dec64 (v : BitVec 64) (c : Nat) (h : v.toNat = c + 1) :
    (v + BitVec.ofInt 64 (-1)).toNat = c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have : ((-1 : Int) % (2 ^ 64 : Nat)).toNat = 2 ^ 64 - 1 := by decide
  rw [this]
  have := v.isLt
  omega

theorem dec32 (v : BitVec 32) (c : Nat) (h : v.toNat = c + 1) :
    (v + BitVec.ofInt 32 (-1)).toNat = c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have : ((-1 : Int) % (2 ^ 32 : Nat)).toNat = 2 ^ 32 - 1 := by decide
  rw [this]
  have := v.isLt
  omega

/-- Stepping the count register down at the address size lowers the count by one. -/
theorem ptr_dec (a : Nat) (ha : a = 4 ∨ a = 8) (v : BitVec 64) (c : Nat)
    (h : (ptrOf a v).toNat = c + 1) : (ptrOf a (ptrStep a v (-1))).toNat = c := by
  rcases ha with rfl | rfl
  · simp only [ptrOf, ptrStep, ↓reduceIte, BitVec.toNat_setWidth] at h ⊢
    have h32 : (v.setWidth 32).toNat = c + 1 := by rw [BitVec.toNat_setWidth]; omega
    have := dec32 _ _ h32
    have := (v.setWidth 32 + BitVec.ofInt 32 (-1)).isLt
    omega
  · simp only [ptrOf, ptrStep, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    exact dec64 v c h

theorem runN_succ_of_one [SailChoice] {σ σ₁ : XState} (h : runN 1 σ = some σ₁) (n : Nat) :
    runN (n + 1) σ = runN n σ₁ := by
  simp only [runN, Option.bind_eq_bind] at h ⊢
  cases hx : xstep σ with
  | none => simp [hx] at h
  | some σ' => simp [hx] at h ⊢; rw [h]

variable [SailChoice] [Host] {hints : Nat → Enc.Hint}

/-- The model step at count zero, after its decode: only rip moves on. -/
theorem sim_zero {d : MachineData} {pc pc' : Int64} {σ : XState}
    (hR : R Enc.enc hints ⟨d, pc⟩ σ) (hnext : Canonical pc'.toBitVec)
    (hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip pc'.toBitVec }) :
    runN 1 σ = some { σ with regs := σ.regs.insert .rip pc'.toBitVec } ∧
      R Enc.enc hints ⟨d, pc'⟩ { σ with regs := σ.regs.insert .rip pc'.toBitVec } ∧
      Frame ⟨d, pc⟩ σ { σ with regs := σ.regs.insert .rip pc'.toBitVec } := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨runN_one hrun, ?_, frame_of_regs rfl
    (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
    (by rw [get?_insert_ne (by decide)]; exact hf) rfl⟩
  refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hnext⟩ rfl rfl ?_
  · exact RegsAgree.keep hR.regs rfl rfl (fun q => gprGet?_insert_rip _ _ q)
      (get?_insert_ne (by decide))
  · exact get?_insert_ne (by decide)
  · exact Std.ExtDHashMap.get?_insert_self
  · exact userMode64_rip hR.mode _ rfl

theorem movs_zero {k : Nat} {aw w : Width} (haw : aw = .W64 ∨ aw = .W32)
    (hk : Host.prog[k]? = some (.instr (.regular aw w (.movs true)) : Directive))
    (he : Encodable Enc.enc hints) {d : MachineData} {σ : XState}
    (hR : R Enc.enc hints ⟨d, Host.addrOf k⟩ σ)
    (h0 : ptrOf (aOf aw) (d.regs.get64 .rcx) = 0) :
    ∃ σ', runN 1 σ = some σ' ∧
      R Enc.enc hints ⟨d, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ σ' ∧
      Frame ⟨d, Host.addrOf k⟩ σ σ' := by
  obtain ⟨rf, hnext, hfde⟩ := str_decode (hints := hints) haw true 0xa4
    (fun _ _ _ => rfl) (by rcases opB_movs w with h | h <;> simp [h]) hk he hR
  obtain ⟨hlck, -, hadr, hrep, -⟩ := psB_fold aw w true rf
  rw [dispatch_movs] at hfde
  simp only [run_bind, pfStr_lck, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    run_pure] at hfde
  rw [movs_rep0_run hR.mode (aOf aw) (aOf_cases haw)
    (by rw [pfStr_adr, hadr]; rcases haw with rfl | rfl <;> simp [aOf])
    (by rw [pfStr_rep, hrep]; rfl) (hR.regs.1 .rcx) h0 _ hnext] at hfde
  exact ⟨_, sim_zero hR hnext hfde⟩

theorem stos_zero {k : Nat} {aw w : Width} (haw : aw = .W64 ∨ aw = .W32)
    (hk : Host.prog[k]? = some (.instr (.regular aw w (.stos true)) : Directive))
    (he : Encodable Enc.enc hints) {d : MachineData} {σ : XState}
    (hR : R Enc.enc hints ⟨d, Host.addrOf k⟩ σ)
    (h0 : ptrOf (aOf aw) (d.regs.get64 .rcx) = 0) :
    ∃ σ', runN 1 σ = some σ' ∧
      R Enc.enc hints ⟨d, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ σ' ∧
      Frame ⟨d, Host.addrOf k⟩ σ σ' := by
  obtain ⟨rf, hnext, hfde⟩ := str_decode (hints := hints) haw true 0xaa
    (fun _ _ _ => rfl) (by rcases opB_stos w with h | h <;> simp [h]) hk he hR
  obtain ⟨hlck, -, hadr, hrep, -⟩ := psB_fold aw w true rf
  rw [dispatch_stos] at hfde
  simp only [run_bind, pfStr_lck, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    run_pure] at hfde
  rw [stos_rep0_run hR.mode (aOf aw) (aOf_cases haw)
    (by rw [pfStr_adr, hadr]; rcases haw with rfl | rfl <;> simp [aOf])
    (by rw [pfStr_rep, hrep]; rfl) (hR.regs.1 .rcx) h0 _ hnext] at hfde
  exact ⟨_, sim_zero hR hnext hfde⟩

/-- **The `rep` loop.** `count` iterations (`hiter`) and the count-zero step (`hzero`). -/
theorem rep_loop {k : Nat} {aw : Width} (haw : aw = .W64 ∨ aw = .W32)
    (step : MachineData → (MachineData → Effects) → Effects) (df0 : Bool)
    {P : MachineState → Prop}
    (hiter : ∀ (d : MachineData) (σ : XState) (K : MachineData → Effects),
      R Enc.enc hints ⟨d, Host.addrOf k⟩ σ → d.df = df0 →
      ptrOf (aOf aw) (d.regs.get64 .rcx) ≠ 0 → (step d K).All P →
      ∃ d₁ σ₁, (K d₁).All P ∧ runN 1 σ = some σ₁ ∧
        R Enc.enc hints ⟨@MachineData.stepString ⟨aw⟩ d₁ .rcx (-1), Host.addrOf k⟩ σ₁ ∧
        Frame ⟨d, Host.addrOf k⟩ σ σ₁ ∧ SameDom ⟨d, Host.addrOf k⟩ ⟨d₁, Host.addrOf k⟩ ∧
        d₁.regs.get64 .rcx = d.regs.get64 .rcx ∧ d₁.df = d.df)
    (hzero : ∀ (d : MachineData) (σ : XState), R Enc.enc hints ⟨d, Host.addrOf k⟩ σ →
      ptrOf (aOf aw) (d.regs.get64 .rcx) = 0 →
      ∃ σ', runN 1 σ = some σ' ∧
        R Enc.enc hints ⟨d, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ σ' ∧
        Frame ⟨d, Host.addrOf k⟩ σ σ') :
    ∀ (c : Nat) (d : MachineData) (σ : XState), R Enc.enc hints ⟨d, Host.addrOf k⟩ σ →
      d.df = df0 → (ptrOf (aOf aw) (d.regs.get64 .rcx)).toNat = c →
      (@MachineData.repeatString ⟨aw⟩ step c d (nextK k)).All P →
      ∃ n σ' s', runN n σ = some σ' ∧ P s' ∧ R Enc.enc hints s' σ' ∧
        Frame ⟨d, Host.addrOf k⟩ σ σ' ∧ SameDom ⟨d, Host.addrOf k⟩ s' := by
  intro c
  induction c with
  | zero =>
    intro d σ hR _ hc hall
    have h0 : ptrOf (aOf aw) (d.regs.get64 .rcx) = 0 := BitVec.eq_of_toNat_eq (by simpa using hc)
    obtain ⟨σ', h1, hR', hF⟩ := hzero d σ hR h0
    exact ⟨1, σ', _, h1, hall, hR', hF, fun _ => Iff.rfl⟩
  | succ c ih =>
    intro d σ hR hdf hc hall
    have hne : ptrOf (aOf aw) (d.regs.get64 .rcx) ≠ 0 := by
      intro h; rw [h] at hc; simp at hc
    obtain ⟨d₁, σ₁, hK, h1, hR₁, hF₁, hD₁, hrcx, hdf₁⟩ := hiter d σ _ hR hdf hne hall
    have hc' : (ptrOf (aOf aw) ((@MachineData.stepString ⟨aw⟩ d₁ .rcx (-1)).regs.get64 .rcx)).toNat
        = c := by
      rw [stepString_eq haw]
      simp only [get64_set64_self]
      rw [hrcx]; exact ptr_dec _ (aOf_cases haw) _ _ hc
    obtain ⟨n, σ', s', hn, hP, hR', hF, hD⟩ := ih _ σ₁ hR₁
      (by rw [stepString_eq haw]; exact hdf₁.trans hdf) hc' hK
    have hD₁' : SameDom ⟨d, Host.addrOf k⟩ ⟨@MachineData.stepString ⟨aw⟩ d₁ .rcx (-1),
        Host.addrOf k⟩ := by
      rw [stepString_eq haw]; exact hD₁
    exact ⟨n + 1, σ', s', (runN_succ_of_one h1 n).trans hn, hP, hR',
      frame_trans hF₁ hF hD₁', sameDom_trans hD₁' hD⟩

end KrakenRefinement.Sim.Rep
