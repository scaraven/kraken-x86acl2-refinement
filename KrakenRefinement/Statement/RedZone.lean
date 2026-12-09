import KrakenRefinement.Statement.Main
import KrakenRefinement.Statement.MemSpec

/-!
# Asynchronous clobbers below the red zone (DESIGN §3.9; Kraken issue #92)

On Linux x86-64 a signal can be delivered at any instruction boundary. The kernel writes the
signal frame below `rsp - 128` (the 128-byte red zone below `rsp` is left alone), so a program
that keeps live data below `rsp - 128` is wrong on a real system. Kraken's `step1`, and therefore
`step1C` and `RefinementFor`, accept such programs. This file adds an execution model with an
adversarial environment, without changing any existing definition:

* `InSigWindow W rsp a`: `a` is one of the `W` bytes `rsp - 128 - k`, `1 ≤ k ≤ W`, computed in
  64-bit wrapping arithmetic (the window of a signal frame of at most `W` bytes).
* Kraken side: `Clobber W s t` (same pc, registers, flags and dmem domain; dmem bytes outside the
  window unchanged), `step1H W s Q` (`step1C` from every clobber of `s`), and `PostH W post s`
  (`post` holds for every clobber of `s`: a signal may also arrive after the last instruction).
* Model side: `XClobber W dom σ τ` (model memory may change only at the keys of window addresses,
  by the model's rsp, that lie in the Kraken data-memory domain `dom`), an environment
  `env : Nat → XState → XState` that clobbers before every Kraken step and after the last one,
  and `SigRun`, a run cut into segments, each ending in a state related to a successor of one
  Kraken step from the clobbered state.
* `RefinementSigFor W E S` and `refinementSig_of_stepSim : StepSimFor E S → RefinementSigFor W E S`.
* Relations to the old statements: `step1H_zero_iff`, `step1C_of_step1H`,
  `refinement_of_refinementSig` (every `W`), `refinementFor_of_refinementSig_zero`;
  `sigRun_final` (the final states are `R`-related).
* Admissible environments: `envOK_id` (no clobber) and `envFF` (0xFF at every clobberable key,
  `envFF_at`).
* Monotonicity in `W` (Kraken side): `step1H_mono`, `eventually_step1H_mono`.

The non-vacuity witnesses (a red-zone-respecting program, and a program that is refuted) are in
`Witness.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-! ## Specification -/

/-- `a` is in the signal window of `rsp`: `a = rsp - 128 - k` for some `1 ≤ k ≤ W`, mod `2^64`.
If `rsp < 128 + W` the window wraps to the top of the address space. It reaches the red zone
(and the bytes at and above `rsp`) exactly when `W ≥ 2^64 - 127`: `rsp - 1` is at distance
`2^64 - 127`. Real `W` is a few KB. -/
def InSigWindow (W : Nat) (rsp a : BitVec 64) : Prop :=
  1 ≤ (rsp - 128 - a).toNat ∧ (rsp - 128 - a).toNat ≤ W

instance (W : Nat) (rsp a : BitVec 64) : Decidable (InSigWindow W rsp a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `s` with its data memory replaced by `m`. -/
def withMem (s : MachineState) (m : DataMem) : MachineState :=
  ⟨{ s.data with dmem := m }, s.pc⟩

/-- `m` is what a signal frame can leave in `s`'s data memory: the same domain, and the same
bytes outside the window of `s`'s rsp. -/
def ClobberMem (W : Nat) (s : MachineState) (m : DataMem) : Prop :=
  (∀ a, a ∈ m ↔ a ∈ s.data.dmem) ∧
  ∀ a, ¬ InSigWindow W (rspOf s.data) a → m[a]? = s.data.dmem[a]?

/-- Kraken state `t` is `s` after a signal: only window bytes of the data memory may differ. -/
def Clobber (W : Nat) (s t : MachineState) : Prop :=
  ∃ m, ClobberMem W s m ∧ t = withMem s m

section HostSection
variable [Host]

/-- Kraken's step, sound under signals: `step1C` holds from every clobber of `s`. -/
def step1H (W : Nat) (s : MachineState) (Q : MachineState → Prop) : Prop :=
  ∀ t, Clobber W s t → step1C t Q

/-- `s'` is a successor of one Kraken step from `t`: the step succeeds from `t` (no failing
branch), and some branch (some choice of `undefined`) ends in `s'`. False from a stuck `t`, and
false if a choice type of `undefined` were empty (Kraken's are inhabited), so it adds no case. -/
def Reach (t s' : MachineState) : Prop :=
  step1 Host.exe Host.gotSlot t (fun _ => True) ∧ ¬ step1 Host.exe Host.gotSlot t (· ≠ s')

end HostSection

/-- The final postcondition under signals: `post` holds after any clobber of `s`. -/
def PostH (W : Nat) (post : MachineState → Prop) (s : MachineState) : Prop :=
  ∀ t, Clobber W s t → post t

section Model
variable [SailChoice]

/-- Model key `k` may be clobbered in `σ`: it is the key of a window address (by the model's rsp)
that lies in the Kraken data-memory domain `dom`. -/
def SigKey (W : Nat) (dom : DataMem) (σ : XState) (k : Nat) : Prop :=
  ∃ a ∈ dom, ∃ r, gprGet? σ.regs .rsp = some r ∧ InSigWindow W r a ∧ k = memKey a

/-- `τ` is `σ` after a signal: only clobberable keys change, and no key appears or disappears. -/
def XClobber (W : Nat) (dom : DataMem) (σ τ : XState) : Prop :=
  ∃ xm : Std.ExtHashMap Nat (BitVec 8), τ = { σ with mem := xm } ∧
    (∀ k, k ∈ xm ↔ k ∈ σ.mem) ∧ ∀ k, ¬ SigKey W dom σ k → xm[k]? = σ.mem[k]?

/-- An admissible environment: at every boundary `j` it maps a model state to a clobber of it. -/
def EnvOK (W : Nat) (dom : DataMem) (env : Nat → XState → XState) : Prop :=
  ∀ j σ, XClobber W dom σ (env j σ)

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- A run under `env` from boundary `j`, Kraken state `s`, model state `σ`, ending in Kraken
state `sf` and model state `σf`. At each boundary the environment clobbers (`env j σ`), and the
clobbered model state is related to a clobber `t` of `s`. Then either `post t` holds and the run
ends, or `n` model steps match one Kraken step from `t` to a successor `s'` (`Reach t s'`, which
requires Kraken's step from `t` to succeed). -/
inductive SigRun (W : Nat) (env : Nat → XState → XState) (post : MachineState → Prop) :
    Nat → MachineState → XState → MachineState → XState → Prop
  | done {j s σ t} : Clobber W s t → R E hints t (env j σ) → post t →
      SigRun W env post j s σ t (env j σ)
  | step {j s σ t s' σ' sf σf} (n : Nat) : Clobber W s t → R E hints t (env j σ) → Reach t s' →
      runN n (env j σ) = some σ' → R E hints s' σ' → SigRun W env post (j + 1) s' σ' sf σf →
      SigRun W env post j s σ sf σf

end Code

end Model

/-- Whatever Kraken proves with `Eventually (step1H W)` (and a clobber-closed postcondition)
holds on the model under every admissible environment, clobbering at Kraken step boundaries.
The final states are also `R`-related (`sigRun_final`). -/
def RefinementSigFor (W : Nat) (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop) (env : Nat → XState → XState),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → EnvOK W s.data.dmem env →
    Eventually (step1H W) (PostH W post) s →
    ∃ s' σ', SigRun E hints W env post 0 s σ s' σ' ∧ post s' ∧ Frame s σ σ' ∧ SameDom s s'

/-! ## Load-bearing lemmas -/

/-- A clobber keeps the data-memory domain. -/
theorem Clobber.sameDom {W : Nat} {s t : MachineState} (h : Clobber W s t) : SameDom s t := by
  obtain ⟨m, ⟨hdom, -⟩, rfl⟩ := h
  exact hdom

/-- No signal is a clobber. -/
theorem clobber_refl (W : Nat) (s : MachineState) : Clobber W s s :=
  ⟨s.data.dmem, ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩, rfl⟩

/-- With `W = 0` the window is empty and the only clobber is the identity. -/
theorem clobber_zero {s t : MachineState} (h : Clobber 0 s t) : t = s := by
  obtain ⟨m, ⟨-, hm⟩, rfl⟩ := h
  have : m = s.data.dmem :=
    Std.ExtHashMap.ext_getElem? fun a => hm a fun ⟨h1, h2⟩ => by omega
  subst this
  rfl

/-- A larger window contains a smaller one. -/
theorem inSigWindow_mono {W W' : Nat} (h : W ≤ W') {r a : BitVec 64} (hw : InSigWindow W r a) :
    InSigWindow W' r a :=
  ⟨hw.1, Nat.le_trans hw.2 h⟩

/-- A clobber for a smaller window is a clobber for a larger one. -/
theorem clobber_mono {W W' : Nat} (h : W ≤ W') {s t : MachineState} (hc : Clobber W s t) :
    Clobber W' s t := by
  obtain ⟨m, ⟨hd, hm⟩, rfl⟩ := hc
  exact ⟨m, ⟨hd, fun a ha => hm a fun hw => ha (inSigWindow_mono h hw)⟩, rfl⟩

/-- `PostH` for a larger window implies it for a smaller one. -/
theorem postH_mono {W W' : Nat} (h : W ≤ W') {post : MachineState → Prop} {s : MachineState}
    (hp : PostH W' post s) : PostH W post s :=
  fun t ht => hp t (clobber_mono h ht)

/-- `PostH W post` implies `post`. -/
theorem post_of_postH {W : Nat} {post : MachineState → Prop} {s : MachineState}
    (h : PostH W post s) : post s :=
  h s (clobber_refl W s)

/-- Overwriting one mapped window byte is a clobber. -/
theorem clobber_insert (W : Nat) (s : MachineState) (a : BitVec 64) (v : UInt8)
    (ha : a ∈ s.data.dmem) (hw : InSigWindow W (s.data.regs.get64 .rsp) a) :
    Clobber W s (withMem s (s.data.dmem.insert a v)) := by
  refine ⟨_, ⟨fun b => ?_, fun b hb => ?_⟩, rfl⟩
  · rw [Std.ExtHashMap.mem_insert, beq_iff_eq]
    exact ⟨fun h => h.elim (fun e => e ▸ ha) id, Or.inr⟩
  · have : a ≠ b := by rintro rfl; exact hb hw
    simp [Std.ExtHashMap.getElem?_insert, this]

/-- The environment that changes nothing is admissible, for every window size. -/
theorem envOK_id [SailChoice] (W : Nat) (dom : DataMem) : EnvOK W dom (fun _ σ => σ) :=
  fun _ σ => ⟨σ.mem, rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

open Classical in
/-- An environment that clobbers: it writes 0xFF at every clobberable key, at every boundary. -/
noncomputable def envFF [SailChoice] (W : Nat) (dom : DataMem) : Nat → XState → XState :=
  fun _ σ => { σ with mem := σ.mem.map fun k v => if SigKey W dom σ k then 0xFF else v }

/-- `envFF` is admissible. -/
theorem envFF_ok [SailChoice] (W : Nat) (dom : DataMem) : EnvOK W dom (envFF W dom) := by
  intro j σ
  refine ⟨_, rfl, fun k => Std.ExtHashMap.mem_map, fun k hk => ?_⟩
  rw [Std.ExtHashMap.getElem?_map]
  cases σ.mem[k]? <;> simp [hk]

/-- `envFF` writes 0xFF at every mapped clobberable key: it is not the identity. -/
theorem envFF_at [SailChoice] (W : Nat) (dom : DataMem) (j : Nat) (σ : XState) (k : Nat)
    (hk : SigKey W dom σ k) (hm : k ∈ σ.mem) : (envFF W dom j σ).mem[k]? = some 0xFF := by
  show (σ.mem.map _)[k]? = _
  rw [Std.ExtHashMap.getElem?_map]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm)
  simp [hv, hk]

/-- Kraken's step cannot be stuck towards a `Reach`-successor. -/
theorem not_reach_of_stuck [Host] {t : MachineState} (h : ¬ step1 Host.exe Host.gotSlot t (fun _ => True))
    (s' : MachineState) : ¬ Reach t s' :=
  fun hr => h hr.1

section HostSection
variable [Host]

/-- `step1H` implies `step1C` (the identity is a clobber). -/
theorem step1C_of_step1H {W : Nat} {s : MachineState} {Q : MachineState → Prop}
    (h : step1H W s Q) : step1C s Q :=
  h s (clobber_refl W s)

/-- For `W = 0`, `step1H` is `step1C`. -/
theorem step1H_zero_iff {s : MachineState} {Q : MachineState → Prop} :
    step1H 0 s Q ↔ step1C s Q :=
  ⟨step1C_of_step1H, fun h _ ht => clobber_zero ht ▸ h⟩

/-- A proof under signals is a proof without them. -/
theorem eventually_step1C_of_step1H {W : Nat} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1H W) (PostH W post) s) : Eventually step1C post s := by
  induction h with
  | done s hp => exact .done s (post_of_postH hp)
  | step s mid hs _ ih => exact .step s mid (step1C_of_step1H hs) ih

/-- `step1H` for a larger window implies it for a smaller one. -/
theorem step1H_mono {W W' : Nat} (h : W ≤ W') {s : MachineState} {Q : MachineState → Prop}
    (hs : step1H W' s Q) : step1H W s Q :=
  fun t ht => hs t (clobber_mono h ht)

/-- A Kraken proof for window `W'` covers every smaller signal frame. -/
theorem eventually_step1H_mono {W W' : Nat} (h : W ≤ W') {post : MachineState → Prop}
    {s : MachineState} (hev : Eventually (step1H W') (PostH W' post) s) :
    Eventually (step1H W) (PostH W post) s := by
  induction hev with
  | done s hp => exact .done s (postH_mono h hp)
  | step s mid hs _ ih => exact .step s mid (step1H_mono h hs) ih

/-- For `W = 0`, `Eventually step1C` gives the hypothesis of `RefinementSigFor`. -/
theorem eventually_step1H_zero {post : MachineState → Prop} {s : MachineState}
    (h : Eventually step1C post s) : Eventually (step1H 0) (PostH 0 post) s := by
  induction h with
  | done s hp => exact .done s fun t ht => clobber_zero ht ▸ hp
  | step s mid hs _ ih => exact .step s mid (step1H_zero_iff.mpr hs) ih

end HostSection

/-! ## Proof helpers -/

section Helpers

/-- Every successor on which `Q` holds is reachable. -/
private theorem Effects.all_reach_aux {Q : MachineState → Prop} :
    ∀ e : Effects, e.All Q → e.All (fun x => Q x ∧ ¬ e.All (· ≠ x))
  | .done _, h => ⟨h, fun h' => h' rfl⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | @Effects.undefined _ _ k, h => fun v =>
      Effects.all_imp (fun _ hx => ⟨hx.1, fun h' => hx.2 (h' v)⟩) (k v)
        (Effects.all_reach_aux (k v) (h v))
  | .require_read_access _ k, h => Effects.all_reach_aux (k ()) h
  | .require_write_access _ k, h => Effects.all_reach_aux (k ()) h
  | .require_exec_access _ k, h => Effects.all_reach_aux (k ()) h

private theorem step1C_reach_aux [Host] {t : MachineState} {Q : MachineState → Prop}
    (h : step1C t Q) : step1C t (fun x => Q x ∧ Reach t x) :=
  Effects.all_imp (fun _ hx => ⟨⟨hx.1.1, Effects.all_imp (fun _ _ => trivial) _ h, hx.2⟩, hx.1.2⟩)
    _ (Effects.all_reach_aux _ h)

end Helpers

/-! ## Load-bearing: a model clobber is mirrored by a Kraken clobber -/

section Mirror

private theorem mem_canon_aux {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)}
    (h : MemAgree m xm) {a : BitVec 64} (ha : a ∈ m) :
    Canonical a ∧ xm[memKey a]? = some (m[a]'ha).toBitVec :=
  h a _ (Std.ExtHashMap.getElem?_eq_some_getElem ha)

private theorem codeByte_canonical_aux [Host] {E : Encoder} {hints : Nat → E.Hint}
    (he : Encodable E hints) {k j : Nat} (h : j < (codeBytes E hints k).length) :
    Canonical (byteAddr k j) := by
  unfold codeBytes at h
  split at h
  · rename_i i hk
    obtain ⟨bs, hbs, hlen⟩ := he.1 k i hk
    rw [hbs, Option.getD_some, hlen] at h
    exact he.2 k i hk j (Nat.le_of_lt h)
  · simp at h

variable [SailChoice]

/-- A model clobber of an `R`-related state is mirrored by a Kraken clobber: the result is
`R`-related to it, and the model change is within `Frame`. -/
theorem mirror_clobber [Host] {E : Encoder} {hints : Nat → E.Hint} {W : Nat}
    {s : MachineState} {σ τ : XState} (he : Encodable E hints) (hR : R E hints s σ)
    (hc : XClobber W s.data.dmem σ τ) :
    ∃ t, Clobber W s t ∧ R E hints t τ ∧ Frame s σ τ := by
  obtain ⟨xm, rfl, hdom, hxm⟩ := hc
  have hrsp : gprGet? σ.regs .rsp = some (rspOf s.data) := hR.regs.1 .rsp
  -- the key of a canonical address that is not a clobberable dmem address is kept
  have keep : ∀ a, Canonical a → (∀ b ∈ s.data.dmem, InSigWindow W (rspOf s.data) b → b ≠ a) →
      xm[memKey a]? = σ.mem[memKey a]? := by
    intro a hca hn
    refine hxm _ fun ⟨b, hb, r, hr, hbw, hk⟩ => ?_
    rw [hrsp] at hr
    cases hr
    exact hn b hb hbw (memKey_inj (mem_canon_aux hR.dmem hb).1 hca hk.symm)
  let f : BitVec 64 → UInt8 → UInt8 := fun a v => ((xm[memKey a]?).map UInt8.ofBitVec).getD v
  let mm := s.data.dmem.map f
  have hmm : ∀ a, mm[a]? = (s.data.dmem[a]?).map (f a) := fun a => Std.ExtHashMap.getElem?_map
  refine ⟨withMem s mm, ⟨mm, ⟨fun a => Std.ExtHashMap.mem_map, fun a hw => ?_⟩, rfl⟩, ?_, ?_⟩
  · rw [hmm]
    cases hv : s.data.dmem[a]? with
    | none => rfl
    | some v =>
      have ha : a ∈ s.data.dmem := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hv])
      have h1 := hR.dmem a v hv
      have h2 := keep a h1.1 fun b _ hbw hba => hw (hba ▸ hbw)
      simp only [Option.map_some, f, h2, h1.2, Option.getD_some, UInt8.ofBitVec_toBitVec]
  · refine ⟨hR.regs, hR.flags, hR.pc, fun a w h => ?_, fun k j h => ?_, fun k j h hin => ?_,
      hR.mode⟩
    · change mm[a]? = some w at h
      rw [hmm] at h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hca, hx⟩ := hR.dmem a v hv
      have : memKey a ∈ xm := (hdom _).mpr (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hx]))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp this)
      exact ⟨hca, by show xm[memKey a]? = _; simp [f, hb]⟩
    · have hca := codeByte_canonical_aux he h
      show xm[memKey (byteAddr k j)]? = _
      rw [keep _ hca fun b hb _ hba => hR.disj k j h (hba ▸ hb)]
      exact hR.code k j h
    · exact hR.disj k j h (Std.ExtHashMap.mem_map.mp hin)
  · obtain ⟨fl, hf, -⟩ := hR.flags
    refine ⟨fun k hk => hxm k fun ⟨a, ha, _, _, _, hka⟩ => hk a ha hka, fun _ _ => rfl,
      fl, fl, hf, hf, rfl⟩

end Mirror

/-! ## The refinement under signals from `step_sim` -/

/-- `RefinementSigFor` follows from `step_sim`, for every window size, encoder and instruction
set. -/
theorem refinementSig_of_stepSim (W : Nat) (E : Encoder) (S : Instr → Prop) (h : StepSimFor E S) :
    RefinementSigFor W E S := by
  intro instH instC hints s σ post env hp he hR henv hev
  suffices key : ∀ j σ, R E hints s σ → EnvOK W s.data.dmem env →
      ∃ s' σ', SigRun E hints W env post j s σ s' σ' ∧ post s' ∧ Frame s σ σ' ∧ SameDom s s' from
    key 0 σ hR henv
  clear hR henv
  induction hev with
  | done s hpost =>
    intro j σ hR henv
    obtain ⟨t, hct, hRt, hF⟩ := mirror_clobber he hR (henv j σ)
    exact ⟨t, _, .done hct hRt (hpost t hct), hpost t hct, hF, hct.sameDom⟩
  | step s mid hstep _ ih =>
    intro j σ hR henv
    obtain ⟨t, hct, hRt, hF⟩ := mirror_clobber he hR (henv j σ)
    have hdt : SameDom s t := hct.sameDom
    obtain ⟨n, σ₁, s₁, hrun, ⟨hmid, hreach⟩, hR₁, hF₁, hD₁⟩ :=
      h hints t (env j σ) _ hp he hRt (step1C_reach_aux (hstep t hct))
    have hd₁ : SameDom s s₁ := sameDom_trans hdt hD₁
    have henv₁ : EnvOK W s₁.data.dmem env := fun j' σ' => by
      obtain ⟨xm, e, hk, hxm⟩ := henv j' σ'
      refine ⟨xm, e, hk, fun k hk' => hxm k fun ⟨a, ha, r⟩ => hk' ⟨a, (hd₁ a).mpr ha, r⟩⟩
    obtain ⟨sf, σf, hrun', hpost, hFf, hDf⟩ := ih s₁ hmid (j + 1) σ₁ hR₁ henv₁
    exact ⟨sf, σf, .step n hct hRt hreach hrun hR₁ hrun', hpost,
      frame_trans (frame_trans hF hF₁ hdt) hFf hd₁, sameDom_trans hd₁ hDf⟩

private theorem sigRun_id_aux [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint}
    {W : Nat} {post : MachineState → Prop} {j : Nat} {s sf : MachineState} {σ σf : XState}
    (h : SigRun E hints W (fun _ σ => σ) post j s σ sf σf) :
    ∃ n, runN n σ = some σf ∧ R E hints sf σf := by
  induction h with
  | done _ hR _ => exact ⟨0, rfl, hR⟩
  | step n _ _ _ hrun _ _ ih =>
    obtain ⟨n', hn', hR'⟩ := ih
    exact ⟨n + n', runN_trans hrun hn', hR'⟩

/-- The final states of a run are `R`-related and satisfy `post`. -/
theorem sigRun_final [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {W : Nat}
    {env : Nat → XState → XState} {post : MachineState → Prop} {j : Nat}
    {s sf : MachineState} {σ σf : XState}
    (h : SigRun E hints W env post j s σ sf σf) : R E hints sf σf ∧ post sf := by
  induction h with
  | done _ hR hp => exact ⟨hR, hp⟩
  | step _ _ _ _ _ _ _ ih => exact ih

/-- For every `W`, the signal statement gives the conclusion of `RefinementFor` from the
stronger hypothesis `Eventually (step1H W) (PostH W post)` (run it with the identity
environment). -/
theorem refinement_of_refinementSig {W : Nat} {E : Encoder} {S : Instr → Prop}
    (h : RefinementSigFor W E S) [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState)
    (σ : XState) (post : MachineState → Prop) (hp : ProgIn S Host.prog)
    (he : Encodable E hints) (hR : R E hints s σ)
    (hev : Eventually (step1H W) (PostH W post) s) :
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  obtain ⟨s', σ', hrun, hpost, hF, hD⟩ :=
    h hints s σ post (fun _ σ => σ) hp he hR (envOK_id W _) hev
  obtain ⟨n, hn, hR'⟩ := sigRun_id_aux hrun
  exact ⟨n, σ', s', hn, hpost, hR', hF, hD⟩

/-- For `W = 0` the signal statement implies the original one. -/
theorem refinementFor_of_refinementSig_zero (E : Encoder) (S : Instr → Prop)
    (h : RefinementSigFor 0 E S) : RefinementFor E S := by
  intro instH instC hints s σ post hp he hR hev
  exact refinement_of_refinementSig h hints s σ post hp he hR (eventually_step1H_zero hev)

end KrakenRefinement
