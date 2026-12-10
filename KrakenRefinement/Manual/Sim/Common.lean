import KrakenRefinement.Manual.Statement
import KrakenRefinement.Sim.Forms.Sse.Post
import KrakenRefinement.Model.Mode

/-!
# Stage U2: shared steps of the per-form simulations over `xstepM`

A form with manual semantics is simulated in three parts, each a lemma here:
* the model fails on the form's bytes (`xstep_none_of_error`, `run_model_error`): its dispatcher
  reaches `x86_model_error` (after an exception check whose outcome does not matter);
* `interceptM` decodes the bytes (`interceptM_eq`, from the fetched bytes by `codeByteM_eq`);
* the manual handler `execM` runs on the `R`-related state (`execM_run_vec`): under
  `UserMode64` no fault is raised (`faultM_user`; with CR4.OSXSAVE = 0 a VEX/EVEX form faults,
  `faultM_osxsave0`, `execM_osxsave0`, `xstepM_osxsave0`), the vector register file is replaced by
  `vecResult` and `rip` advanced.
`xstepM_manual` combines them; `sim_zmm_ripM` is `sim_zmm_rip` (`Sim/Forms/Sse/Post.lean`) for
`runNM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Manual

/-- The model's feature test passes for every feature list (`feature_flag_fn` is constant 1). -/
theorem feature_flags_fn_eq (l : List String) : feature_flags_fn l = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [feature_flags_fn, feature_flag_fn, ih]

/-- Under `UserMode64` (CR0 = `0x80050033`, CR4 = `0x40620`, XCR0 = `0x2E7`) no intercepted form
faults. -/
theorem faultM_user (d : MDec) : faultM d 0x8005_0033#64 0x4_0620#64 0x2E7#64 = false := by
  cases d with | mk op enc => cases enc <;> simp [faultM, xcr0Need, feature_flags_fn_eq]

/-- `faultM_user` on the entries of the pinned `ctrs` literal, as `readReg_run` leaves them. -/
theorem faultM_user_ctrs (d : MDec) :
    faultM d (#v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7] :
      Vector (BitVec 64) 17)[0] (#v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0x2E7] : Vector (BitVec 64) 17)[4] (#v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0x2E7] : Vector (BitVec 64) 17)[16] = false := faultM_user d

/-- The pinned state enables what the SDM's VEX/EVEX #UD checks require (issue I-131, closed):
CR4.OSXSAVE = 1, XCR0 has bits 7:5 and 2:0, and `faultM` raises nothing there. -/
theorem pinned_xsave_enabled :
    (userInitVal .ctrs)[4].getLsbD 18 = true ∧ (userInitVal .ctrs)[16] &&& 0xE7 = 0xE7 ∧
      ∀ d : MDec, faultM d (userInitVal .ctrs)[0] (userInitVal .ctrs)[4] (userInitVal .ctrs)[16]
        = false :=
  ⟨by decide, by decide, faultM_user⟩

/-- Non-vacuity of the check: with CR4.OSXSAVE = 0 every VEX or EVEX form faults. -/
theorem faultM_osxsave0 (d : MDec) (cr0 cr4 xcr0 : BitVec 64) (he : d.enc ≠ .legacy)
    (h18 : cr4.getLsbD 18 = false) : faultM d cr0 cr4 xcr0 = true := by
  have : (d.enc != .legacy) = true := by simpa using he
  simp only [faultM, this, h18, Bool.not_false, Bool.true_or, Bool.or_true, Bool.true_and]

/-- Non-vacuity of the check: if XCR0 lacks a state component the form needs, it faults. -/
theorem faultM_xcr0 (d : MDec) (cr0 cr4 xcr0 : BitVec 64) (he : d.enc ≠ .legacy)
    (hx : xcr0 &&& xcr0Need d ≠ xcr0Need d) : faultM d cr0 cr4 xcr0 = true := by
  have : (d.enc != .legacy) = true := by simpa using he
  simp [faultM, this, hx]

/-- The manual semantics under the round-3 pin (CR4 = `0x620`, XCR0 = 0): the legacy SSE forms
still run, every VEX/EVEX form now faults. Under the current pin none faults (`faultM_user`). -/
theorem faultM_old_pin (d : MDec) :
    faultM d 0x8005_0033#64 0x620#64 0#64 = (d.enc != .legacy) := by
  cases d with | mk op enc => cases enc <;> simp [faultM, xcr0Need, feature_flags_fn_eq]

/-- `vmovdqu32 %zmm1, %zmm0` (`62 F1 7E 48 6F C1`) as `decodeM` decodes it. -/
def vmovdqu32Z : MDec :=
  { op := .vmovdqu32 false, enc := .evex, KL := 16, reg := 0, rm := 1, vvvv := 0, imm := 0,
    len := 6 }

/-- A concrete instance: `vmovdqu32 %zmm1, %zmm0` is intercepted as an EVEX form; it faults under
the round-3 pin (CR4.OSXSAVE = 0, XCR0 = 0) and with XCR0 lacking the ZMM state (`0x7`), and not
under the pinned state. -/
theorem vmovdqu32_xsave_faults :
    decodeM (fun j => ([0x62, 0xF1, 0x7E, 0x48, 0x6F, 0xC1] : List (BitVec 8))[j]?) =
      some vmovdqu32Z ∧
    faultM vmovdqu32Z 0x8005_0033 0x620 0 = true ∧
    faultM vmovdqu32Z 0x8005_0033 0x4_0620 0x7 = true ∧
    faultM vmovdqu32Z 0x8005_0033 0x4_0620 0x2E7 = false := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [vmovdqu32Z, faultM, xcr0Need, feature_flags_fn_eq]

variable [SailChoice]

/-- A model run ending in an error is a failed step. -/
theorem xstep_none_of_error {σ : XState} {e : Sail.Error exception} {σ' : XState}
    (h : (x86_fetch_decode_execute ()).run σ = .error e σ') : xstep σ = none := by
  simp [xstep, h]

/-- An action followed by `x86_model_error` fails, whatever the action does. -/
theorem run_model_error (m : SailM Unit) (msg : String) (σ : XState) :
    ∃ e σ', (m >>= fun _ => (x86_model_error msg : SailM Unit)).run σ = .error e σ' := by
  rw [run_bind]
  cases m.run σ with
  | ok a s => exact ⟨_, _, rfl⟩
  | error e s => exact ⟨_, _, rfl⟩

/-- The instruction bytes `interceptM` reads are the fetched bytes. -/
theorem codeByteM_eq {σ : XState} {pc : BitVec 64} {bs : List UInt8}
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∀ j (hj : j < bs.length), codeByteM σ pc j = some (bs[j]).toBitVec := fun j hj => by
  simp [codeByteM, hc j (by omega), hb j hj]

/-- `interceptM` under `UserMode64`. -/
theorem interceptM_eq {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {d : MDec} (hd : decodeM (codeByteM σ pc) = some d)
    (hl : d.len ≤ 15) (hc : Canonical (pc + BitVec.ofNat 64 d.len)) :
    interceptM σ = some (pc, d) := by
  have hm : mode64 σ = true := by simp [mode64, x86_operation_mode_run hU]
  simp [interceptM, hU.app_view, hrip, hm, hd, hl, hc]

/-- `execM` of a vector-register form (not a general-register move) under `UserMode64`. -/
theorem execM_run_vec {σ : XState} (hU : UserMode64 σ) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (pc : BitVec 64) (d : MDec)
    (hop : ∀ w, d.op ≠ .vmovToXmm w ∧ d.op ≠ .vmovFromXmm w) :
    (execM pc d).run σ = .ok () { σ with
      regs := ((σ.regs.insert .zmms (vecResult d Z)).insert .rip (pc + BitVec.ofNat 64 d.len)) } := by
  simp only [execM, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte]
  split
  · next w h => exact absurd h (hop w).1
  · next w h => exact absurd h (hop w).2
  · simp only [run_bind, readReg_run hz, writeReg_run]

/-- The manual step, when the model fails on an intercepted instruction. -/
theorem xstepM_manual {σ σ' : XState} {pc : BitVec 64} {d : MDec} (hx : xstep σ = none)
    (hi : interceptM σ = some (pc, d)) (he : (execM pc d).run σ = .ok () σ') :
    xstepM σ = some σ' := by
  simp [xstepM_of_xstep_none hx, manualStep, hi, he]

/-- With CR4.OSXSAVE = 0, `execM` of a VEX or EVEX form fails (#UD), whatever else the state
holds. -/
theorem execM_osxsave0 {σ : XState} {c : Vector (BitVec 64) 17}
    (hc : σ.regs.get? .ctrs = some c) (h18 : c[4].getLsbD 18 = false) (pc : BitVec 64)
    {d : MDec} (he : d.enc ≠ .legacy) : ∃ e σ', (execM pc d).run σ = .error e σ' := by
  have hf : faultM d c[0] c[4] c[16] = true := faultM_osxsave0 d _ _ _ he h18
  simp only [execM, run_bind, readReg_run hc, hf, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/-- With CR4.OSXSAVE = 0, an intercepted VEX or EVEX instruction on which the model fails has
no `xstepM` step (the manual handler raises #UD). -/
theorem xstepM_osxsave0 {σ : XState} {c : Vector (BitVec 64) 17}
    (hc : σ.regs.get? .ctrs = some c) (h18 : c[4].getLsbD 18 = false) (hx : xstep σ = none)
    {pc : BitVec 64} {d : MDec} (hi : interceptM σ = some (pc, d)) (he : d.enc ≠ .legacy) :
    xstepM σ = none := by
  obtain ⟨e, σ', h⟩ := execM_osxsave0 hc h18 pc he
  simp [xstepM_of_xstep_none hx, manualStep, hi, h]

section Post
variable [Host] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

open KrakenRefinement.Sim in
/-- `sim_zmm_rip` for a step of `xstepM`. -/
theorem sim_zmm_ripM (hR : R E hints s σ) {pc : BitVec 64} {z : RegZmms}
    (hrun : xstepM σ = some { σ with regs := (σ.regs.insert .zmms (zmmVec z)).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = z)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  have hfl : ((σ.regs.insert .zmms (zmmVec z)).insert .rip pc).get? .rflags = some f := by
    rw [get?_insert_ne (by decide), get?_insert_ne (by decide), hf]
  have hfr : ∀ q, ¬ Tracked q → ((σ.regs.insert .zmms (zmmVec z)).insert .rip pc).get? q =
      σ.regs.get? q := fun q hq => by
    rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
      get?_insert_ne (ne_zmms_of_not_tracked hq).symm]
  refine ⟨1, _, _, runNM_one hrun, hQ, ?_, frame_of_regs rfl hfr hf hfl rfl,
    fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags hs hdf (by rw [hfl, hf])) ⟨?_, hcan⟩ hdmem
    rfl (UserMode64.of_regs hR.mode hfr hf hfl rfl)
  · refine ⟨fun q => ?_, ?_⟩
    · simp only [gprGet?_insert_rip, gprGet?_insert_zmms, hregs]; exact hR.regs.1 q
    · rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self, hz]
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]

end Post

end KrakenRefinement.Manual
