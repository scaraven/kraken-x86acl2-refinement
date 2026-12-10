import KrakenRefinement.Manual.WitnessEvex
import KrakenRefinement.Model.XsavePin

/-!
# Round 4 stage S: an EVEX instruction has an `xstepM` step under the pin and none under the
round-3 pin

`xstepM_evex_pin`: on a `UserMode64` state at an EVEX `S_D` instruction (an `EvexSpec`), `xstepM`
steps, and on the same state with the round-3 `ctrs` (CR4.OSXSAVE = 0, XCR0 = 0,
`XsavePin.withCtrs σ ctrsR3`) it has no step: the model still fails (it implements no EVEX
instruction) and the manual handler raises #UD. `headline_extM_e_old_pin` instantiates it at the
start state of the EVEX witness (`vmovdqu32 %xmm2, %xmm17`, `62 E1 7E 08 6F CA`), so the #UD
check of `faultM` is reachable and not only stated for a hypothetical state.

The round-3 state does not satisfy `UserMode64`, so the fetch lemmas are restated here over
`FetchPins`, the registers the fetch and the EVEX prefix scan read; `ctrs` is not among them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.XsavePin
open KrakenRefinement.Sim KrakenRefinement.Ext

namespace KrakenRefinement.Manual.OldPin

variable [SailChoice]

/-- The registers the model's fetch and prefix scan read, pinned as `UserMode64` pins them. -/
structure FetchPins (σ : XState) : Prop where
  ms_reg : σ.regs.get? .ms_reg = some false
  fault_reg : σ.regs.get? .fault_reg = some false
  app_view : σ.regs.get? .app_view = some true
  inhibit : σ.regs.get? .inhibit_interrupts_one_instruction = some false
  seg_hidden_attrs : σ.regs.get? .seg_hidden_attrs = some #v[0, csAttr, 0, 0, 0, 0]
  msrs : ∃ m : Vector (BitVec 64) 7, σ.regs.get? .msrs = some m ∧ m[0] = 0xD01

theorem FetchPins.of_userMode {σ : XState} (h : UserMode64 σ) : FetchPins σ :=
  ⟨h.ms_reg, h.fault_reg, h.app_view, h.inhibit, h.seg_hidden_attrs, h.2.1⟩

theorem FetchPins.withCtrs {σ : XState} (h : FetchPins σ) (c : Vector (BitVec 64) 17) :
    FetchPins (withCtrs σ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all [XsavePin.withCtrs, get?_insert_ne]

/-! ## Proof helpers: the fetch lemmas of `Model/Fetch.lean` and `EvexDispatch.lean` over
`FetchPins` -/

private theorem x86_operation_mode_run' {σ : XState} (h : FetchPins σ) :
    (x86_operation_mode ()).run σ = .ok .Mode_64bit σ := by
  have hA := h.seg_hidden_attrs
  obtain ⟨m, hm, hm0⟩ := h.msrs
  simp only [x86_operation_mode, n64_bit_modep, read_msr, run_bind, run_pure, readReg_run hm,
    readReg_run hA]
  simp +decide [hm0, csAttr_eq]

private theorem rme08_fetch_run' {σ : XState} (h : FetchPins σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (x : BitVec 64) {b : BitVec 8}
    (hb : σ.mem[memKey x]? = some b) :
    (rme08 .Mode_64bit (Sail.BitVec.signExtend (x.setWidth 48) 64) 1 ":X").run σ = .ok b σ := by
  have hrb : (rb 1 (x.setWidth 48) ":X").run σ = .ok b σ := by
    have := rb_run (σ := σ) 1 (x.setWidth 48) ":X" (fun _ => b) h.app_view hrip
      (fun k hk => by have := toInt_bv48_range (x.setWidth 48); omega)
      (fun k hk => by
        obtain rfl : k = 0 := (by omega)
        rw [byteKey_setWidth]; exact (BitVec.add_zero x).symm ▸ hb)
    rwa [rbAcc_one] at this
  simp only [rme08, ea_to_la, rml08, run_bind, run_pure, in_64bit_mode,
      readReg_run h.seg_hidden_attrs]
  have hse : (Sail.BitVec.signExtend (x.setWidth 48) 64).toInt = (x.setWidth 48).toInt :=
    BitVec.toInt_signExtend_of_le (by omega)
  have htr : Sail.BitVec.truncate
      (Sail.BitVec.signExtend (x.setWidth 48) 64) 48 = x.setWidth 48 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi]
    omega
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_pure, Nat.reduceBEq,
    Bool.or_false, run_bind,
    canonical_address_p_run, hse, decide_eq_true (toInt_bv48_range _), Bool.not_true, htr, hrb]

private theorem get_prefixes_opcode_run' {σ : XState} (h : FetchPins σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} {b : BitVec 8}
    (hb : σ.mem[memKey x]? = some b) (hcode : get_one_byte_prefix_array_code b = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt b) (-4)) 4 == 4#4) = false)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      .ok (_update_prefixes_num (_update_prefixes_nxt pf b) (bits_of_int (15 - (cnt : Int)) 4),
          rex) σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run' h hrip x hb,
    hcode, in_64bit_mode, Bool.true_and, hnrex]
  rfl

private theorem pre_62_run' {σ : XState} (h : FetchPins σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hb0 : σ.mem[memKey pc]? = some 0x62#8) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf 0x62#8 0#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_opcode_run' h hrip hb0 (by decide) (by decide) _ (by decide) _
    (by decide)]
  rfl

private theorem xstep_none_evex' {σ : XState} (h : FetchPins σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0x62#8) {b1 : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some b1) : xstep σ = none := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hf : (x86_fetch_decode_execute ()).run σ =
      (evex_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 2).setWidth 48) (pfOf 0x62#8 0#4) 0#8
        (_update_evex_prefixes_byte1 (_update_evex_prefixes_byte0 (Mk_evex_prefixes 0#32) 0x62#8)
          b1)).run σ := by
    have hms : (ms ()).run σ = .ok false σ := readReg_run h.ms_reg
    have hfa : (fault ()).run σ = .ok false σ := readReg_run h.fault_reg
    simp only [x86_fetch_decode_execute, run_bind, hms, hfa, readReg_run h.app_view,
      readReg_run h.inhibit, x86_operation_mode_run' h, read_iptr, read_rip_run hrip,
      in_64bit_mode, Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, pre_62_run' h hrip hb0,
      Mk_prefixes, pfOf_num, pfOf_nxt]
    rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 0) : Int) = ((0 + 1 : Nat) : Int) by decide,
      bits_of_int_natCast, add_to_iptr_run σ (0 + 1) hc0 (by omega) (hc (0 + 1) (by omega))]
    simp only [run_bind, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      run_pure, rme08_fetch_run' h hrip _ hb1, Bool.true_and, Bool.true_or, Bool.false_and,
      add_to_iptr_off σ pc (0 + 1) 1 (hc (0 + 1) (by omega)) (by decide) (hc (0 + 2) (by omega))]
    cases (evex_decode_and_execute .Mode_64bit (pc.setWidth 48)
      ((pc + BitVec.ofNat 64 2).setWidth 48) (pfOf 0x62#8 0#4) 0#8
      (_update_evex_prefixes_byte1 (_update_evex_prefixes_byte0 (Mk_evex_prefixes 0#32) 0x62#8)
        b1)).run σ <;> rfl
  obtain ⟨e, σ', he⟩ := evex_decode_err _ _ _ _ _ _ σ
  exact xstep_none_of_error (hf.trans he)

omit [SailChoice] in
/-- `decodeM` decodes bytes starting with `62` as an EVEX form. -/
private theorem decodeM_62_enc {b : Nat → Option (BitVec 8)} (h0 : b 0 = some 0x62#8) {d : MDec}
    (h : decodeM b = some d) : d.enc = .evex := by
  simp only [decodeM, h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    show ((0x62#8 : BitVec 8) = 0x66) = False by decide] at h
  unfold decodeEvex at h
  cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;> cases h4 : b 4 <;> cases h5 : b 5 <;>
    simp only [h0, h1, h2, h3, h4, h5, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      guard] at h <;> try contradiction
  all_goals (repeat' split at h)
  all_goals (try contradiction)
  all_goals simp only [Option.pure_def, Option.bind_some, Option.some.injEq,
    Option.bind_eq_some_iff] at h
  all_goals (try obtain ⟨_, -, h⟩ := h)
  all_goals (try subst h)
  all_goals rfl

/-! ## The step under both pins -/

/-- On a `UserMode64` state at the bytes `bs` of an EVEX `S_D` form, `xstepM` steps; on the same
state with the round-3 `ctrs` (CR4.OSXSAVE = 0, XCR0 = 0) it has no step (#UD). -/
theorem xstepM_evex_pin {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) {bs : List UInt8} {r : RegMm} {v : RegZmms → BitVec 512}
    (hspec : EvexSpec bs r v)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    (∃ σ', xstepM σ = some σ') ∧ xstepM (withCtrs σ ctrsR3) = none := by
  obtain ⟨d, hdl, hl2, hl15, hb0, hdec, hop, -⟩ := hspec
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb0
  have h62 : σ.mem[memKey pc]? = some 0x62#8 := by
    simpa [hb0] using hbytes 0 (by omega)
  have hcb := codeByteM_eq hbytes hcan
  have hd : decodeM (codeByteM σ pc) = some d := hdec _ hcb
  have he : d.enc ≠ .legacy := by
    rw [decodeM_62_enc (by simpa [hb0] using hcb 0 (by omega)) hd]; decide
  have hc2 : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k) := fun k hk => hcan k (by omega)
  have hcl : Canonical (pc + BitVec.ofNat 64 d.len) := by rw [hdl]; exact hcan _ (Nat.le_refl _)
  refine ⟨?_, ?_⟩
  · -- under the pin: the model fails, the manual semantics steps
    have hx := xstep_none_evex' (.of_userMode hU) hrip hc2 h62 (hbytes 1 (by omega))
    have hi := interceptM_eq hU hrip hd (by omega) hcl
    exact ⟨_, xstepM_manual hx hi (execM_run_vec hU hz pc d hop)⟩
  · -- under the round-3 pin: the model still fails, and the manual handler raises #UD
    have hF := (FetchPins.of_userMode hU).withCtrs ctrsR3
    have hrip' : (withCtrs σ ctrsR3).regs.get? .rip = some pc := by
      simpa [XsavePin.withCtrs, get?_insert_ne] using hrip
    have hx := xstep_none_evex' hF hrip' hc2 h62 (hbytes 1 (by omega))
    have hm : mode64 (withCtrs σ ctrsR3) = true := by simp [mode64, x86_operation_mode_run' hF]
    have hi : interceptM (withCtrs σ ctrsR3) = some (pc, d) := by
      simp [interceptM, hF.app_view, hrip', hm, show codeByteM (withCtrs σ ctrsR3) pc =
        codeByteM σ pc from rfl, hd, show d.len ≤ 15 by omega, hcl]
    exact xstepM_osxsave0 (get?_withCtrs σ ctrsR3) (by decide) hx hi he

/-- The EVEX witness's start state (`R`-related to `startE`, at `vmovdqu32 %xmm2, %xmm17`) has an
`xstepM` step; with the round-3 `ctrs` (CR4.OSXSAVE = 0, XCR0 = 0) it has none. -/
theorem headline_extM_e_old_pin (hne : Nonempty SailChoice.src.α) :
    letI := eHost
    ∃ σ, R Enc.encX (fun _ => Programs.hintX0) startE σ ∧ (∃ σ', xstepM σ = some σ') ∧
      xstepM (withCtrs σ ctrsR3) = none := by
  letI := eHost
  obtain ⟨σ, hR⟩ := startE_R hne
  obtain ⟨bs, hbs, -, hbytes, hcan⟩ := fetch (k := 0)
    (i := .avx .W64 .W128 (.vmovdqu32 (.avx (.xmm .mm17)) (.avx (.xmm .mm2)))) rfl rfl
    e_encodableX hR
  exact ⟨σ, hR, xstepM_evex_pin hR.mode hR.pc.1 hR.regs.2
    (spec_vmov AvxReg.xmm 0 (by decide) rfl (fun _ => rfl) true _ _ _ _ _ bs hbs) hbytes hcan⟩

end KrakenRefinement.Manual.OldPin
