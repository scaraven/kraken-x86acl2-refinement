import KrakenRefinement.Manual.WitnessEvexMem

/-!
# Stage P3, pass 3: a run through the EVEX memory `vprord`/`vpsrld`/`vpternlogd` batch, carried to
the model with manual semantics

* `imProg`: `vpternlogd xmm1, xmm2, [rsi], 0x96` (three-way exclusive or; bits 511:128 of zmm1,
  set at the start, cleared), `vprord xmm17, [rsi], 8` (a destination above 15 in `EVEX.V̄'vvvv`,
  zmm17 all ones at the start) and `vpsrld xmm3, [rsi], 4`, then `ret`; `imImage_checkX` checks the
  encoder emits the bytes of GNU `as` for it (ModRM.mod = 00; before the `disp8*N` change, GNU
  `as`'s with `{disp32}`);
* `im_steps`: Kraken runs the three instructions from `startIM` (rsi = 0x600000, the sixteen data
  bytes `01 02 .. 10` there, the vector registers of `startL` with zmm17 all ones) to `imPost`,
  whose values are the ones this CPU (AMD EPYC 9254) computes for the same instructions and inputs
  (`test/hw/r4-P3/iw.c`, `iw.out`);
* `headline_extM_im_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

private abbrev rsi0 : AddrExpr := ⟨some (.reg .rsi), none, .int64 0⟩

/-- `vpternlogd xmm1, xmm2, [rsi], 0x96`, `vprord xmm17, [rsi], 8`, `vpsrld xmm3, [rsi], 4`,
`ret`. -/
def imProg : Program :=
  [.instr (.avx .W64 .W128 (.vpternlogd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.mem rsi0)
     (.int64 0x96))),
   .instr (.avx .W64 .W128 (.vprord (.avx (.xmm .mm17)) (.mem rsi0) (.int64 8))),
   .instr (.avx .W64 .W128 (.vpsrld (.avx (.xmm .mm3)) (.mem rsi0) (.int64 4))),
   .instr (.regular .W64 .W64 .ret)]

theorem imProg_classified : allInstrs extMB imProg = true := by decide +kernel

theorem imProg_progIn : ProgIn S_extM imProg :=
  progIn_of_all (fun _ => extMB_sound) imProg_classified

/-- The bytes of each directive of `imProg` (GNU `as` and LLVM MC, `objdump`). -/
def imBytes : List (List Nat) :=
  [[0x62, 0xF3, 0x6D, 0x08, 0x25, 0x0E, 0x96],
   [0x62, 0xF1, 0x75, 0x00, 0x72, 0x06, 0x08],
   [0x62, 0xF1, 0x65, 0x08, 0x72, 0x16, 0x04],
   [0xC3]]

/-- `imProg` at 0x401000, no GOT. -/
def imImage : Image := ⟨0x401000, imProg, imBytes, []⟩

theorem im_wf : imImage.WF := by decide +kernel

theorem imImage_checkX : imImage.checkX = true := by decide +kernel

/-- The `Host` of `imProg`. -/
@[instance_reducible] def imHost : Host := imImage.host im_wf

/-- The values the three instructions compute on this CPU (`test/hw/r4-P3/iw.out`). -/
def imPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm1 = 0xceb392d182a0d6c08b335cb3daeaba86#512 ∧
    s.data.zmms.get512 .mm17 = 0x0d100f0e090c0b0a0508070601040302#512 ∧
    s.data.zmms.get512 .mm3 = 0x0100f0e000c0b0a00080706000403020#512

/-- The vector registers after each step. -/
def imZmms1 : RegZmms :=
  emZmms0.set (.xmm .mm1) (krArith .tern .W128 emZmms0 .mm1 .mm2 memVal 0x96)
def imZmms2 : RegZmms :=
  imZmms1.set (.xmm .mm17) (krArith .prord .W128 imZmms1 .mm17 .mm17 memVal 8)
def imZmms3 : RegZmms :=
  imZmms2.set (.xmm .mm3) (krArith .psrld .W128 imZmms2 .mm3 .mm3 memVal 4)

theorem im_post :
    imZmms3.get512 .mm1 = 0xceb392d182a0d6c08b335cb3daeaba86#512 ∧
      imZmms3.get512 .mm17 = 0x0d100f0e090c0b0a0508070601040302#512 ∧
      imZmms3.get512 .mm3 = 0x0100f0e000c0b0a00080706000403020#512 := by
  decide +kernel

section
attribute [local instance] imHost

theorem im_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  imImage.encodableX im_wf imImage_checkX

theorem imHost_progIn : ProgIn S_extM Host.prog := imProg_progIn

private theorem im_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem im_canonical (k : Nat) (hk : k ≤ 3) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startIM : MachineState := ⟨{ regs := mRegs0, zmms := emZmms0, dmem := mem16 }, Host.addrOf 0⟩

theorem im_end : imImage.base + (imImage.exeProg.map (·.size)).sum = 0x401016 := by
  decide +kernel

/-- No code byte is in `mem16` (0x600000-0x60000f). -/
theorem im_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem16 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt im_wf im_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startIM`. -/
theorem startIM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startIM σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne im_encodableX (imImage.codeConsistentX im_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (im_canonical 0 (by omega)) (im_codeDisjoint _)

/-- After step `k`: vector registers `z`, the start's general registers and data memory, at
directive `k`. -/
private def AtIM (k : Nat) (z : RegZmms) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = mRegs0 ∧ s.data.dmem = mem16 ∧ s.pc = Host.addrOf k

private theorem im_addr (k : Nat) (hk : k ≤ 2) :
    AddrAny.krAddrAny mRegs0 rsi0 (Sse.rngOf k) = 0x600000#64 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- Kraken: the three instructions from `startIM` reach `imPost`. -/
theorem im_steps : Eventually step1C imPost startIM := by
  refine .step _ (AtIM 1 imZmms1) ?_ fun s ⟨hz1, hr1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl]
    refine (evexArith_instrEffect 0 .tern .W128 .mm1 .mm2 rsi0 (.int64 0x96) _ _).2 ?_
    rw [show startIM.data.regs = mRegs0 from rfl, im_addr 0 (by omega)]
    refine Sse.loadAvx_intro (fun h => by cases h) mem16_loadBytes ?_
    refine ⟨⟨?_, rfl, rfl, im_next 0 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes]
      rfl
    · rw [im_next 0 (by omega)]; exact im_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtIM 2 imZmms2) ?_ fun s ⟨hz2, hr2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1]
    refine (evexArith_instrEffect 1 .prord .W128 .mm17 .mm17 rsi0 (.int64 8) _ _).2 ?_
    rw [hr1, im_addr 1 (by omega)]
    refine Sse.loadAvx_intro (fun h => by cases h) (hm1 ▸ mem16_loadBytes) ?_
    refine ⟨⟨?_, hr1, hm1, im_next 1 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes, hz1]
      rfl
    · rw [im_next 1 (by omega)]; exact im_canonical 2 (by omega)
    · show Canonical (rspOf _)
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ imPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 2) rfl hp2]
  refine (evexArith_instrEffect 2 .psrld .W128 .mm3 .mm3 rsi0 (.int64 4) _ _).2 ?_
  rw [hr2, im_addr 2 (by omega)]
  refine Sse.loadAvx_intro (fun h => by cases h) (hm2 ▸ mem16_loadBytes) ?_
  obtain ⟨p1, p2, p3⟩ := im_post
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [memVal_ofBytes, hz2]; exact p1
  · dsimp only; rw [memVal_ofBytes, hz2]; exact p2
  · dsimp only; rw [memVal_ofBytes, hz2]; exact p3
  · rw [im_next 2 (by omega)]; exact im_canonical 3 (by omega)
  · show Canonical (rspOf _)
    rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
end

/-- `headline_extM` on `imHost` from `startIM`: a run of at least one step of the model with
manual semantics to a state `R`-related to a Kraken state with the results of `imPost`. -/
theorem headline_extM_im_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := imHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startIM σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ imPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := imHost
  obtain ⟨σ, hR⟩ := startIM_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startIM σ _ imHost_progIn im_encodableX hR im_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startIM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
