import KrakenRefinement.Manual.WitnessMem

/-!
# Stage P3, pass 2: a run through the EVEX memory `S_D` batch, carried to the model with manual
semantics

* `extMB_cases_evexMem`: `extMB` accepts the twelve `EvexMovMem` forms and (pass 3) memory forms
  of `vprord`, `vpsrld` and `vpternlogd`, and rejects their address-size-32 neighbours;
* `emProg`: `vmovdqu32 xmm17, [rsi]` (a load into a register above 15, `EVEX.R'`) and
  `vmovdqa32 [rsi], xmm1` (an aligned store), then `ret`; `emImage_checkX` checks the encoder emits
  the bytes of GNU `as` for it (no displacement, ModRM.mod = 00; until the `disp8*N` change the
  encoder gave a base register a 32-bit displacement and these bytes were GNU `as`'s with
  `{disp32}`);
* `em_steps`: Kraken runs the two instructions from `startEM` (rsi = 0x600000, the sixteen
  16-byte-aligned data bytes `01 02 .. 10` there, the vector registers of `startL` with zmm17 all
  ones) to `emPost`, whose values are the ones this CPU (AMD EPYC 9254) computes for the same
  instructions and inputs (`test/hw/r4-P3/ew.c`, `ew.out`: zmm17 is the sixteen bytes zero-extended
  to 512 bits, the data bytes become `ff ee .. 11 00`, the little-endian bytes of xmm1);
* `headline_extM_em_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

theorem extMB_cases_evexMem :
    [Instr.avx .W64 .W128 (.vmovdqu32 (.avx (.xmm .mm17)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vmovdqu32 (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 8⟩)),
     .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm31)) (.mem ⟨none, none, .int64 0x1000⟩)),
     .avx .W64 .W128 (.vmovdqa32 (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vmovdqa32 (.avx (.ymm .mm9)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm16)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovdqu32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W256 (.vmovdqu32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm20))),
     .avx .W64 .W512 (.vmovdqu32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.zmm .mm2))),
     .avx .W64 .W128 (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W256 (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm3))),
     .avx .W64 .W512 (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.zmm .mm30))),
     .avx .W64 .W128 (.vprord (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W512 (.vpsrld (.avx (.zmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W128 (.vpternlogd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.int64 3))].all
      extMB = true ∧
    [Instr.avx .W32 .W128 (.vmovdqu32 (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W32 .W512 (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.zmm .mm1))),
     .avx .W32 .W128 (.vprord (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W32 .W512 (.vpsrld (.avx (.zmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W32 .W128 (.vpternlogd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.int64 3))].all
      (fun i => !extMB i) = true := by decide +kernel

/-- An EVEX load into xmm17 and an EVEX aligned store from xmm1, then `ret`. -/
def emProg : Program :=
  [.instr (.avx .W64 .W128
     (.vmovdqu32 (.avx (.xmm .mm17)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128
     (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1)))),
   .instr (.regular .W64 .W64 .ret)]

theorem emProg_classified : allInstrs extMB emProg = true := by decide +kernel

theorem emProg_progIn : ProgIn S_extM emProg :=
  progIn_of_all (fun _ => extMB_sound) emProg_classified

/-- The bytes of each directive of `emProg` (GNU `as` and LLVM MC, `objdump`). -/
def emBytes : List (List Nat) :=
  [[0x62, 0xE1, 0x7E, 0x08, 0x6F, 0x0E], [0x62, 0xF1, 0x7D, 0x08, 0x7F, 0x0E], [0xC3]]

/-- `emProg` at 0x401000, no GOT. -/
def emImage : Image := ⟨0x401000, emProg, emBytes, []⟩

theorem em_wf : emImage.WF := by decide +kernel

theorem emImage_checkX : emImage.checkX = true := by decide +kernel

/-- The `Host` of `emProg`. -/
@[instance_reducible] def emHost : Host := emImage.host em_wf

/-- The start vector registers: those of `startL`, zmm17 all ones. -/
def emZmms0 : RegZmms := { lZmms0 with zmm17 := BitVec.allOnes 512 }

/-- The values the two instructions compute on this CPU (`test/hw/r4-P3/ew.out`): zmm17 the data
bytes zero-extended, the data memory after the 16-byte store of xmm1. -/
def emPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm17 = 0x100f0e0d0c0b0a090807060504030201#512 ∧
    s.data.dmem = Mem.storeInt mem16 0x600000#64 16
      (0x00112233445566778899aabbccddeeff#128).toInt

section
attribute [local instance] emHost

theorem em_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  emImage.encodableX em_wf emImage_checkX

theorem emHost_progIn : ProgIn S_extM Host.prog := emProg_progIn

private theorem em_next (k : Nat) (hk : k ≤ 1) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel

private theorem em_canonical (k : Nat) (hk : k ≤ 2) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startEM : MachineState := ⟨{ regs := mRegs0, zmms := emZmms0, dmem := mem16 }, Host.addrOf 0⟩

theorem em_end : emImage.base + (emImage.exeProg.map (·.size)).sum = 0x40100D := by
  decide +kernel

/-- No code byte is in `mem16` (0x600000-0x60000f). -/
theorem em_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem16 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt em_wf em_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startEM`. -/
theorem startEM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startEM σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne em_encodableX (emImage.codeConsistentX em_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (em_canonical 0 (by omega)) (em_codeDisjoint _)

/-- The vector registers after the load. -/
def emZmms1 : RegZmms := emZmms0.set (.xmm .mm17) memVal

/-- The state after step 1: vector registers `emZmms1`, the start's general registers and data
memory, at directive 1. -/
private def AtEM (s : MachineState) : Prop :=
  s.data.zmms = emZmms1 ∧ s.data.regs = mRegs0 ∧ s.data.dmem = mem16 ∧ s.pc = Host.addrOf 1

private theorem em_addr (k : Nat) (hk : k ≤ 1) :
    AddrAny.krAddrAny mRegs0 ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf k) = 0x600000#64 := by
  match k, hk with
  | 0, _ | 1, _ => decide +kernel

theorem em_post :
    emZmms1.get512 .mm17 = 0x100f0e0d0c0b0a090807060504030201#512 ∧
      emZmms1.get (.xmm .mm1) = 0x00112233445566778899aabbccddeeff#128 := by
  decide +kernel

/-- Kraken: the two instructions from `startEM` reach `emPost`. -/
theorem em_steps : Eventually step1C emPost startEM := by
  refine .step _ AtEM ?_ fun s ⟨hz1, hr1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl]
    refine (evexLoad_instrEffect 0 .mm17 ⟨some (.reg .rsi), none, .int64 0⟩ _ _ true .W128).2 ?_
    rw [show startEM.data.regs = mRegs0 from rfl, em_addr 0 (by omega)]
    refine Sse.loadAvx_intro (fun h => by cases h) mem16_loadBytes ?_
    refine ⟨⟨?_, rfl, rfl, em_next 0 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes]
      rfl
    · rw [em_next 0 (by omega)]; exact em_canonical 1 (by omega)
    · decide +kernel
  refine .step _ emPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 1) rfl hp1]
  refine (evexStore_instrEffect 1 .mm1 ⟨some (.reg .rsi), none, .int64 0⟩ _ _ false .W128).2 ?_
  rw [hr1, em_addr 1 (by omega)]
  refine Sse.storeAvx_intro (fun _ => by decide +kernel) (hm1 ▸ mem16_loadBytes) ?_
  obtain ⟨p1, p2⟩ := em_post
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [hz1]; exact p1
  · dsimp only
    rw [hm1, hz1]
    exact congrArg (fun v : BitVec 128 => Mem.storeInt mem16 0x600000#64 16 v.toInt) p2
  · rw [em_next 1 (by omega)]; exact em_canonical 2 (by omega)
  · show Canonical (rspOf { s.data with dmem := _ })
    rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
end

/-- `headline_extM` on `emHost` from `startEM`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `emPost`. -/
theorem headline_extM_em_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := emHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startEM σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ emPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := emHost
  obtain ⟨σ, hR⟩ := startEM_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startEM σ _ emHost_progIn em_encodableX hR em_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startEM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
