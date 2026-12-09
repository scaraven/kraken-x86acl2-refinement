import KrakenRefinement.Ext.MulxMemWitness

/-!
# Stage S5 (`MemSrc`, group C): `vpaddd` with a memory source in `S_extX`, and a run through
`headline_extX` (EXTEND-ABC §2.3 (5))

`extXS5VB` extends `extXS5B` (`Ext/MulxMemWitness.lean`) with `vpadddMemB` (`vpaddd` xmm/ymm with
the second source `[b + ix + e]`); it is sound for `S_extX` (`extXS5VB_sound`).
`vpadddMemB_cases` checks by kernel evaluation that it accepts both widths (with an index,
registers above 7) and rejects the neighbouring forms that are not in `S_extX`: address size 32, a
rip-relative and a base-less operand.

`vpmHost` lays out `vpmProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
(`vpmImage_checkX`; the bytes equal those of the hardware cases `test/hw/s5/vpaddd/`):

```
0x401000  c5 ed fe 0e              vpaddd ymm1, ymm2, [rsi]
0x401004  c4 21 69 fe 4c c6 08     vpaddd xmm9, xmm2, [rsi + r8*8 + 8]
```

Every premise of `headline_extX` holds on it, and `vpm_run` is a Kraken run from `startVpm` (E15's
`vmemRegs0`: rsi = 0x600000, r8 = 1; `vexZ0`: zmm2 = 2^200 + 7; E15's `mem32`: the 32 bytes
`01 .. 20` at 0x600000) through both directives, each loading its operand
(`Vex.loadAvx_intro256`, `Sse.loadAvx_intro`): it ends with zmm1 = the lane-wise 32-bit sum of
ymm2 and the 32 bytes (`vpmY`) and zmm9 = that of xmm2 and bytes 16-31 (`vpmX`), both
zero-extended (values computed independently, Python). `headline_extX_vpm_witness` applies
`headline_extX` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Ext

/-- `vpaddd` xmm/ymm with the second source `[b + ix + e]` at address size 64
(`S_vpadddMem`). -/
def vpadddMemB : Instr → Bool
  | .avx .W64 .W128 (.vpaddd (.avx (.xmm _)) (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | .avx .W64 .W256 (.vpaddd (.avx (.ymm _)) (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) =>
    true
  | _ => false

theorem vpadddMemB_sound {i : Instr} (h : vpadddMemB i = true) : S_vpadddMem i := by
  unfold vpadddMemB at h
  repeat' split at h
  all_goals first
    | exact .inl ⟨_, _, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, _, rfl⟩
    | exact absurd h Bool.false_ne_true

/-- Classifier for `S_extX` through stage S5's group C batches. -/
def extXS5VB (i : Instr) : Bool := extXS5B i || vpadddMemB i

theorem extXS5VB_sound {i : Instr} (h : extXS5VB i = true) : S_extX i := by
  simp only [extXS5VB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact extXS5B_sound h
  · have h := vpadddMemB_sound h
    simp only [S_extX, S_C, h, true_or, or_true]

theorem vpadddMemB_cases :
    [Instr.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm9)) (.avx (.ymm .mm12))
       (.mem ⟨some (.reg .r12), some ⟨.r13, .W64⟩, .int64 (-8)⟩))].all extXS5VB = true ∧
    [Instr.avx .W32 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm1)) (.avx (.ymm .mm2))
       (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0⟩))].all (fun i => !extXS5VB i) = true := by
  decide +kernel

/-- The two `vpaddd` memory forms. -/
def vpmProg : Program :=
  [.instr (.avx .W64 .W256 (.vpaddd (.avx (.ymm .mm1)) (.avx (.ymm .mm2))
     (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm9)) (.avx (.xmm .mm2))
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W64⟩, .int64 8⟩)))]

theorem vpmProg_classified : allInstrs extXS5VB vpmProg = true := by decide +kernel

theorem vpmProg_progIn : ProgIn S_extX vpmProg :=
  progIn_of_all (fun _ => extXS5VB_sound) vpmProg_classified

/-- The bytes of each directive of `vpmProg` under `Enc.encX` and the default hint. -/
def vpmBytes : List (List Nat) :=
  [[0xC5, 0xED, 0xFE, 0x0E], [0xC4, 0x21, 0x69, 0xFE, 0x4C, 0xC6, 0x08]]

/-- `vpmProg` at 0x401000, no GOT. -/
def vpmImage : Image := ⟨0x401000, vpmProg, vpmBytes, []⟩

theorem vpm_wf : vpmImage.WF := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vpmImage_checkX : vpmImage.checkX = true := by decide +kernel

/-- The `Host` of `vpmProg`. -/
@[instance_reducible] def vpmHost : Host := vpmImage.host vpm_wf

theorem vpm_end : vpmImage.base + (vpmImage.exeProg.map (·.size)).sum = 0x40100B := by
  decide +kernel

/-- `vpaddd ymm1, ymm2, [rsi]` from `startVpm`: the lane-wise sums of 2^200 + 7 and the 32 bytes
`01 .. 20` (lanes 0 and 6 change). -/
def vpmY : BitVec 256 :=
  0x201f1e1d1c1b1b191817161514131211100f0e0d0c0b0a090807060504030208#256

/-- `vpaddd xmm9, xmm2, [rsi + r8*8 + 8]` from `startVpm`: the lane-wise sums of 7 and the bytes
`11 .. 20`. -/
def vpmX : BitVec 128 := 0x201f1e1d1c1b1a191817161514131218#128

/-- The vector registers before directive `k` (`k ≤ 2`). -/
def vpmZ : Nat → RegZmms
  | 0 => vexZ0
  | 1 => vexZ0.set512 .mm1 (vpmY.zeroExtend 512)
  | _ => (vexZ0.set512 .mm1 (vpmY.zeroExtend 512)).set512 .mm9 (vpmX.zeroExtend 512)

section
attribute [local instance] vpmHost

/-- No code byte is in `mem32` (0x600000-0x60001f). -/
theorem vpm_codeDisjointX (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem32 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt vpm_wf vpm_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [bytes32] at h2
    omega

theorem vpm_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vpmImage.encodableX vpm_wf vpmImage_checkX

theorem vpmHost_progIn : ProgIn S_extX Host.prog := vpmProg_progIn

private theorem vpm_prog_0 :
    Host.prog[0]? = some (.instr (.avx .W64 .W256 (.vpaddd (.avx (.ymm .mm1)) (.avx (.ymm .mm2))
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩))) : Directive) := rfl

private theorem vpm_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm9)) (.avx (.xmm .mm2))
      (.mem ⟨some (.reg .rsi), some ⟨.r8, .W64⟩, .int64 8⟩))) : Directive) := rfl

private theorem vpm_next (k : Nat) (hk : k ≤ 1) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem vpm_canonical (k : Nat) (hk : k ≤ 2) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startVpm : MachineState :=
  ⟨{ regs := vmemRegs0, zmms := vexZ0, dmem := mem32 }, Host.addrOf 0⟩

/-- `R` holds for `startVpm`. -/
theorem startVpm_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startVpm σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vpm_encodableX (vpmImage.codeConsistentX vpm_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [bytes32] at h
      exact canonical_of_lt (by omega))
    (vpm_canonical 0 (by omega)) (vpm_codeDisjointX _)

/-- Before directive `k`: the general registers `vmemRegs0`, the vector registers `vpmZ k` and the
data memory `mem32`. -/
def vpmAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = vmemRegs0 ∧ s.data.zmms = vpmZ k ∧ s.data.dmem = mem32 ∧ s.pc = Host.addrOf k

theorem vpm_step_0 : ∀ s, vpmAt 0 s → step1C s (vpmAt 1) := by
  intro s ⟨hr, hz, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect vpm_prog_0 hp, vpadddMY_eff]
  have ha : NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0) (Sse.rngOf 0) = 0x600000#64 := by
    rw [hr]; decide +kernel
  rw [ha]
  refine Vex.loadAvx_intro256 (hm ▸ mem32_loadBytes) ?_
  refine ⟨⟨hr, ?_, hm, vpm_next 0 (by omega)⟩, ?_, ?_⟩
  · dsimp only
    rw [hz, mem32Val_ofBytes]
    exact congrArg (fun v => vexZ0.set512 .mm1 (BitVec.zeroExtend 512 v)) (by decide +kernel)
  · rw [vpm_next 0 (by omega)]; exact vpm_canonical 1 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr]
    exact (by decide +kernel : Canonical (vmemRegs0.get64 .rsp))

theorem vpm_step_1 : ∀ s, vpmAt 1 s → step1C s (vpmAt 2) := by
  intro s ⟨hr, hz, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect vpm_prog_1 hp, vpadddMX_eff]
  have ha : NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.r8, .W64⟩) (.int64 8) (Sse.rngOf 1) =
      0x600010#64 := by
    rw [hr]; decide +kernel
  rw [ha]
  refine Sse.loadAvx_intro (fun h => by cases h) (hm ▸ mem32_loadBytes_hi) ?_
  refine ⟨⟨hr, ?_, hm, vpm_next 1 (by omega)⟩, ?_, ?_⟩
  · dsimp only
    rw [hz, mem16HiVal_ofBytes]
    exact congrArg (fun v => (vpmZ 1).set512 .mm9 (BitVec.zeroExtend 512 v)) (by decide +kernel)
  · rw [vpm_next 1 (by omega)]; exact vpm_canonical 2 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr]
    exact (by decide +kernel : Canonical (vmemRegs0.get64 .rsp))

/-- Kraken: from `startVpm`, the two `vpaddd` reach `vpmAt 2`. -/
theorem vpm_run : Eventually step1C (vpmAt 2) startVpm :=
  .step _ _ (vpm_step_0 _ ⟨rfl, rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (vpm_step_1 s h) fun _ h =>
  .done _ h

end

/-- `headline_extX` on `vpmHost` from `startVpm`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 2 with zmm1 = `vpmY` and zmm9 = `vpmX`, zero-extended. -/
theorem headline_extX_vpm_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vpmHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVpm σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.zmms = vpmZ 2 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vpmHost
  obtain ⟨σ, hR⟩ := startVpm_R hne
  obtain ⟨n, σ', s', hrun, ⟨-, hz, -, hpc⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startVpm σ _ vpmHost_progIn vpm_encodableX hR vpm_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hz, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startVpm σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hz (by decide +kernel)

end KrakenRefinement.Ext
