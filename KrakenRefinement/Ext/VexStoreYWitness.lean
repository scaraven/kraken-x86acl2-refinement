import KrakenRefinement.Ext.AddrAny32XWitness
import KrakenRefinement.Sim.Forms.VexStoreY.Sound

/-!
# Stage P4 (round 4, `S_vexStoreY`): the batch in `S_extX`, its classifier, and a run through
`headline_extX`

* `vexStoreY_le_extX`, `progIn_extX_of_vexStoreY`: `S_vexStoreY ⊆ S_extX` and `ProgIn S_extX p`
  from the classifier `vexStoreYB`;
* `vexStoreYProg`: the four mnemonics with a ymm source and a memory destination, at address size
  64 (base, base + index, rip-relative, absolute) and 32 (a base register, no base);
  `vexStoreYProg_classified` checks it by kernel evaluation, `vexStoreYProg_encodes` that each
  instruction has an `Enc.encX` encoding, and `vexStoreYB_rejects` that the
  classifier rejects the neighbours outside the batch: a `rip` base at address size 32, address size
  16, a memory source, the xmm stores (other batches) and the W512 forms;
* `vsyHost` lays out the one directive `vmovups [rsi], ymm2` at 0x401000 with the bytes
  `Enc.encX` emits under the default hint, `c5 fc 11 16` (`vsyImage_checkX`, by kernel
  evaluation). From `startVSY` (rsi = 0x600000, the 32 bytes at 0x600000 all `ee`, zmm2 =
  `vsyV`, whose bits 300-331 are `deadbeef` and whose low 32 bytes are `01 02 .. 20`),
  `vsy_first_step` is a Kraken step storing the low 32 bytes of zmm2 at 0x600000: all 32 bytes are
  written (the upper 16 are what issue I-7 lost). `headline_extX_vexStoreY_witness` applies
  `headline_extX`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.VexStoreY KrakenRefinement.Sim.VexStoreY.Classify KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-! ## The batch in `S_extX` -/

-- `or_true` while `S_vexStoreY` is the last disjunct of `S_C`, `true_or` once a batch follows it;
-- the linter flags whichever is unused.
set_option linter.unusedSimpArgs false in
/-- The batch `S_vexStoreY` is contained in `S_extX`. -/
theorem vexStoreY_le_extX : ∀ i, S_vexStoreY i → S_extX i := fun _ h => by
  simp only [S_extX, S_C, h, true_or, or_true]

/-- `ProgIn S_extX` from the batch classifier. -/
theorem progIn_extX_of_vexStoreY {p : Program} (h : allInstrs vexStoreYB p = true) :
    ProgIn S_extX p :=
  progIn_of_all (fun _ hi => vexStoreY_le_extX _ (vexStoreYB_sound hi)) h

/-- The four mnemonics, both address sizes, several operand shapes. -/
def vexStoreYProg : Program :=
  [.instr (.avx .W64 .W256 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2)))),
   .instr (.avx .W64 .W256 (.vmovdqu (.mem ⟨some (.reg .rax), some ⟨.rcx, .W64⟩, .int64 0x40⟩)
     (.avx (.ymm .mm9)))),
   .instr (.avx .W64 .W256 (.vmovaps (.mem ⟨some .rip, none, .int64 0x1000⟩) (.avx (.ymm .mm1)))),
   .instr (.avx .W64 .W256 (.vmovdqa (.mem ⟨none, none, .int64 0x600000⟩) (.avx (.ymm .mm15)))),
   .instr (.avx .W32 .W256 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm3)))),
   .instr (.avx .W32 .W256 (.vmovdqu (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 8⟩) (.avx (.ymm .mm4)))),
   .instr (.avx .W32 .W256 (.vmovaps (.mem ⟨some (.reg .r8), none, .int64 0x20⟩)
     (.avx (.ymm .mm5)))),
   .instr (.avx .W32 .W256 (.vmovdqa (.mem ⟨none, none, .int64 0x600000⟩) (.avx (.ymm .mm6))))]

theorem vexStoreYProg_classified : allInstrs vexStoreYB vexStoreYProg = true := by decide +kernel

theorem vexStoreYProg_progIn : ProgIn S_extX vexStoreYProg :=
  progIn_extX_of_vexStoreY vexStoreYProg_classified

/-- Every instruction of `vexStoreYProg` has an encoding under `Enc.encX` (at 0x401000, default
hint), so none of the forms is admitted vacuously. -/
theorem vexStoreYProg_encodes :
    (vexStoreYProg.all fun d => match d with
      | .instr i => (Enc.encodeAtX ⟨fun _ => none, fun _ => none⟩ 0x401000 hintX0 i).isSome
      | _ => true) = true := by
  decide +kernel

/-- Neighbouring forms the classifier rejects. -/
theorem vexStoreYB_rejects :
    [Instr.avx .W32 .W256 (.vmovups (.mem ⟨some .rip, none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W32 .W256 (.vmovdqa (.mem ⟨some .rip, none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W16 .W256 (.vmovdqu (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W512 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.zmm .mm1))),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))].all
      (fun i => !vexStoreYB i) = true := by
  decide +kernel

/-! ## A run through `headline_extX` -/

/-- The witness directive. -/
def vsyProg : Program :=
  [.instr (.avx .W64 .W256 (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2))))]

theorem vsyProg_classified : allInstrs vexStoreYB vsyProg = true := by decide +kernel

theorem vsyProg_progIn : ProgIn S_extX vsyProg := progIn_extX_of_vexStoreY vsyProg_classified

/-- The bytes of `vsyProg` under `Enc.encX` and the default hint. -/
def vsyBytes : List (List Nat) := [[0xC5, 0xFC, 0x11, 0x16]]

/-- `vsyProg` at 0x401000, no GOT. -/
def vsyImage : Image := ⟨0x401000, vsyProg, vsyBytes, []⟩

theorem vsy_wf : vsyImage.WF := by decide +kernel

/-- The instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vsyImage_checkX : vsyImage.checkX = true := by decide +kernel

/-- The `Host` of `vsyProg`. -/
@[instance_reducible] def vsyHost : Host := vsyImage.host vsy_wf

theorem vsy_end : vsyImage.base + (vsyImage.exeProg.map (·.size)).sum = 0x401004 := by
  decide +kernel

/-- zmm2 of the start state: bits 300-331 are `deadbeef`, the low 32 bytes `01 02 .. 20`. -/
def vsyV : BitVec 512 :=
  0xdeadbeef00000000000201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201#512

/-- The data memory of `startVSY`: 32 bytes `ee` at 0x600000. -/
def vsyMem : DataMem := (List.replicate 32 (0xEE : UInt8)).At (0x600000 : BitVec 64)

section
attribute [local instance] vsyHost

/-- No code byte is in `vsyMem` (0x600000-0x60001f). -/
theorem vsy_codeDisjointX (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints vsyMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt vsy_wf vsy_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

theorem vsy_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vsyImage.encodableX vsy_wf vsyImage_checkX

theorem vsyHost_progIn : ProgIn S_extX Host.prog := vsyProg_progIn

private theorem vsy_prog_0 :
    Host.prog[0]? = some (.instr (.avx .W64 .W256 (.vmovups
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2)))) : Directive) := rfl

private theorem vsy_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem vsy_canonical (k : Nat) (hk : k ≤ 1) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startVSY : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, zmms := ({} : RegZmms).set512 .mm2 vsyV, dmem := vsyMem },
   Host.addrOf 0⟩

/-- `R` holds for `startVSY`. -/
theorem startVSY_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSY σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vsy_encodableX
    (vsyImage.codeConsistentX vsy_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (vsy_canonical 0 (by omega)) (vsy_codeDisjointX _)

/-- The post of the run: the low 32 bytes of zmm2 at 0x600000, at directive 1. -/
def vsyPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 32 = some ((List.range 32).map fun j => (j + 1).toUInt8) ∧
    s.pc = Host.addrOf 1

private theorem storeAvx_intro256 {d : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr 32 = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr 32 v.toInt }).All P) :
    (d.storeAvx addr (w := .W256) v ret false).All P := by
  unfold MachineData.storeAvx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Effects.All_require_write_access,
    Mem.loadInt]
  rw [show (32 : Nat) = AvxWidth.W256.bytes from rfl] at hl
  simp only [hl, Option.map_some]
  exact h

private theorem vsy_addr :
    krAddrAny startVSY.data.regs ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf 0) =
      0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `vmovups [rsi], ymm2` from `startVSY` stores the low 32 bytes of zmm2
at 0x600000. -/
theorem vsy_first_step : Eventually step1C vsyPost startVSY := by
  refine .step _ vsyPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vsy_prog_0 rfl]
  show (storeEffYAny 0 .mm2 ⟨some (.reg .rsi), none, .int64 0⟩ startVSY.data false).All _
  simp only [storeEffYAny]
  rw [vsy_addr]
  refine storeAvx_intro256 (bs := List.replicate 32 0xEE)
    (by rep_mem_eval [startVSY, vsyMem]) ?_
  refine ⟨⟨?_, vsy_next_0⟩, ?_, ?_⟩
  · rep_mem_eval [startVSY, vsyMem, vsyV]
  · dsimp only
    rw [vsy_next_0]; exact vsy_canonical 1 (by omega)
  · decide +kernel

end

/-- `headline_extX` on `vsyHost` from `startVSY`: a model run of at least one step to a state
`R`-related to a Kraken state with the low 32 bytes of zmm2 (`01 02 .. 20`) at 0x600000, at
directive 1. -/
theorem headline_extX_vexStoreY_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vsyHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSY σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ vsyPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vsyHost
  obtain ⟨σ, hR⟩ := startVSY_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startVSY σ _ vsyHost_progIn vsy_encodableX hR
      vsy_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startVSY σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startVSY, vsyMem])

end KrakenRefinement.Ext
