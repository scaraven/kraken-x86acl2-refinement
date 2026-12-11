import KrakenRefinement.Ext.VexStoreYWitness

/-!
# Stage P4 (round 4, `S_vexStoreY`): an aligned ymm store through `headline_extX`

The aligned moves `vmovaps`/`vmovdqa [m], ymm` are the rows of `S_vexStoreY` where Kraken's step
checks alignment (`storeAvx … true`: `#GP` at an address that is not a multiple of 32, so
`Eventually` cannot be met there). This file shows the aligned case is not vacuous:
`vsaHost` lays out `vmovaps [rsi], ymm2` at 0x401000 with the bytes `Enc.encX` emits, `c5 fc 29 16`
(`vsaImage_checkX`). From `startVSA` (rsi = 0x600000, 32-aligned, the 32 bytes there all `ee`,
zmm2 = `vsaV` as in `VexStoreYWitness.lean`) `vsa_first_step` is a Kraken step storing the low 32
bytes of zmm2 at 0x600000; `headline_extX_vexStoreYA_witness` applies `headline_extX`. The
second section does the same for `vmovdqa [esi], ymm2` at address size 32 (`67 c5 fd 7f 16`,
`vsd*`, `headline_extX_vexStoreYD_witness`), so the address-size-32 rows are not vacuous either.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.VexStoreY KrakenRefinement.Sim.VexStoreY.Classify KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-! ## A run through `headline_extX` -/

/-- The witness directive. -/
def vsaProg : Program :=
  [.instr (.avx .W64 .W256 (.vmovaps (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2))))]

theorem vsaProg_classified : allInstrs vexStoreYB vsaProg = true := by decide +kernel

theorem vsaProg_progIn : ProgIn S_extX vsaProg := progIn_extX_of_vexStoreY vsaProg_classified

/-- The bytes of `vsaProg` under `Enc.encX` and the default hint. -/
def vsaBytes : List (List Nat) := [[0xC5, 0xFC, 0x29, 0x16]]

/-- `vsaProg` at 0x401000, no GOT. -/
def vsaImage : Image := ⟨0x401000, vsaProg, vsaBytes, []⟩

theorem vsa_wf : vsaImage.WF := by decide +kernel

/-- The instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vsaImage_checkX : vsaImage.checkX = true := by decide +kernel

/-- The `Host` of `vsaProg`. -/
@[instance_reducible] def vsaHost : Host := vsaImage.host vsa_wf

theorem vsa_end : vsaImage.base + (vsaImage.exeProg.map (·.size)).sum = 0x401004 := by
  decide +kernel

/-- zmm2 of the start state: bits 300-331 are `deadbeef`, the low 32 bytes `01 02 .. 20`. -/
def vsaV : BitVec 512 :=
  0xdeadbeef00000000000201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201#512

/-- The data memory of `startVSA`: 32 bytes `ee` at 0x600000. -/
def vsaMem : DataMem := (List.replicate 32 (0xEE : UInt8)).At (0x600000 : BitVec 64)

section
attribute [local instance] vsaHost

/-- No code byte is in `vsaMem` (0x600000-0x60001f). -/
theorem vsa_codeDisjointX (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints vsaMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt vsa_wf vsa_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

theorem vsa_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vsaImage.encodableX vsa_wf vsaImage_checkX

theorem vsaHost_progIn : ProgIn S_extX Host.prog := vsaProg_progIn

private theorem vsa_prog_0 :
    Host.prog[0]? = some (.instr (.avx .W64 .W256 (.vmovaps
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2)))) : Directive) := rfl

private theorem vsa_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem vsa_canonical (k : Nat) (hk : k ≤ 1) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startVSA : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, zmms := ({} : RegZmms).set512 .mm2 vsaV, dmem := vsaMem },
   Host.addrOf 0⟩

/-- `R` holds for `startVSA`. -/
theorem startVSA_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSA σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vsa_encodableX
    (vsaImage.codeConsistentX vsa_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (vsa_canonical 0 (by omega)) (vsa_codeDisjointX _)

/-- The post of the run: the low 32 bytes of zmm2 at 0x600000, at directive 1. -/
def vsaPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 32 = some ((List.range 32).map fun j => (j + 1).toUInt8) ∧
    s.pc = Host.addrOf 1

private theorem storeAvx_intro256A {d : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (ha : isAligned 32 addr = true) (hl : Mem.loadBytes d.dmem addr 32 = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr 32 v.toInt }).All P) :
    (d.storeAvx addr (w := .W256) v ret true).All P := by
  unfold MachineData.storeAvx
  rw [show AvxWidth.W256.bytes = 32 from rfl, ha]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Effects.All_require_write_access, Mem.loadInt]
  simp only [hl, Option.map_some]
  exact h

private theorem vsa_addr :
    krAddrAny startVSA.data.regs ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf 0) =
      0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `vmovaps [rsi], ymm2` from `startVSA` stores the low 32 bytes of zmm2
at 0x600000. -/
theorem vsa_first_step : Eventually step1C vsaPost startVSA := by
  refine .step _ vsaPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vsa_prog_0 rfl]
  show (storeEffYAny 0 .mm2 ⟨some (.reg .rsi), none, .int64 0⟩ startVSA.data true).All _
  simp only [storeEffYAny]
  rw [vsa_addr]
  refine storeAvx_intro256A (bs := List.replicate 32 0xEE) (by decide)
    (by rep_mem_eval [startVSA, vsaMem]) ?_
  refine ⟨⟨?_, vsa_next_0⟩, ?_, ?_⟩
  · rep_mem_eval [startVSA, vsaMem, vsaV]
  · dsimp only
    rw [vsa_next_0]; exact vsa_canonical 1 (by omega)
  · decide +kernel

end

/-- `headline_extX` on `vsaHost` from `startVSA`: a model run of at least one step to a state
`R`-related to a Kraken state with the low 32 bytes of zmm2 (`01 02 .. 20`) at 0x600000, at
directive 1. -/
theorem headline_extX_vexStoreYA_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vsaHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSA σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ vsaPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vsaHost
  obtain ⟨σ, hR⟩ := startVSA_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startVSA σ _ vsaHost_progIn vsa_encodableX hR
      vsa_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startVSA σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startVSA, vsaMem])

/-! ## `vmovdqa [esi], ymm2` at address size 32 through `headline_extX` -/

/-- The witness directive. -/
def vsdProg : Program :=
  [.instr (.avx .W32 .W256 (.vmovdqa (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2))))]

theorem vsdProg_classified : allInstrs vexStoreYB vsdProg = true := by decide +kernel

theorem vsdProg_progIn : ProgIn S_extX vsdProg := progIn_extX_of_vexStoreY vsdProg_classified

/-- The bytes of `vsdProg` under `Enc.encX` and the default hint. -/
def vsdBytes : List (List Nat) := [[0x67, 0xC5, 0xFD, 0x7F, 0x16]]

/-- `vsdProg` at 0x401000, no GOT. -/
def vsdImage : Image := ⟨0x401000, vsdProg, vsdBytes, []⟩

theorem vsd_wf : vsdImage.WF := by decide +kernel

/-- The instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vsdImage_checkX : vsdImage.checkX = true := by decide +kernel

/-- The `Host` of `vsdProg`. -/
@[instance_reducible] def vsdHost : Host := vsdImage.host vsd_wf

theorem vsd_end : vsdImage.base + (vsdImage.exeProg.map (·.size)).sum = 0x401005 := by
  decide +kernel

/-- zmm2 of the start state: bits 300-331 are `deadbeef`, the low 32 bytes `01 02 .. 20`. -/
def vsdV : BitVec 512 :=
  0xdeadbeef00000000000201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201#512

/-- The data memory of `startVSD`: 32 bytes `ee` at 0x600000. -/
def vsdMem : DataMem := (List.replicate 32 (0xEE : UInt8)).At (0x600000 : BitVec 64)

section
attribute [local instance] vsdHost

/-- No code byte is in `vsdMem` (0x600000-0x60001f). -/
theorem vsd_codeDisjointX (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints vsdMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt vsd_wf vsd_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

theorem vsd_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vsdImage.encodableX vsd_wf vsdImage_checkX

theorem vsdHost_progIn : ProgIn S_extX Host.prog := vsdProg_progIn

private theorem vsd_prog_0 :
    Host.prog[0]? = some (.instr (.avx .W32 .W256 (.vmovdqa
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.ymm .mm2)))) : Directive) := rfl

private theorem vsd_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem vsd_canonical (k : Nat) (hk : k ≤ 1) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startVSD : MachineState :=
  ⟨{ regs := { rsi := 0x600000 }, zmms := ({} : RegZmms).set512 .mm2 vsdV, dmem := vsdMem },
   Host.addrOf 0⟩

/-- `R` holds for `startVSD`. -/
theorem startVSD_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSD σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vsd_encodableX
    (vsdImage.codeConsistentX vsd_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (vsd_canonical 0 (by omega)) (vsd_codeDisjointX _)

/-- The post of the run: the low 32 bytes of zmm2 at 0x600000, at directive 1. -/
def vsdPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 32 = some ((List.range 32).map fun j => (j + 1).toUInt8) ∧
    s.pc = Host.addrOf 1

private theorem storeAvx_intro256D {d : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (ha : isAligned 32 addr = true) (hl : Mem.loadBytes d.dmem addr 32 = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr 32 v.toInt }).All P) :
    (d.storeAvx addr (w := .W256) v ret true).All P := by
  unfold MachineData.storeAvx
  rw [show AvxWidth.W256.bytes = 32 from rfl, ha]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Effects.All_require_write_access, Mem.loadInt]
  simp only [hl, Option.map_some]
  exact h

private theorem vsd_addr :
    krAddrAny32 startVSD.data.regs ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf 0) =
      0x600000#64 := by
  decide +kernel

/-- Kraken: one step of `vmovdqa [esi], ymm2` from `startVSD` stores the low 32 bytes of zmm2
at 0x600000. -/
theorem vsd_first_step : Eventually step1C vsdPost startVSD := by
  refine .step _ vsdPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vsd_prog_0 rfl]
  show (storeEffY32 0 .mm2 ⟨some (.reg .rsi), none, .int64 0⟩ startVSD.data true).All _
  simp only [storeEffY32]
  rw [vsd_addr]
  refine storeAvx_intro256D (bs := List.replicate 32 0xEE) (by decide)
    (by rep_mem_eval [startVSD, vsdMem]) ?_
  refine ⟨⟨?_, vsd_next_0⟩, ?_, ?_⟩
  · rep_mem_eval [startVSD, vsdMem, vsdV]
  · dsimp only
    rw [vsd_next_0]; exact vsd_canonical 1 (by omega)
  · decide +kernel

end

/-- `headline_extX` on `vsdHost` from `startVSD`: a model run of at least one step to a state
`R`-related to a Kraken state with the low 32 bytes of zmm2 (`01 02 .. 20`) at 0x600000, at
directive 1. -/
theorem headline_extX_vexStoreYD_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vsdHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVSD σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ vsdPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vsdHost
  obtain ⟨σ, hR⟩ := startVSD_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startVSD σ _ vsdHost_progIn vsd_encodableX hR
      vsd_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startVSD σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startVSD, vsdMem])

end KrakenRefinement.Ext
