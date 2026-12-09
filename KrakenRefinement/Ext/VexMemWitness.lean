import KrakenRefinement.Ext.VexCWitness
import KrakenRefinement.Ext.SseMemWitness

/-!
# Stage E15: the VEX memory moves in `S_extX`, a classifier for them, and a run through
`headline_extX` (EXTEND-ABC §2.3 (5))

`extXMB` extends E13a's classifier `extXCB` with the E15 batch `S_vexMem` (`Vex.vexMemB`); it is
sound for `S_extX` (`extXMB_sound`). `extXMB_cases` checks by kernel evaluation that it accepts
the six landed memory forms (with an index and a displacement, registers above 7) and rejects the
neighbouring forms that are not in `S_extX`: the two ymm stores (I-7), address size 32, a
rip-relative and a base-less operand, `vpaddd` with a memory source.

`vmemHost` lays out `vmemProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
(`vmemImage_checkX`):

```
0x401000  48 01 d8          add rax, rbx
0x401003  c5 fe 6f 0e             vmovdqu ymm1, [rsi]
0x401007  c4 21 78 10 4c c6 08    vmovups xmm9, [rsi + r8*8 + 8]
0x40100e  c5 f8 11 56 10          vmovups [rsi + 0x10], xmm2
0x401013  c3                      ret
```

The three memory steps cover a ymm load and an xmm store with a two-byte VEX prefix and no SIB
byte, and an xmm load with a three-byte VEX prefix (VEX.R and VEX.X set) and a SIB byte. r8 = 1
in the start state, so the index term contributes 8 to the address 0x600010.

Every premise of `headline_extX` holds on it, and `vmem_four_steps` is a Kraken run from
`startMem32` (rax = 5, rbx = 2, rsi = 0x600000, r8 = 1, zmm2 = 2^200 + 7, the 32 data bytes
`01 .. 20` at 0x600000) whose load steps go through `Vex.loadAvx_intro256` (ymm) and
`Sse.loadAvx_intro` (xmm) and whose store step goes through `Sse.storeAvx_intro`, so no step is
`False`: it reaches rax = 7, zmm1 = the 32 bytes zero-extended (bits 256-511 clear) and xmm9 =
data bytes 16-31 (values 0x11 .. 0x20) zero-extended, and data bytes 16-31 replaced by xmm2's
low 16 bytes (7). `headline_extX_vmem_witness`
applies `headline_extX` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- Classifier for `S_extX` through stage E15's batch. -/
def extXMB (i : Instr) : Bool := extXCB i || Vex.vexMemB i

theorem extXMB_sound {i : Instr} (h : extXMB i = true) : S_extX i := by
  simp only [extXMB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact extXCB_sound h
  · have h := Vex.vexMemB_sound h
    simp only [S_extX, S_C, h, or_true]

theorem extXMB_cases :
    [Instr.avx .W64 .W128 (.vmovups (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm9)) (.mem ⟨some (.reg .r12), some ⟨.rcx, .W64⟩,
       .int64 0x40⟩)),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm15)) (.mem ⟨some (.reg .rbp), none, .int64 (-8)⟩)),
     .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm2)) (.mem ⟨some (.reg .r13), some ⟨.r10, .W32⟩,
       .int64 0⟩)),
     .avx .W64 .W128 (.vmovups (.mem ⟨some (.reg .rsp), none, .int64 16⟩) (.avx (.xmm .mm8))),
     .avx .W64 .W128 (.vmovdqu (.mem ⟨some (.reg .rax), some ⟨.r9, .W8⟩, .int64 0x1000⟩)
       (.avx (.xmm .mm4))),
     .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))].all extXMB = true ∧
    [Instr.avx .W64 .W256 (.vmovups (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovdqu (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W32 .W128 (.vmovups (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovdqu (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩))].all (fun i => !extXMB i) = true := by
  decide +kernel

/-- A scalar `add`, a 256-bit VEX load, a 128-bit VEX load with an index, a 128-bit VEX store,
and `ret`. -/
def vmemProg : Program :=
  [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rbx .W64)))),
   .instr (.avx .W64 .W256
     (.vmovdqu (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128
     (.vmovups (.avx (.xmm .mm9)) (.mem ⟨some (.reg .rsi), some ⟨.r8, .W64⟩, .int64 8⟩))),
   .instr (.avx .W64 .W128
     (.vmovups (.mem ⟨some (.reg .rsi), none, .int64 0x10⟩) (.avx (.xmm .mm2)))),
   .instr (.regular .W64 .W64 .ret)]

theorem vmemProg_classified : allInstrs extXMB vmemProg = true := by decide +kernel

theorem vmemProg_progIn : ProgIn S_extX vmemProg :=
  progIn_of_all (fun _ => extXMB_sound) vmemProg_classified

/-- The bytes of each directive of `vmemProg` under `Enc.encX` and the default hint. -/
def vmemBytes : List (List Nat) :=
  [[0x48, 0x01, 0xD8], [0xC5, 0xFE, 0x6F, 0x0E], [0xC4, 0x21, 0x78, 0x10, 0x4C, 0xC6, 0x08],
   [0xC5, 0xF8, 0x11, 0x56, 0x10], [0xC3]]

/-- `vmemProg` at 0x401000, no GOT. -/
def vmemImage : Image := ⟨0x401000, vmemProg, vmemBytes, []⟩

theorem vmem_noWrap : vmemImage.NoWrap := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vmemImage_checkX : vmemImage.checkX = true := by decide +kernel

/-- The `Host` of `vmemProg`. -/
@[instance_reducible] def vmemHost : Host := vmemImage.host vmem_noWrap

/-- The 32 data bytes `01 02 .. 20`. -/
def bytes32 : List UInt8 :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32]

/-- The data memory of `startMem32`: `bytes32` at 0x600000. -/
def mem32 : DataMem := bytes32.At (0x600000 : BitVec 64)

/-- The value `vmovdqu ymm1, [rsi]` loads: the 32 data bytes, little-endian. -/
def mem32Val : BitVec 256 :=
  0x201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201#256

theorem mem32Val_ofBytes :
    BitVec.ofInt 256 (Int.ofBytes bytes32) = mem32Val := by
  decide +kernel

/-- The 32 bytes of `mem32` at 0x600000. -/
theorem mem32_loadBytes : Mem.loadBytes mem32 0x600000#64 32 = some bytes32 := by
  simp (disch := decide) only [mem32, bytes32, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide +kernel

/-- The 16 bytes of `mem32` at 0x600010. -/
theorem mem32_loadBytes_hi : Mem.loadBytes mem32 0x600010#64 16 =
    some (bytes32.drop 16) := by
  simp (disch := decide) only [mem32, bytes32, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide +kernel

/-- The vector registers after `vmovdqu ymm1, [rsi]`. -/
def vmemZ1 : RegZmms := vexZ0.set512 .mm1 (mem32Val.zeroExtend 512)

/-- The value `vmovups xmm9, [rsi + r8*8 + 8]` loads: data bytes 16-31, little-endian. -/
def mem16HiVal : BitVec 128 := 0x201f1e1d1c1b1a191817161514131211#128

theorem mem16HiVal_ofBytes :
    BitVec.ofInt 128 (Int.ofBytes (bytes32.drop 16)) = mem16HiVal := by
  decide +kernel

/-- The vector registers after `vmovups xmm9, [rsi + r8*8 + 8]`. -/
def vmemZ2 : RegZmms := vmemZ1.set512 .mm9 (mem16HiVal.zeroExtend 512)

section
attribute [local instance] vmemHost

theorem vmem_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vmemImage.encodableX vmem_noWrap vmemImage_checkX

theorem vmemHost_progIn : ProgIn S_extX Host.prog := vmemProg_progIn

private theorem vmem_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64))
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem vmem_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1))
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩))) : Directive) := rfl

private theorem vmem_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm9))
      (.mem ⟨some (.reg .rsi), some ⟨.r8, .W64⟩, .int64 8⟩))) : Directive) := rfl

private theorem vmem_prog_3 :
    Host.prog[3]? = some (.instr (.avx .W64 .W128 (.vmovups
      (.mem ⟨some (.reg .rsi), none, .int64 0x10⟩) (.avx (.xmm .mm2)))) : Directive) := rfl

private theorem vmem_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) =
      Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

private theorem vmem_canonical (k : Nat) (hk : k ≤ 5) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel

/-- The general registers of `startMem32`: E13b's `memRegs0` (rax = 5, rbx = 2, rsi = 0x600000)
with r8 = 1, so that the index of `[rsi + r8*8 + 8]` is not zero. -/
def vmemRegs0 : Reg64s := memRegs0.set64 .r8 1#64

/-- The general registers after `add rax, rbx`. -/
def vmemRegs1 : Reg64s := vmemRegs0.set64 .rax (vmemRegs0.get64 .rbx + vmemRegs0.get64 .rax)

/-- Kraken's start state, at directive 0. -/
def startMem32 : MachineState :=
  ⟨{ regs := vmemRegs0, zmms := vexZ0, dmem := mem32 }, Host.addrOf 0⟩

theorem vmem_end : vmemImage.base + (vmemImage.exeProg.map (·.size)).sum = 0x401014 := by
  decide +kernel

/-- No code byte is in `mem32` (0x600000-0x60001f). -/
theorem mem32_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem32 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt vmem_noWrap vmem_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [bytes32] at h2
    omega

/-- `R` holds for `startMem32`. -/
theorem startMem32_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startMem32 σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vmem_encodableX (vmemImage.codeConsistentX vmem_noWrap _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [bytes32] at h
      exact canonical_of_lt (by omega))
    (vmem_canonical 0 (by omega)) (mem32_codeDisjoint _)

/-- The post of the run. -/
def vmemPost (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 7#64 ∧ s.data.zmms.get512 .mm1 = mem32Val.zeroExtend 512 ∧
    s.data.zmms.get512 .mm9 = mem16HiVal.zeroExtend 512 ∧
    s.data.dmem = Mem.storeInt mem32 0x600010#64 16 (7#128).toInt ∧ s.pc = Host.addrOf 4

/-- Kraken: from `startMem32`, `add rax, rbx`, `vmovdqu ymm1, [rsi]`,
`vmovups xmm9, [rsi + r8*8 + 8]` and `vmovups [rsi + 0x10], xmm2` reach `vmemPost`. -/
theorem vmem_four_steps : Eventually step1C vmemPost startMem32 := by
  refine .step _ (fun s => s.data.regs = vmemRegs1 ∧ s.data.zmms = vexZ0 ∧
    s.data.dmem = mem32 ∧ s.pc = Host.addrOf 1) ?_ fun s ⟨hr1, hz1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect vmem_prog_0 rfl, add_instrEffect]
    refine ⟨⟨rfl, rfl, rfl, vmem_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [vmem_next 0 (by omega)]; exact vmem_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (fun s => s.data.regs = vmemRegs1 ∧ s.data.zmms = vmemZ1 ∧
    s.data.dmem = mem32 ∧ s.pc = Host.addrOf 2) ?_ fun s ⟨hr2, hz2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect vmem_prog_1 hp1, Vex.vmovdquLoadY_eff]
    have ha : NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0) (Sse.rngOf 1) =
        0x600000#64 := by
      rw [hr1]; decide +kernel
    simp only [Vex.vloadEffY]
    rw [ha]
    refine Vex.loadAvx_intro256 (hm1 ▸ mem32_loadBytes) ?_
    refine ⟨⟨hr1, ?_, hm1, vmem_next 1 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [hz1, mem32Val_ofBytes]
      rfl
    · rw [vmem_next 1 (by omega)]; exact vmem_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]
      exact (by decide +kernel : Canonical (vmemRegs1.get64 .rsp))
  refine .step _ (fun s => s.data.regs = vmemRegs1 ∧ s.data.zmms = vmemZ2 ∧
    s.data.dmem = mem32 ∧ s.pc = Host.addrOf 3) ?_ fun s ⟨hr3, hz3, hm3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect vmem_prog_2 hp2, Vex.vmovupsLoadX_eff]
    have ha : NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.r8, .W64⟩) (.int64 8)
        (Sse.rngOf 2) = 0x600010#64 := by
      rw [hr2]; decide +kernel
    simp only [Vex.vloadEffX]
    rw [ha]
    refine Sse.loadAvx_intro (fun h => by cases h) (hm2 ▸ mem32_loadBytes_hi) ?_
    refine ⟨⟨hr2, ?_, hm2, vmem_next 2 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [hz2, mem16HiVal_ofBytes]
      rfl
    · rw [vmem_next 2 (by omega)]; exact vmem_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr2]
      exact (by decide +kernel : Canonical (vmemRegs1.get64 .rsp))
  refine .step _ vmemPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vmem_prog_3 hp3, Vex.vmovupsStoreX_eff]
  have ha : NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0x10) (Sse.rngOf 3) =
      0x600010#64 := by
    rw [hr3]; decide +kernel
  simp only [Sse.storeEff]
  rw [ha]
  refine Sse.storeAvx_intro (fun _ => by decide +kernel) (hm3 ▸ mem32_loadBytes_hi) ?_
  refine ⟨⟨by rw [hr3]; decide +kernel, ?_, ?_, ?_, vmem_next 3 (by omega)⟩, ?_, ?_⟩
  · rw [hz3]; exact (by decide +kernel : vmemZ2.get512 .mm1 = mem32Val.zeroExtend 512)
  · rw [hz3]; exact (by decide +kernel : vmemZ2.get512 .mm9 = mem16HiVal.zeroExtend 512)
  · dsimp only
    rw [hm3, hz3, (by decide +kernel : (vmemZ2.get512 .mm2).take 128 = 7#128)]
  · rw [vmem_next 3 (by omega)]; exact vmem_canonical 4 (by omega)
  · show Canonical (rspOf { s.data with dmem := _ })
    rw [rspOf]; dsimp only; rw [hr3]
    exact (by decide +kernel : Canonical (vmemRegs1.get64 .rsp))

end

/-- `headline_extX` on `vmemHost` from `startMem32`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 7, zmm1 = the 32 loaded bytes zero-extended and xmm2's low
16 bytes stored at 0x600010, at directive 4 (xmm9 = data bytes 16-31 zero-extended). -/
theorem headline_extX_vmem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vmemHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startMem32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ vmemPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vmemHost
  obtain ⟨σ, hR⟩ := startMem32_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startMem32 σ _ vmemHost_progIn vmem_encodableX hR
      vmem_four_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startMem32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Ext
