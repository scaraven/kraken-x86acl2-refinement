import KrakenRefinement.Ext.VexWitness
import KrakenRefinement.Ext.RepWitness

/-!
# Stage E13b: non-vacuity of `headline_extX` through a VEX form and aligned SSE memory forms
(EXTEND-ABC §2.3 (5))

`memHost` lays out `memProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
(`memImage_checkX`, by kernel evaluation):

```
0x401000  48 01 d8      add rax, rbx
0x401003  c5 fe 6f ca   vmovdqu ymm1, ymm2
0x401007  0f 28 1e      movaps xmm3, [rsi]
0x40100a  66 0f 7f 0e   movdqa [rsi], xmm1
0x40100e  c3            ret
```

Every premise of `headline_extX` holds on it: `ProgIn S_extX` (`memProg_progIn`, from the
classifier `extXVB`), `Encodable Enc.encX` (`mem_encodableX`), `R` for the start state
(`startMem16_R`, by `rTotal`), and a Kraken run whose steps are not `False`: `mem_four_steps`,
from `startMem16` (rax = 5, rbx = 2, zmm2 = 2^200 + 7, rsi = 0x600000, the sixteen data bytes
`01 02 .. 10` at 0x600000), runs `add`, `vmovdqu`, `movaps` (a load) and `movdqa` (a store) and
reaches rax = 7, zmm1 = 2^200 + 7, zmm3 = 0x100f0e0d0c0b0a090807060504030201 and the data memory
with the 16 bytes at 0x600000 replaced by xmm1 (= 7) at directive 4. 0x600000 is 16-byte
aligned, so Kraken's alignment checks for `movaps` and `movdqa` pass. `headline_extX_mem_witness`
applies `headline_extX` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- A scalar `add`, a 256-bit VEX move, an aligned 128-bit SSE load and store, and `ret`. -/
def memProg : Program :=
  [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rbx .W64)))),
   .instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))),
   .instr (.avx .W64 .W128
     (.movaps (.avx (.xmm .mm3)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128
     (.movdqa (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1)))),
   .instr (.regular .W64 .W64 .ret)]

theorem memProg_classified : allInstrs extXVB memProg = true := by decide +kernel

/-- The classifier accepts the landed SSE memory forms (both directions, with an index and a
displacement) and rejects the neighbouring forms that are not in `S_extX`: address size 32,
a rip-relative operand, `paddd` with a rip-relative source and `pshufd` at address size 32 (the
register forms and base-register memory forms at address size 64 joined at E14). -/
theorem extXVB_mem_cases :
    [Instr.avx .W64 .W128 (.movups (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.movaps (.avx (.xmm .mm9)) (.mem ⟨some (.reg .r12), some ⟨.rcx, .W64⟩,
       .int64 0x40⟩)),
     .avx .W64 .W128 (.movdqu (.avx (.xmm .mm15)) (.mem ⟨some (.reg .rbp), none, .int64 (-8)⟩)),
     .avx .W64 .W128 (.movdqa (.avx (.xmm .mm2)) (.mem ⟨some (.reg .r13), none, .int64 0⟩)),
     .avx .W64 .W128 (.movups (.mem ⟨some (.reg .rsp), none, .int64 16⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W128 (.movaps (.mem ⟨some (.reg .rdi), some ⟨.r9, .W8⟩, .int64 0⟩)
       (.avx (.xmm .mm8))),
     .avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rax), none, .int64 0⟩) (.avx (.xmm .mm4))),
     .avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.avx (.xmm .mm5)))].all
      extXVB = true ∧
    [Instr.avx .W32 .W128 (.movaps (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.movaps (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W64 .W128 (.movdqa (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W32 .W128 (.pshufd (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)
       (.int64 0x1b))].all
      (fun i => !extXVB i) = true := by decide +kernel

theorem memProg_progIn : ProgIn S_extX memProg :=
  progIn_of_all (fun _ => extXVB_sound) memProg_classified

/-- The bytes of each directive of `memProg` under `Enc.encX` and the default hint. -/
def memBytes : List (List Nat) :=
  [[0x48, 0x01, 0xD8], [0xC5, 0xFE, 0x6F, 0xCA], [0x0F, 0x28, 0x1E], [0x66, 0x0F, 0x7F, 0x0E],
   [0xC3]]

/-- `memProg` at 0x401000, no GOT. -/
def memImage : Image := ⟨0x401000, memProg, memBytes, []⟩

theorem mem_noWrap : memImage.NoWrap := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem memImage_checkX : memImage.checkX = true := by decide +kernel

/-- The `Host` of `memProg`. -/
@[instance_reducible] def memHost : Host := memImage.host mem_noWrap

/-- Every code byte of the host of `f` under `Enc.encX` lies below `e`, the end of `f`'s laid-out
program (`image_byteAddr_lt` for `Enc.encX`). -/
theorem image_byteAddrX_lt {f : Image} (hw : f.NoWrap) {e : Nat}
    (hend : f.base + (f.exeProg.map (·.size)).sum = e) (he : e < 2 ^ 64)
    (hints : Nat → Enc.encX.Hint) {k j : Nat}
    (hj : j < (@codeBytes (f.host hw) Enc.encX hints k).length) :
    (@byteAddr (f.host hw) k j).toNat < e := by
  letI := f.host hw
  have htot : Host.exe.sizeBefore Host.exe.program.length = (f.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = f.exeProg from f.apply_program]
  have hst : Host.exe.startAddr.toBitVec.toNat = f.base := by
    show (Int64.ofNat f.base).toBitVec.toNat = _
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have := byteAddr_toNat_lt (encX_codeBytes_le hints) (by rw [htot, hst]; omega) hj
  rw [htot, hst] at this
  omega

/-- The data memory of `startMem16`: the bytes `01 02 .. 10` at 0x600000. -/
def mem16 : DataMem :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List UInt8).At (0x600000 : BitVec 64)

/-- The general registers of `startMem16`: rax = 5, rbx = 2, rsi = 0x600000. -/
def memRegs0 : Reg64s := sseRegs0.set64 .rsi 0x600000#64

/-- The general registers after `add rax, rbx`. -/
def memRegs1 : Reg64s := memRegs0.set64 .rax (memRegs0.get64 .rbx + memRegs0.get64 .rax)

/-- The value `movaps` loads: the sixteen data bytes, little-endian. -/
def memVal : BitVec 128 := 0x100f0e0d0c0b0a090807060504030201#128

/-- Kraken's reading of the sixteen data bytes is `memVal`. -/
theorem memVal_ofBytes :
    BitVec.ofInt 128 (Int.ofBytes [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) =
      memVal := by decide +kernel

/-- The vector registers after `movaps xmm3, [rsi]`. -/
def memZ2 : RegZmms := vexZ1.set512 .mm3 ((vexZ1.get512 .mm3).replaceLow memVal)

/-- The sixteen bytes of `mem16` at 0x600000. -/
theorem mem16_loadBytes : Mem.loadBytes mem16 0x600000#64 16 =
    some [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
  simp (disch := decide) only [mem16, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide +kernel

section
attribute [local instance] memHost

theorem mem_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  memImage.encodableX mem_noWrap memImage_checkX

theorem memHost_progIn : ProgIn S_extX Host.prog := memProg_progIn

private theorem mem_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64))
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem mem_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1))
      (.avx (.ymm .mm2)))) : Directive) := rfl

private theorem mem_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 (.movaps (.avx (.xmm .mm3))
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩))) : Directive) := rfl

private theorem mem_prog_3 :
    Host.prog[3]? = some (.instr (.avx .W64 .W128 (.movdqa
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.avx (.xmm .mm1)))) : Directive) := rfl

private theorem mem_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) =
      Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

private theorem mem_canonical (k : Nat) (hk : k ≤ 5) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startMem16 : MachineState :=
  ⟨{ regs := memRegs0, zmms := vexZ0, dmem := mem16 }, Host.addrOf 0⟩

theorem mem_end : memImage.base + (memImage.exeProg.map (·.size)).sum = 0x40100f := by
  decide +kernel

/-- No code byte is in `mem16` (0x600000-0x60000f). -/
theorem mem16_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem16 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt mem_noWrap mem_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startMem16`. -/
theorem startMem16_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startMem16 σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne mem_encodableX (memImage.codeConsistentX mem_noWrap _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (mem_canonical 0 (by omega)) (mem16_codeDisjoint _)

/-- The post of the run. -/
def memPost (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 7#64 ∧ s.data.zmms.get512 .mm1 = (1#512 <<< 200) + 7#512 ∧
    (s.data.zmms.get512 .mm3).take 128 = memVal ∧
    s.data.dmem = Mem.storeInt mem16 0x600000#64 16 (7#128).toInt ∧ s.pc = Host.addrOf 4

/-- Kraken: from `startMem16`, `add rax, rbx`, `vmovdqu ymm1, ymm2`, `movaps xmm3, [rsi]` and
`movdqa [rsi], xmm1` reach `memPost`. -/
theorem mem_four_steps : Eventually step1C memPost startMem16 := by
  refine .step _ (fun s => s.data.regs = memRegs1 ∧ s.data.zmms = vexZ0 ∧
    s.data.dmem = mem16 ∧ s.pc = Host.addrOf 1) ?_ fun s ⟨hr1, hz1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect mem_prog_0 rfl, add_instrEffect]
    refine ⟨⟨rfl, rfl, rfl, mem_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [mem_next 0 (by omega)]; exact mem_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (fun s => s.data.regs = memRegs1 ∧ s.data.zmms = vexZ1 ∧
    s.data.dmem = mem16 ∧ s.pc = Host.addrOf 2) ?_ fun s ⟨hr2, hz2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect mem_prog_1 hp1, Vex.vmovdquY_instrEffect]
    refine ⟨⟨hr1, by rw [hz1]; rfl, hm1, mem_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [mem_next 1 (by omega)]; exact mem_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]
      exact (by decide +kernel : Canonical (memRegs1.get64 .rsp))
  refine .step _ (fun s => s.data.regs = memRegs1 ∧ s.data.zmms = memZ2 ∧
    s.data.dmem = mem16 ∧ s.pc = Host.addrOf 3) ?_ fun s ⟨hr3, hz3, hm3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect mem_prog_2 hp2, Sse.movapsLoad_eff]
    have ha : NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0) (Sse.rngOf 2) = 0x600000#64 := by
      rw [hr2]; decide +kernel
    simp only [Sse.loadEff]
    rw [ha]
    refine Sse.loadAvx_intro (fun _ => by decide +kernel) (hm2 ▸ mem16_loadBytes) ?_
    refine ⟨⟨hr2, ?_, hm2, mem_next 2 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [hz2, memVal_ofBytes]
      rfl
    · rw [mem_next 2 (by omega)]; exact mem_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr2]
      exact (by decide +kernel : Canonical (memRegs1.get64 .rsp))
  refine .step _ memPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect mem_prog_3 hp3, Sse.movdqaStore_eff]
  have ha : NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0) (Sse.rngOf 3) = 0x600000#64 := by
    rw [hr3]; decide +kernel
  simp only [Sse.storeEff]
  rw [ha]
  refine Sse.storeAvx_intro (fun _ => by decide +kernel) (hm3 ▸ mem16_loadBytes) ?_
  refine ⟨⟨by rw [hr3]; decide +kernel, ?_, ?_, ?_, mem_next 3 (by omega)⟩, ?_, ?_⟩
  · rw [hz3]; exact (by decide +kernel : memZ2.get512 .mm1 = (1#512 <<< 200) + 7#512)
  · rw [hz3]; exact (by decide +kernel : (memZ2.get512 .mm3).take 128 = memVal)
  · dsimp only
    rw [hm3, hz3, (by decide +kernel : (memZ2.get512 .mm1).take 128 = 7#128)]
  · rw [mem_next 3 (by omega)]; exact mem_canonical 4 (by omega)
  · show Canonical (rspOf { s.data with dmem := _ })
    rw [rspOf]; dsimp only; rw [hr3]
    exact (by decide +kernel : Canonical (memRegs1.get64 .rsp))

end

/-- `headline_extX` on `memHost` from `startMem16`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 7, zmm1 = 2^200 + 7, xmm3 = the sixteen loaded bytes and
xmm1's low 16 bytes stored at 0x600000, at directive 4. -/
theorem headline_extX_mem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := memHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startMem16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ memPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := memHost
  obtain ⟨σ, hR⟩ := startMem16_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startMem16 σ _ memHost_progIn mem_encodableX hR
      mem_four_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startMem16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Ext
