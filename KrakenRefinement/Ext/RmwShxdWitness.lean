import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.RmwShxd
import KrakenRefinement.Ext.RmwShiftWitness

/-!
# Stage S4b (read-modify-write): non-vacuity of `headline_ext` through `shld`/`shrd` on memory

`rmwShxdHost` lays out `rmwShxdProg` at 0x401000 with the bytes the encoder emits under the
default hint (`rmwShxdImage_check`, by kernel evaluation; the same bytes as GNU `as`):

```
0x401000  0f a4 06 04                    shld dword [rsi], eax, 4
0x401004  48 0f ad 16                    shrd qword [rsi], rdx, cl
0x401008  4c 0f a5 4c 8f 08              shld qword [rdi+rcx*4+8], r9, cl
0x40100e  45 0f ac 94 d4 00 01 00 00 1f  shrd dword [r12+rdx*8+0x100], r10d, 31
0x401018  0f a5 74 24 08                 shld dword [rsp+8], esi, cl
0x40101d  4c 0f ac 7d 00 3f              shrd qword [rbp+0], r15, 63
0x401023  49 0f a4 5d 00 ff              shld qword [r13+0], rbx, 255
0x401029  0f ad 4c 0b 7f                 shrd dword [rbx+rcx+0x7f], ecx, cl
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`rmwShxdProg_progIn`), `Encodable`
(`rmwShxd_encodable`), `R` for the start state (`startShxd_R`, by `rTotal`, the eight data bytes
`01 00 .. 00` at 0x600000), and a Kraken run whose steps are not `False`: `shxd_steps`, from
`startShxd` (eax = 0xF0000000, rsi = 0x600000, rdx = 0xAB, cl = 8), runs two steps:
`shld dword [rsi], eax, 4` stores `0x1F` = `(1 << 4) | (0xF0000000 >> 28)`, then
`shrd qword [rsi], rdx, cl` stores `0xAB00000000000000` = `(0x1F >> 8) | (0xAB << 56)`, at
directive 2, for every choice of the undefined flags. `headline_ext_shxdMem_witness` applies
`headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `rmwShxdProg` under the default hint. -/
def rmwShxdBytes : List (List Nat) :=
  [[0x0f, 0xa4, 0x06, 0x04], [0x48, 0x0f, 0xad, 0x16], [0x4c, 0x0f, 0xa5, 0x4c, 0x8f, 0x08],
   [0x45, 0x0f, 0xac, 0x94, 0xd4, 0x00, 0x01, 0x00, 0x00, 0x1f], [0x0f, 0xa5, 0x74, 0x24, 0x08],
   [0x4c, 0x0f, 0xac, 0x7d, 0x00, 0x3f], [0x49, 0x0f, 0xa4, 0x5d, 0x00, 0xff],
   [0x0f, 0xad, 0x4c, 0x0b, 0x7f]]

/-- `rmwShxdProg` at 0x401000, no GOT. -/
def rmwShxdImage : Image := ⟨0x401000, rmwShxdProg, rmwShxdBytes, []⟩

theorem rmwShxd_wf : rmwShxdImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem rmwShxdImage_check : rmwShxdImage.check = true := by decide +kernel

/-- The `Host` of `rmwShxdProg`. -/
@[instance_reducible] def rmwShxdHost : Host := rmwShxdImage.host rmwShxd_wf

/-- The data memory of `startShxd`: `01 00 00 00 00 00 00 00` at 0x600000. -/
def shxdMem : DataMem := ([1, 0, 0, 0, 0, 0, 0, 0] : List UInt8).At (0x600000 : BitVec 64)

/-- The data memory after the first step: `0x1F` stored as a dword at 0x600000. -/
def shxdMem1 : DataMem := Mem.storeInt shxdMem 0x600000 4 0x1F

/-- The registers of the run (unchanged by both steps). -/
def shxdRegs : Reg64s := { rax := 0xF0000000, rsi := 0x600000, rdx := 0xAB, rcx := 8 }

section
attribute [local instance] rmwShxdHost

theorem rmwShxd_encodable : Encodable Enc.enc (fun _ => {}) :=
  rmwShxdImage.encodable rmwShxd_wf rmwShxdImage_check

theorem rmwShxdHost_progIn : ProgIn S_ext Host.prog := rmwShxdProg_progIn

private theorem rmwShxd_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W32 (.shld (.mem ⟨some (.reg .rsi), none,
      .int64 0⟩) (.low .rax .W32) (.imm8 (.int64 4)))) : Directive) := rfl

private theorem rmwShxd_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W64 (.shrd (.mem ⟨some (.reg .rsi), none,
      .int64 0⟩) (.low .rdx .W64) .cl)) : Directive) := rfl

private theorem rmwShxd_next (k : Nat) (hk : k ≤ 1) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

private theorem rmwShxd_canonical (k : Nat) (hk : k ≤ 2) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel
  | _ + 3, h => exact absurd h (by omega)

/-- Kraken's start state, at directive 0. -/
def startShxd : MachineState := ⟨{ regs := shxdRegs, dmem := shxdMem }, Host.addrOf 0⟩

/-- The state after the first step. -/
def shxdMid (s : MachineState) : Prop :=
  s.data.regs = shxdRegs ∧ s.data.dmem = shxdMem1 ∧ s.pc = Host.addrOf 1

/-- The post of the run: `0xAB00000000000000` stored at 0x600000, at directive 2. -/
def shxdPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 8 = some [0, 0, 0, 0, 0, 0, 0, 0xab] ∧
    s.pc = Host.addrOf 2

local macro "mem_eval" : tactic => `(tactic| rep_mem_eval [startShxd, shxdMem, shxdMem1])

private theorem shxd_addr0 : kA 0 shxdRegs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

private theorem shxd_addr1 : kA 1 shxdRegs .rsi none (.int64 0) = 0x600000#64 := by
  decide +kernel

/-- Kraken: `shld dword [rsi], eax, 4` then `shrd qword [rsi], rdx, cl` from `startShxd` store
`0xAB00000000000000` at 0x600000, whatever the undefined flags. -/
theorem shxd_steps : Eventually step1C shxdPost startShxd := by
  refine .step _ shxdMid ?_ fun s ⟨hr1, hm1, hp1⟩ => .step _ shxdPost ?_ fun s h => .done _ h
  · unfold step1C
    rw [step1_eq_instrEffect rmwShxd_prog_0 rfl]
    have hl : Mem.loadBytes startShxd.data.dmem (kA 0 startShxd.data.regs .rsi none (.int64 0))
        Width.W32.bytes = some [1, 0, 0, 0] := by
      rw [show startShxd.data.regs = shxdRegs from rfl, shxd_addr0]; mem_eval
    have hc : (ShiftCountExpr.imm8 (.int64 4)).interpMasked startShxd.data
        ⟨Host.addrOf 0, nxt 0⟩ .W32 = 4 := rfl
    apply instrEffect_op_intro
    simp only [Operation.interp, RegOrMem.interp, Reg.interp]
    refine loadW_intro hl ?_
    simp only [hc, show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
      show ¬ (4 > Width.W32.bits) by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
    intro af of
    simp only [MachineData.set]
    refine storeW_intro hl ?_
    refine ⟨⟨rfl, ?_, rmwShxd_next 0 (by omega)⟩, ?_, ?_⟩
    · show Mem.storeInt shxdMem (kA 0 shxdRegs .rsi none (.int64 0)) Width.W32.bytes _ = shxdMem1
      rw [shxd_addr0]
      exact congrArg (Mem.storeInt shxdMem 0x600000 4) (by decide +kernel)
    · show Canonical (nxt 0).toBitVec
      rw [nxt, rmwShxd_next 0 (by omega)]
      exact rmwShxd_canonical 1 (by omega)
    · exact (by decide +kernel : Canonical (startShxd.data.regs.get64 .rsp))
  · unfold step1C
    rw [step1_eq_instrEffect rmwShxd_prog_1 hp1]
    have hl : Mem.loadBytes s.data.dmem (kA 1 s.data.regs .rsi none (.int64 0))
        Width.W64.bytes = some [0x1f, 0, 0, 0, 0, 0, 0, 0] := by
      rw [hr1, hm1, shxd_addr1]; mem_eval
    have hc : ShiftCountExpr.cl.interpMasked s.data ⟨Host.addrOf 1, nxt 1⟩ .W64 = 8 := by
      rw [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, hr1]; rfl
    apply instrEffect_op_intro
    simp only [Operation.interp, RegOrMem.interp, Reg.interp]
    refine loadW_intro hl ?_
    simp only [hc, show ((8 : Nat) == 0) = false from rfl, show ((8 : Nat) == 1) = false from rfl,
      show ¬ (8 > Width.W64.bits) by decide, Bool.false_eq_true, ↓reduceIte, Effects.All]
    intro af of
    simp only [MachineData.set]
    refine storeW_intro hl ?_
    refine ⟨⟨?_, rmwShxd_next 1 (by omega)⟩, ?_, ?_⟩
    · show Mem.loadBytes (Mem.storeInt s.data.dmem (kA 1 s.data.regs .rsi none (.int64 0))
        Width.W64.bytes _) 0x600000 8 = _
      rw [hr1, hm1, shxd_addr1]; mem_eval
    · show Canonical (nxt 1).toBitVec
      rw [nxt, rmwShxd_next 1 (by omega)]
      exact rmwShxd_canonical 2 (by omega)
    · show Canonical (rspOf s.data)
      rw [rspOf, hr1]; decide +kernel

theorem rmwShxd_end : rmwShxdImage.base + (rmwShxdImage.exeProg.map (·.size)).sum = 0x40102e := by
  decide +kernel

/-- No code byte is in `shxdMem` (0x600000-0x600007). -/
theorem shxdMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints shxdMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt rmwShxd_wf rmwShxd_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startShxd`. -/
theorem startShxd_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startShxd σ :=
  rTotal Enc.enc (fun _ => {}) _ hne rmwShxd_encodable (rmwShxdImage.codeConsistent rmwShxd_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (rmwShxd_canonical 0 (by omega)) (shxdMem_codeDisjoint _)

end

/-- `headline_ext` on `rmwShxdHost` from `startShxd`: a model run of at least one step to a state
`R`-related to a Kraken state in which `shld dword [rsi], eax, 4` and `shrd qword [rsi], rdx, cl`
have stored `0xAB00000000000000` at 0x600000, at directive 2. -/
theorem headline_ext_shxdMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := rmwShxdHost
    ∃ σ, R Enc.enc (fun _ => {}) startShxd σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ shxdPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := rmwShxdHost
  obtain ⟨σ, hR⟩ := startShxd_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startShxd σ _ rmwShxdHost_progIn rmwShxd_encodable hR
      shxd_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startShxd σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startShxd, shxdMem])

end KrakenRefinement.Ext
