import KrakenRefinement.Ext.BitCountWitness
import KrakenRefinement.Ext.RepWitness

/-!
# Stage S1 (`BitCount`): a Kraken run through all 24 forms of `S_bitCount`, through `headline_ext`

`bitCountRunHost` lays out `bitCountRunProg`, one instruction per form of the batch, at 0x401000
with the bytes the encoder emits under the default hint (`bitCountRunImage_check`; the 131 bytes
equal GNU `as` output):

```
0x401000  f3 48 0f bc c1     tzcnt rax, rcx        0x40103b  f3 48 0f bc 06     tzcnt rax, [rsi]
0x401005  f3 48 0f bd d9     lzcnt rbx, rcx        0x401040  f3 48 0f bd 1c fe  lzcnt rbx, [rsi+rdi*8]
0x40100a  f3 4c 0f b8 c1     popcnt r8, rcx        0x401046  f3 4c 0f b8 46 08  popcnt r8, [rsi+8]
0x40100f  4c 0f bd ca        bsr r9, rdx           0x40104c  4c 0f bd 4c be 04  bsr r9, [rsi+rdi*4+4]
0x401013  f3 44 0f bc d1     tzcnt r10d, ecx       0x401052  f3 44 0f bc 56 02  tzcnt r10d, [rsi+2]
0x401018  f3 44 0f bd d9     lzcnt r11d, ecx       0x401058  ... 5c 3e 03       lzcnt r11d, [rsi+rdi+3]
0x40101d  f3 44 0f b8 e1     popcnt r12d, ecx      0x40105f  ... 24 7e          popcnt r12d, [rsi+rdi*2]
0x401022  44 0f bd ea        bsr r13d, edx         0x401065  44 0f bd 6e 0c     bsr r13d, [rsi+12]
0x401026  66 f3 44 0f bc f1  tzcnt r14w, cx        0x40106a  ... bc 36          tzcnt r14w, [rsi]
0x40102c  66 f3 44 0f bd f9  lzcnt r15w, cx        0x401070  ... 7c fe 06       lzcnt r15w, [rsi+rdi*8+6]
0x401032  66 f3 0f b8 e9     popcnt bp, cx         0x401078  ... b8 2c 3e       popcnt bp, [rsi+rdi]
0x401037  66 0f bd c2        bsr ax, dx            0x40107e  66 0f bd 46 0e     bsr ax, [rsi+14]
```

`bitCountRun_steps` runs Kraken through all 24 instructions from `startBitCount` (rcx =
0x00F0000000001000, rdx = 0, rsi = 0x600000, rdi = 1, nonzero values in every destination, the
16 data bytes `bcBytes` at 0x600000) to `bitCountRunPost`. It goes through every register form
(the three `bsr` with a zero source, which leave the destination unchanged), every 16-bit write
over a nonzero destination, and every memory form, each load from the mapped data at 0x600000
(scales 1, 2, 4 and 8, displacements 0 to 14), the memory `bsr` with nonzero values. No step is
`False`, for every choice of the undefined flags. `headline_ext_bitCountRun_witness` applies
`headline_ext` to the run.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.BitCount
open KrakenRefinement.Sim.Classify
open KrakenRefinement.Sim.Rep (load_intro)

namespace KrakenRefinement.Ext

/-- One instruction per form of `S_bitCount`: the 12 register forms, then the 12 memory forms. -/
def bitCountRunProg : Program :=
  [.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W64 (.lzcnt (.low .rbx .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W64 (.popcnt (.low .r8 .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W64 (.bsr (.low .r9 .W64) (.reg (.low .rdx .W64)))),
   .instr (.regular .W64 .W32 (.tzcnt (.low .r10 .W32) (.reg (.low .rcx .W32)))),
   .instr (.regular .W64 .W32 (.lzcnt (.low .r11 .W32) (.reg (.low .rcx .W32)))),
   .instr (.regular .W64 .W32 (.popcnt (.low .r12 .W32) (.reg (.low .rcx .W32)))),
   .instr (.regular .W64 .W32 (.bsr (.low .r13 .W32) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W16 (.tzcnt (.low .r14 .W16) (.reg (.low .rcx .W16)))),
   .instr (.regular .W64 .W16 (.lzcnt (.low .r15 .W16) (.reg (.low .rcx .W16)))),
   .instr (.regular .W64 .W16 (.popcnt (.low .rbp .W16) (.reg (.low .rcx .W16)))),
   .instr (.regular .W64 .W16 (.bsr (.low .rax .W16) (.reg (.low .rdx .W16)))),
   .instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.lzcnt (.low .rbx .W64)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W64⟩, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.popcnt (.low .r8 .W64) (.mem ⟨some (.reg .rsi), none, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.bsr (.low .r9 .W64)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W32⟩, .int64 4⟩))),
   .instr (.regular .W64 .W32 (.tzcnt (.low .r10 .W32) (.mem ⟨some (.reg .rsi), none, .int64 2⟩))),
   .instr (.regular .W64 .W32 (.lzcnt (.low .r11 .W32)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W8⟩, .int64 3⟩))),
   .instr (.regular .W64 .W32 (.popcnt (.low .r12 .W32)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W16⟩, .int64 0⟩))),
   .instr (.regular .W64 .W32 (.bsr (.low .r13 .W32) (.mem ⟨some (.reg .rsi), none, .int64 12⟩))),
   .instr (.regular .W64 .W16 (.tzcnt (.low .r14 .W16) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.lzcnt (.low .r15 .W16)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W64⟩, .int64 6⟩))),
   .instr (.regular .W64 .W16 (.popcnt (.low .rbp .W16)
     (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W8⟩, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.bsr (.low .rax .W16) (.mem ⟨some (.reg .rsi), none, .int64 14⟩)))]

theorem bitCountRunProg_classified :
    allInstrs Classify.bitCountB bitCountRunProg = true := by decide +kernel

theorem bitCountRunProg_progIn : ProgIn S_ext bitCountRunProg :=
  progIn_ext_of_bitCount bitCountRunProg_classified

/-- The bytes of each directive of `bitCountRunProg` (GNU `as`, `objdump`). -/
def bitCountRunBytes : List (List Nat) :=
  [[0xF3, 0x48, 0x0F, 0xBC, 0xC1], [0xF3, 0x48, 0x0F, 0xBD, 0xD9], [0xF3, 0x4C, 0x0F, 0xB8, 0xC1],
   [0x4C, 0x0F, 0xBD, 0xCA], [0xF3, 0x44, 0x0F, 0xBC, 0xD1], [0xF3, 0x44, 0x0F, 0xBD, 0xD9],
   [0xF3, 0x44, 0x0F, 0xB8, 0xE1], [0x44, 0x0F, 0xBD, 0xEA], [0x66, 0xF3, 0x44, 0x0F, 0xBC, 0xF1],
   [0x66, 0xF3, 0x44, 0x0F, 0xBD, 0xF9], [0x66, 0xF3, 0x0F, 0xB8, 0xE9], [0x66, 0x0F, 0xBD, 0xC2],
   [0xF3, 0x48, 0x0F, 0xBC, 0x06], [0xF3, 0x48, 0x0F, 0xBD, 0x1C, 0xFE],
   [0xF3, 0x4C, 0x0F, 0xB8, 0x46, 0x08], [0x4C, 0x0F, 0xBD, 0x4C, 0xBE, 0x04],
   [0xF3, 0x44, 0x0F, 0xBC, 0x56, 0x02], [0xF3, 0x44, 0x0F, 0xBD, 0x5C, 0x3E, 0x03],
   [0xF3, 0x44, 0x0F, 0xB8, 0x24, 0x7E], [0x44, 0x0F, 0xBD, 0x6E, 0x0C],
   [0x66, 0xF3, 0x44, 0x0F, 0xBC, 0x36], [0x66, 0xF3, 0x44, 0x0F, 0xBD, 0x7C, 0xFE, 0x06],
   [0x66, 0xF3, 0x0F, 0xB8, 0x2C, 0x3E], [0x66, 0x0F, 0xBD, 0x46, 0x0E]]

/-- `bitCountRunProg` at 0x401000, no GOT. -/
def bitCountRunImage : Image := ⟨0x401000, bitCountRunProg, bitCountRunBytes, []⟩

theorem bitCountRun_wf : bitCountRunImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem bitCountRunImage_check : bitCountRunImage.check = true := by decide +kernel

/-- The `Host` of `bitCountRunProg`. -/
@[instance_reducible] def bitCountRunHost : Host := bitCountRunImage.host bitCountRun_wf

/-- The 16 data bytes at 0x600000: the quadwords 0x0123456789ABCD00 and 0x4000100000000080. -/
def bcBytes : List UInt8 :=
  [0x00, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01, 0x80, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x40]

/-- The data memory of `startBitCount`. -/
def bcMem : DataMem := bcBytes.At (0x600000 : BitVec 64)

/-- `Mem.loadBytes` of `bcMem` at a literal address, by evaluation. -/
local macro "bc_mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [bcMem, bcBytes, Mem.loadBytes, Width.bytes,
    Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ, List.range_zero]
  decide +kernel))

/-- The start registers: the register sources rcx (nonzero at every width) and rdx (zero), the
base rsi and index rdi, and a nonzero value in every destination. -/
def bcRegs0 : Reg64s :=
  { rax := 0x1111111111111111, rbx := 0x2222222222222222, rcx := 0x00F0000000001000,
    rdx := 0, rsi := 0x600000, rdi := 1, rbp := 0x5555555555555555,
    r8 := 0x8888888888888888, r9 := 0x9999999999999999, r10 := 0xAAAAAAAAAAAAAAAA,
    r11 := 0xBBBBBBBBBBBBBBBB, r12 := 0xCCCCCCCCCCCCCCCC, r13 := 0xDDDDDDDDDDDDDDDD,
    r14 := 0xEEEEEEEEEEEEEEEE, r15 := 0xFFFFFFFFFFFFFFFF }

/-! The registers after each step (Kraken's effect on them, as in the effect lemmas). -/

def bcRegs1 : Reg64s := bcRegs0.set64 .rax (bcRegs0.get64 .rcx).ctz
def bcRegs2 : Reg64s := bcRegs1.set64 .rbx (bcRegs1.get64 .rcx).clz
def bcRegs3 : Reg64s := bcRegs2.set64 .r8 (bcRegs2.get64 .rcx).cpop
def bcRegs5 : Reg64s := bcRegs3.set64 .r10 (((bcRegs3.get64 .rcx).setWidth 32).ctz.setWidth 64)
def bcRegs6 : Reg64s := bcRegs5.set64 .r11 (((bcRegs5.get64 .rcx).setWidth 32).clz.setWidth 64)
def bcRegs7 : Reg64s := bcRegs6.set64 .r12 (((bcRegs6.get64 .rcx).setWidth 32).cpop.setWidth 64)
def bcRegs9 : Reg64s := bcRegs7.set64 .r14
  (Model.Narrow.mergeLow16 (bcRegs7.get64 .r14) ((bcRegs7.get64 .rcx).setWidth 16).ctz)
def bcRegs10 : Reg64s := bcRegs9.set64 .r15
  (Model.Narrow.mergeLow16 (bcRegs9.get64 .r15) ((bcRegs9.get64 .rcx).setWidth 16).clz)
def bcRegs11 : Reg64s := bcRegs10.set64 .rbp
  (Model.Narrow.mergeLow16 (bcRegs10.get64 .rbp) ((bcRegs10.get64 .rcx).setWidth 16).cpop)
def bcRegs13 : Reg64s :=
  bcRegs11.set64 .rax (BitVec.ofInt 64 (Int.ofBytes (bcBytes.extract 0 8))).ctz
def bcRegs14 : Reg64s :=
  bcRegs13.set64 .rbx (BitVec.ofInt 64 (Int.ofBytes (bcBytes.extract 8 16))).clz
def bcRegs15 : Reg64s :=
  bcRegs14.set64 .r8 (BitVec.ofInt 64 (Int.ofBytes (bcBytes.extract 8 16))).cpop
def bcRegs16 : Reg64s := bcRegs15.set64 .r9
  (BitVec.ofNat 64 (64 - 1) - (BitVec.ofInt 64 (Int.ofBytes (bcBytes.extract 8 16))).clz)
def bcRegs17 : Reg64s :=
  bcRegs16.set64 .r10 ((BitVec.ofInt 32 (Int.ofBytes (bcBytes.extract 2 6))).ctz.setWidth 64)
def bcRegs18 : Reg64s :=
  bcRegs17.set64 .r11 ((BitVec.ofInt 32 (Int.ofBytes (bcBytes.extract 4 8))).clz.setWidth 64)
def bcRegs19 : Reg64s :=
  bcRegs18.set64 .r12 ((BitVec.ofInt 32 (Int.ofBytes (bcBytes.extract 2 6))).cpop.setWidth 64)
def bcRegs20 : Reg64s := bcRegs19.set64 .r13 ((BitVec.ofNat 32 (32 - 1) -
  (BitVec.ofInt 32 (Int.ofBytes (bcBytes.extract 12 16))).clz).setWidth 64)
def bcRegs21 : Reg64s :=
  bcRegs20.set (.low .r14 .W16) (BitVec.ofInt 16 (Int.ofBytes (bcBytes.extract 0 2))).ctz
def bcRegs22 : Reg64s :=
  bcRegs21.set (.low .r15 .W16) (BitVec.ofInt 16 (Int.ofBytes (bcBytes.extract 14 16))).clz
def bcRegs23 : Reg64s :=
  bcRegs22.set (.low .rbp .W16) (BitVec.ofInt 16 (Int.ofBytes (bcBytes.extract 1 3))).cpop
def bcRegs24 : Reg64s := bcRegs23.set (.low .rax .W16)
  (BitVec.ofNat 16 (16 - 1) - (BitVec.ofInt 16 (Int.ofBytes (bcBytes.extract 14 16))).clz)


/-- The register phase (steps 0-11): rax = 12, rbx = 8, r8 = 5 (rcx), r10 = 12, r11 = 19,
r12 = 1 (ecx), the low words of r14, r15, rbp = 12, 3, 1 (cx) over their old upper bits; r9, r13
and rax unchanged by the three `bsr` with a zero source. -/
theorem bcRegs11_vals : bcRegs11.get64 .rax = 12 ∧ bcRegs11.get64 .rbx = 8 ∧
    bcRegs11.get64 .r8 = 5 ∧ bcRegs11.get64 .r9 = 0x9999999999999999 ∧
    bcRegs11.get64 .r10 = 12 ∧ bcRegs11.get64 .r11 = 19 ∧ bcRegs11.get64 .r12 = 1 ∧
    bcRegs11.get64 .r13 = 0xDDDDDDDDDDDDDDDD ∧ bcRegs11.get64 .r14 = 0xEEEEEEEEEEEE000C ∧
    bcRegs11.get64 .r15 = 0xFFFFFFFFFFFF0003 ∧ bcRegs11.get64 .rbp = 0x5555555555550001 := by
  decide +kernel

section
attribute [local instance] bitCountRunHost

/-- The post of the run: the values the memory phase computes (as on hardware), at directive 24. -/
def bitCountRunPost (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 14 ∧ s.data.regs.get64 .rbx = 1 ∧ s.data.regs.get64 .r8 = 3 ∧
    s.data.regs.get64 .r9 = 62 ∧ s.data.regs.get64 .r10 = 0 ∧ s.data.regs.get64 .r11 = 7 ∧
    s.data.regs.get64 .r12 = 16 ∧ s.data.regs.get64 .r13 = 30 ∧
    s.data.regs.get64 .r14 = 0xEEEEEEEEEEEE0008 ∧ s.data.regs.get64 .r15 = 0xFFFFFFFFFFFF0001 ∧
    s.data.regs.get64 .rbp = 0x555555555555000A ∧ s.pc = Host.addrOf 24

theorem bitCountRun_encodable : Encodable Enc.enc (fun _ => {}) :=
  bitCountRunImage.encodable bitCountRun_wf bitCountRunImage_check

theorem bitCountRunHost_progIn : ProgIn S_ext Host.prog := bitCountRunProg_progIn

private theorem bc_next (k : Nat) (hk : k ≤ 23) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem bc_canonical (k : Nat) (hk : k ≤ 24) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startBitCount : MachineState := ⟨{ regs := bcRegs0, dmem := bcMem }, Host.addrOf 0⟩

theorem bitCountRun_end :
    bitCountRunImage.base + (bitCountRunImage.exeProg.map (·.size)).sum = 0x401083 := by
  decide +kernel

/-- No code byte is in `bcMem` (0x600000-0x60000f). -/
theorem bcMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints bcMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt bitCountRun_wf bitCountRun_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [bcBytes] at h2
    omega

/-- `R` holds for `startBitCount`. -/
theorem startBitCount_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBitCount σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bitCountRun_encodable
    (bitCountRunImage.codeConsistent bitCountRun_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [bcBytes] at h
      exact canonical_of_lt (by omega))
    (bc_canonical 0 (by omega)) (bcMem_codeDisjoint _)

/-- The state after step `k`: registers `rs`, the data memory unchanged, at directive `k`. -/
private def AtK (rs : Reg64s) (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = rs ∧ s.data.dmem = bcMem ∧ s.pc = Host.addrOf k

private theorem atK_intro {d : MachineData} {pc : Int64} {rs : Reg64s} {k : Nat} (hk : k ≤ 24)
    (hr : d.regs = rs) (hm : d.dmem = bcMem) (hpc : pc = Host.addrOf k)
    (hsp : rs.get64 .rsp = 0) : AtK rs k ⟨d, pc⟩ ∧ CanonSucc ⟨d, pc⟩ :=
  ⟨⟨hr, hm, hpc⟩, by rw [hpc]; exact bc_canonical k hk,
    by show Canonical (rspOf d); rw [rspOf, hr, hsp]; decide +kernel⟩

private theorem bcRegs24_post {s : MachineState} (hr : s.data.regs = bcRegs24)
    (hp : s.pc = Host.addrOf 24) : bitCountRunPost s := by
  simp only [bitCountRunPost, hr, hp, and_true]
  decide +kernel

/-- Kraken: the 24 instructions of `bitCountRunProg` from `startBitCount` reach
`bitCountRunPost`, for every choice of the undefined flags. -/
theorem bitCountRun_steps : Eventually step1C bitCountRunPost startBitCount := by
  refine .step _ (AtK bcRegs1 1) ?_ fun s ⟨hr1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, tzcnt64_instrEffect]
    intro st
    exact atK_intro (by omega) (rfl) rfl (bc_next 0 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs2 2) ?_ fun s ⟨hr2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1, lzcnt64_instrEffect]
    intro st
    exact atK_intro (by omega) (by rw [hr1]; rfl) hm1 (bc_next 1 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs3 3) ?_ fun s ⟨hr3, hm3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 2) rfl hp2, popcnt64_instrEffect]
    exact atK_intro (by omega) (by rw [hr2]; rfl) hm2 (bc_next 2 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs3 4) ?_ fun s ⟨hr4, hm4, hp4⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 3) rfl hp3, bsr64_instrEffect]
    intro st
    split
    · exact atK_intro (by omega) hr3 hm3 (bc_next 3 (by omega)) (by decide +kernel)
    · rename_i h; exact absurd h (by rw [hr3]; decide +kernel)
  refine .step _ (AtK bcRegs5 5) ?_ fun s ⟨hr5, hm5, hp5⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 4) rfl hp4, tzcnt32_instrEffect]
    intro st
    exact atK_intro (by omega) (by rw [hr4]; rfl) hm4 (bc_next 4 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs6 6) ?_ fun s ⟨hr6, hm6, hp6⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 5) rfl hp5, lzcnt32_instrEffect]
    intro st
    exact atK_intro (by omega) (by rw [hr5]; rfl) hm5 (bc_next 5 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs7 7) ?_ fun s ⟨hr7, hm7, hp7⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 6) rfl hp6, popcnt32_instrEffect]
    exact atK_intro (by omega) (by rw [hr6]; rfl) hm6 (bc_next 6 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs7 8) ?_ fun s ⟨hr8, hm8, hp8⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 7) rfl hp7, bsr32_instrEffect]
    intro st
    split
    · exact atK_intro (by omega) hr7 hm7 (bc_next 7 (by omega)) (by decide +kernel)
    · rename_i h; exact absurd h (by rw [hr7]; decide +kernel)
  refine .step _ (AtK bcRegs9 9) ?_ fun s ⟨hr9, hm9, hp9⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 8) rfl hp8, tzcnt16_instrEffect]
    intro st
    exact atK_intro (by omega) (by rw [hr8]; rfl) hm8 (bc_next 8 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs10 10) ?_ fun s ⟨hr10, hm10, hp10⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 9) rfl hp9, lzcnt16_instrEffect]
    intro st
    exact atK_intro (by omega) (by rw [hr9]; rfl) hm9 (bc_next 9 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs11 11) ?_ fun s ⟨hr11, hm11, hp11⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 10) rfl hp10, popcnt16_instrEffect]
    exact atK_intro (by omega) (by rw [hr10]; rfl) hm10 (bc_next 10 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs11 12) ?_ fun s ⟨hr12, hm12, hp12⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 11) rfl hp11, bsr16_instrEffect]
    intro st
    split
    · exact atK_intro (by omega) hr11 hm11 (bc_next 11 (by omega)) (by decide +kernel)
    · rename_i h; exact absurd h (by rw [hr11]; decide +kernel)
  refine .step _ (AtK bcRegs13 13) ?_ fun s ⟨hr13, hm13, hp13⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 12) rfl hp12, tzcntM64_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0)
        ⟨Host.addrOf 12, Host.addrOf 12 + Int64.ofNat (Host.layout.instrSize 12)⟩ =
        0x600000#64 by rw [hr12]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 0 8) (by rw [hm12]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr12]; rfl) hm12 (bc_next 12 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs14 14) ?_ fun s ⟨hr14, hm14, hp14⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 13) rfl hp13, lzcntM64_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W64⟩) (.int64 0)
        ⟨Host.addrOf 13, Host.addrOf 13 + Int64.ofNat (Host.layout.instrSize 13)⟩ =
        0x600008#64 by rw [hr13]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 8 16) (by rw [hm13]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr13]; rfl) hm13 (bc_next 13 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs15 15) ?_ fun s ⟨hr15, hm15, hp15⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 14) rfl hp14, popcntM64_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 8)
        ⟨Host.addrOf 14, Host.addrOf 14 + Int64.ofNat (Host.layout.instrSize 14)⟩ =
        0x600008#64 by rw [hr14]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 8 16) (by rw [hm14]; bc_mem_eval) ?_
    exact atK_intro (by omega) (by rw [hr14]; rfl) hm14 (bc_next 14 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs16 16) ?_ fun s ⟨hr16, hm16, hp16⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 15) rfl hp15, bsrM64_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W32⟩) (.int64 4)
        ⟨Host.addrOf 15, Host.addrOf 15 + Int64.ofNat (Host.layout.instrSize 15)⟩ =
        0x600008#64 by rw [hr15]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 8 16) (by rw [hm15]; bc_mem_eval) ?_
    intro st
    split
    · rename_i h; exact absurd h (by decide +kernel)
    · exact atK_intro (by omega) (by rw [hr15]; rfl) hm15 (bc_next 15 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs17 17) ?_ fun s ⟨hr17, hm17, hp17⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 16) rfl hp16, tzcntM32_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 2)
        ⟨Host.addrOf 16, Host.addrOf 16 + Int64.ofNat (Host.layout.instrSize 16)⟩ =
        0x600002#64 by rw [hr16]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 2 6) (by rw [hm16]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr16]; rfl) hm16 (bc_next 16 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs18 18) ?_ fun s ⟨hr18, hm18, hp18⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 17) rfl hp17, lzcntM32_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W8⟩) (.int64 3)
        ⟨Host.addrOf 17, Host.addrOf 17 + Int64.ofNat (Host.layout.instrSize 17)⟩ =
        0x600004#64 by rw [hr17]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 4 8) (by rw [hm17]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr17]; rfl) hm17 (bc_next 17 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs19 19) ?_ fun s ⟨hr19, hm19, hp19⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 18) rfl hp18, popcntM32_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W16⟩) (.int64 0)
        ⟨Host.addrOf 18, Host.addrOf 18 + Int64.ofNat (Host.layout.instrSize 18)⟩ =
        0x600002#64 by rw [hr18]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 2 6) (by rw [hm18]; bc_mem_eval) ?_
    exact atK_intro (by omega) (by rw [hr18]; rfl) hm18 (bc_next 18 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs20 20) ?_ fun s ⟨hr20, hm20, hp20⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 19) rfl hp19, bsrM32_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 12)
        ⟨Host.addrOf 19, Host.addrOf 19 + Int64.ofNat (Host.layout.instrSize 19)⟩ =
        0x60000c#64 by rw [hr19]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 12 16) (by rw [hm19]; bc_mem_eval) ?_
    intro st
    split
    · rename_i h; exact absurd h (by decide +kernel)
    · exact atK_intro (by omega) (by rw [hr19]; rfl) hm19 (bc_next 19 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs21 21) ?_ fun s ⟨hr21, hm21, hp21⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 20) rfl hp20, tzcntM16_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 0)
        ⟨Host.addrOf 20, Host.addrOf 20 + Int64.ofNat (Host.layout.instrSize 20)⟩ =
        0x600000#64 by rw [hr20]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 0 2) (by rw [hm20]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr20]; rfl) hm20 (bc_next 20 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs22 22) ?_ fun s ⟨hr22, hm22, hp22⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 21) rfl hp21, lzcntM16_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W64⟩) (.int64 6)
        ⟨Host.addrOf 21, Host.addrOf 21 + Int64.ofNat (Host.layout.instrSize 21)⟩ =
        0x60000e#64 by rw [hr21]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 14 16) (by rw [hm21]; bc_mem_eval) ?_
    intro st
    exact atK_intro (by omega) (by rw [hr21]; rfl) hm21 (bc_next 21 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs23 23) ?_ fun s ⟨hr23, hm23, hp23⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 22) rfl hp22, popcntM16_instrEffect]
    rw [show NarrowMem.krAddrIx s.data.regs .rsi (some ⟨.rdi, .W8⟩) (.int64 0)
        ⟨Host.addrOf 22, Host.addrOf 22 + Int64.ofNat (Host.layout.instrSize 22)⟩ =
        0x600001#64 by rw [hr22]; decide +kernel]
    refine load_intro (bs := bcBytes.extract 1 3) (by rw [hm22]; bc_mem_eval) ?_
    exact atK_intro (by omega) (by rw [hr22]; rfl) hm22 (bc_next 22 (by omega)) (by decide +kernel)
  refine .step _ (AtK bcRegs24 24) ?_ fun s ⟨hr, _, hp⟩ => .done _ (bcRegs24_post hr hp)
  unfold step1C
  rw [step1_eq_instrEffect (k := 23) rfl hp23, bsrM16_instrEffect]
  rw [show NarrowMem.krAddrIx s.data.regs .rsi none (.int64 14)
      ⟨Host.addrOf 23, Host.addrOf 23 + Int64.ofNat (Host.layout.instrSize 23)⟩ =
      0x60000e#64 by rw [hr23]; decide +kernel]
  refine load_intro (bs := bcBytes.extract 14 16) (by rw [hm23]; bc_mem_eval) ?_
  intro st
  split
  · rename_i h; exact absurd h (by decide +kernel)
  · exact atK_intro (by omega) (by rw [hr23]; rfl) hm23 (bc_next 23 (by omega)) (by decide +kernel)

end

/-- `headline_ext` on `bitCountRunHost` from `startBitCount`: a model run of at least one step to
a state `R`-related to a Kraken state with the values of `bitCountRunPost`. -/
theorem headline_ext_bitCountRun_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := bitCountRunHost
    ∃ σ, R Enc.enc (fun _ => {}) startBitCount σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ bitCountRunPost s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := bitCountRunHost
  obtain ⟨σ, hR⟩ := startBitCount_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBitCount σ _ bitCountRunHost_progIn
      bitCountRun_encodable hR bitCountRun_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBitCount σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Ext
