import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.MemSrc
import KrakenRefinement.Ext.RepWitness

/-!
# Stage S5 (`MemSrc`): non-vacuity of `headline_ext` through every new form (EXTEND-ABC §2.3 (4))

`memSrcHost` lays out `memSrcProg` (`Ext/MemSrc.lean`) at 0x401000 with the bytes the encoder
emits under the default hint (`memSrcImage_check`, by kernel evaluation; the 54 bytes equal GNU
`as` output):

```
0x401000  48 0f 45 06        cmovne rax, [rsi]
0x401004  42 0f 44 4c 86 04  cmove ecx, [rsi + r8*4 + 4]
0x40100a  0f be 56 03        movsx edx, byte [rsi + 3]
0x40100e  42 0f bf 5c 46 04  movsx ebx, word [rsi + r8*2 + 4]
0x401014  48 0f b6 7e 07     movzx rdi, byte [rsi + 7]
0x401019  4c 0f b7 4e 08     movzx r9, word [rsi + 8]
0x40101e  4c 0f af 16        imul r10, [rsi]
0x401022  44 0f af 5e 08     imul r11d, [rsi + 8]
0x401027  4a f7 24 c6        mul qword [rsi + r8*8]
0x40102b  f7 66 0c           mul dword [rsi + 12]
0x40102e  48 f7 2e           imul qword [rsi]
0x401031  42 f7 6c 86 04     imul dword [rsi + r8*4 + 4]
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`memSrcProg_progIn`, from the
classifier), `Encodable` (`memSrc_encodable`), `R` for the start state (`rTotal`, with the 16 data
bytes `msBytes` at 0x600000 outside the code), and a Kraken run through all 12 directives whose
steps are not `False`: `memSrc_run` goes from `startMemSrc` (rsi = 0x600000, r8 = 1, the flags
clear) through each of the 12 pass-1 forms of the batch (`ImulRMI64/32` run in
`Ext/ImulRmiWitness.lean`), each loading its operand from `msMem` (`load_at`), with `cmovne`
taken (the 8 bytes replace rax) and `cmove` not taken (ecx is still written: rcx's upper
half is cleared), for every choice of the flags `mul`/`imul` leave undefined, and ends at
directive 12 with the registers `msRegs 12`. The values were computed independently (Python) from
the x86 definitions of the instructions. `headline_ext_memSrc_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.MemSrc
  KrakenRefinement.Sim.Rep

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `memSrcProg` under the default hint. -/
def memSrcBytes : List (List Nat) :=
  [[0x48, 0x0F, 0x45, 0x06], [0x42, 0x0F, 0x44, 0x4C, 0x86, 0x04], [0x0F, 0xBE, 0x56, 0x03],
   [0x42, 0x0F, 0xBF, 0x5C, 0x46, 0x04], [0x48, 0x0F, 0xB6, 0x7E, 0x07],
   [0x4C, 0x0F, 0xB7, 0x4E, 0x08], [0x4C, 0x0F, 0xAF, 0x16], [0x44, 0x0F, 0xAF, 0x5E, 0x08],
   [0x4A, 0xF7, 0x24, 0xC6], [0xF7, 0x66, 0x0C], [0x48, 0xF7, 0x2E],
   [0x42, 0xF7, 0x6C, 0x86, 0x04]]

/-- `memSrcProg` at 0x401000, no GOT. -/
def memSrcImage : Image := ⟨0x401000, memSrcProg, memSrcBytes, []⟩

theorem memSrc_wf : memSrcImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem memSrcImage_check : memSrcImage.check = true := by decide +kernel

/-- The `Host` of `memSrcProg`. -/
@[instance_reducible] def memSrcHost : Host := memSrcImage.host memSrc_wf

/-- The 16 data bytes. -/
def msBytes : List UInt8 :=
  [0x81, 0x02, 0x03, 0xF4, 0x85, 0x86, 0x07, 0x88, 0x09, 0x8A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10]

/-- The data memory of `startMemSrc`: `msBytes` at 0x600000. -/
def msMem : DataMem := msBytes.At (0x600000 : BitVec 64)

/-- `msMem` read at `0x600000 + o`, `n` bytes. -/
local macro "ms_mem" : tactic => `(tactic| (
  simp (disch := decide) only [msMem, msBytes, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel))

theorem msMem_0_8 : Mem.loadBytes msMem 0x600000#64 8 =
    some [0x81, 0x02, 0x03, 0xF4, 0x85, 0x86, 0x07, 0x88] := by
  ms_mem

theorem msMem_3_1 : Mem.loadBytes msMem 0x600003#64 1 = some [0xF4] := by
  ms_mem

theorem msMem_6_2 : Mem.loadBytes msMem 0x600006#64 2 = some [0x07, 0x88] := by
  ms_mem

theorem msMem_7_1 : Mem.loadBytes msMem 0x600007#64 1 = some [0x88] := by
  ms_mem

theorem msMem_8_2 : Mem.loadBytes msMem 0x600008#64 2 = some [0x09, 0x8A] := by
  ms_mem

theorem msMem_8_4 : Mem.loadBytes msMem 0x600008#64 4 = some [0x09, 0x8A, 0x0B, 0x0C] := by
  ms_mem

theorem msMem_8_8 : Mem.loadBytes msMem 0x600008#64 8 =
    some [0x09, 0x8A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10] := by
  ms_mem

theorem msMem_12_4 : Mem.loadBytes msMem 0x60000C#64 4 = some [0x0D, 0x0E, 0x0F, 0x10] := by
  ms_mem

/-- `load_intro` at an address given by an equation. -/
theorem load_at {d : MachineData} {a a' : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (ha : a = a') (hl : Mem.loadBytes d.dmem a' w.bytes = some bs)
    (h : (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P) : (d.load a w ret).All P := by
  subst ha
  exact load_intro hl h

/-- The general registers before directive `k` of the run (`k ≤ 12`). -/
def msRegs : Nat → Reg64s

  | 0 => { rcx := 0xFFFFFFFF00000005, rdx := 0xAAAA, rbx := 0xBBBB, rsi := 0x600000, rdi := 0xDDDD,
           r8 := 0x1, r9 := 0x9999, r10 := 0x3, r11 := 0xFFFFFFFF00000002 }
  | 1 => { rax := 0x88078685F4030281, rcx := 0xFFFFFFFF00000005, rdx := 0xAAAA, rbx := 0xBBBB,
           rsi := 0x600000, rdi := 0xDDDD, r8 := 0x1, r9 := 0x9999, r10 := 0x3,
           r11 := 0xFFFFFFFF00000002 }
  | 2 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xAAAA, rbx := 0xBBBB, rsi := 0x600000,
           rdi := 0xDDDD, r8 := 0x1, r9 := 0x9999, r10 := 0x3, r11 := 0xFFFFFFFF00000002 }
  | 3 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xBBBB, rsi := 0x600000,
           rdi := 0xDDDD, r8 := 0x1, r9 := 0x9999, r10 := 0x3, r11 := 0xFFFFFFFF00000002 }
  | 4 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0xDDDD, r8 := 0x1, r9 := 0x9999, r10 := 0x3,
           r11 := 0xFFFFFFFF00000002 }
  | 5 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x9999, r10 := 0x3,
           r11 := 0xFFFFFFFF00000002 }
  | 6 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x3,
           r11 := 0xFFFFFFFF00000002 }
  | 7 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783,
           r11 := 0xFFFFFFFF00000002 }
  | 8 => { rax := 0x88078685F4030281, rcx := 0x5, rdx := 0xFFFFFFF4, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783,
           r11 := 0x18171412 }
  | 9 => { rax := 0xA9D2BF0B5AFFA089, rcx := 0x5, rdx := 0x8887850993D2074, rbx := 0xFFFF8807,
           rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783,
           r11 := 0x18171412 }
  | 10 => { rax := 0x91C9A4F5, rcx := 0x5, rdx := 0x5B55401, rbx := 0xFFFF8807, rsi := 0x600000,
            rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783, r11 := 0x18171412 }
  | 11 => { rax := 0x7FC3D94C7CC50975, rcx := 0x5, rdx := 0xFFFFFFFFBBADC3CC, rbx := 0xFFFF8807,
            rsi := 0x600000, rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783,
            r11 := 0x18171412 }
  | _ => { rax := 0x7E0D671D, rcx := 0x5, rdx := 0x5DEDC2F, rbx := 0xFFFF8807, rsi := 0x600000,
           rdi := 0x88, r8 := 0x1, r9 := 0x8A09, r10 := 0x98169391DC090783, r11 := 0x18171412 }

section
attribute [local instance] memSrcHost

/-- Kraken's start state, at directive 0. -/
def startMemSrc : MachineState := ⟨{ regs := msRegs 0, dmem := msMem }, Host.addrOf 0⟩

theorem memSrc_end : memSrcImage.base + (memSrcImage.exeProg.map (·.size)).sum = 0x401036 := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem msMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt memSrc_wf memSrc_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem memSrc_encodable : Encodable Enc.enc (fun _ => {}) :=
  memSrcImage.encodable memSrc_wf memSrcImage_check

theorem memSrcHost_progIn : ProgIn S_ext Host.prog := memSrcProg_progIn

private theorem ms_prog_0 :
    Host.prog[0]? = some (.instr
      (.regular .W64 .W64 (.cmovcc .nz (.low .rax .W64) (.mem (mRsi 0)))) : Directive) := rfl

private theorem ms_prog_1 :
    Host.prog[1]? = some (.instr
      (.regular .W64 .W32 (.cmovcc .z (.low .rcx .W32) (.mem (mRsiR8 .W32 4)))) : Directive) := rfl

private theorem ms_prog_2 :
    Host.prog[2]? = some (.instr
      (.regular .W64 .W32 (.movsx (.reg (.low .rdx .W32))
        (.mem (mRsi 3) : RegOrMem .W8))) : Directive) := rfl

private theorem ms_prog_3 :
    Host.prog[3]? = some (.instr
      (.regular .W64 .W32 (.movsx (.reg (.low .rbx .W32))
        (.mem (mRsiR8 .W16 4) : RegOrMem .W16))) : Directive) := rfl

private theorem ms_prog_4 :
    Host.prog[4]? = some (.instr
      (.regular .W64 .W64 (.movzx (.reg (.low .rdi .W64))
        (.mem (mRsi 7) : RegOrMem .W8))) : Directive) := rfl

private theorem ms_prog_5 :
    Host.prog[5]? = some (.instr
      (.regular .W64 .W64 (.movzx (.reg (.low .r9 .W64))
        (.mem (mRsi 8) : RegOrMem .W16))) : Directive) := rfl

private theorem ms_prog_6 :
    Host.prog[6]? = some (.instr
      (.regular .W64 .W64 (.imul none (.reg (.low .r10 .W64))
        (.regOrMem (.mem (mRsi 0))))) : Directive) := rfl

private theorem ms_prog_7 :
    Host.prog[7]? = some (.instr
      (.regular .W64 .W32 (.imul none (.reg (.low .r11 .W32))
        (.regOrMem (.mem (mRsi 8))))) : Directive) := rfl

private theorem ms_prog_8 :
    Host.prog[8]? = some (.instr
      (.regular .W64 .W64 (.mul (.mem (mRsiR8 .W64 0)))) : Directive) := rfl

private theorem ms_prog_9 :
    Host.prog[9]? = some (.instr (.regular .W64 .W32 (.mul (.mem (mRsi 12)))) : Directive) := rfl

private theorem ms_prog_10 :
    Host.prog[10]? = some (.instr (.regular .W64 .W64 (.imul1 (.mem (mRsi 0)))) : Directive) := rfl

private theorem ms_prog_11 :
    Host.prog[11]? = some (.instr
      (.regular .W64 .W32 (.imul1 (.mem (mRsiR8 .W32 4)))) : Directive) := rfl

private theorem ms_next (k : Nat) (hk : k ≤ 11) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem ms_canonical (k : Nat) (hk : k ≤ 12) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startMemSrc`. -/
theorem startMemSrc_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startMemSrc σ :=
  rTotal Enc.enc (fun _ => {}) _ hne memSrc_encodable (memSrcImage.codeConsistent memSrc_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (ms_canonical 0 (by omega)) (msMem_codeDisjoint _)

/-- Before directive `k`: the registers `msRegs k`, the data memory `msMem`, the flags clear
while `k ≤ 1` (the two `cmovcc` read them). -/
def msAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = msRegs k ∧ s.data.dmem = msMem ∧
    (k ≤ 1 → s.data.status = ⟨false, false, false, false, false, false⟩) ∧
    s.pc = Host.addrOf k

/-- The post of directive `k`, from its parts. The run's steps close their goal with it, which
keeps the unifier from comparing the updated state with the old one field by field (that
comparison unfolds the products of `imul`/`mul` on literals). -/
private theorem ms_post {k : Nat} (hk : k ≤ 11) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = msRegs (k + 1))
    (hm : dm = msMem) (hs : k + 1 ≤ 1 → st = ⟨false, false, false, false, false, false⟩)
    (hrsp : Canonical ((msRegs (k + 1)).get64 .rsp)) :
    msAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, hs, ms_next k hk⟩, ?_, hrsp⟩
  rw [ms_next k hk]
  exact ms_canonical (k + 1) (by omega)

/-- One directive `k` of the run, `msAt k` to `msAt (k + 1)`: the operand loaded from `msMem` at
`a` by `l`, then `u` undefined flags. -/
local macro "ms_step" k:num p:ident eff:ident a:term "," l:ident u:num : tactic => `(tactic| (
  intro s ⟨hr, hm, hs, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect $p hp, $eff:ident]
  refine load_at (a' := $a)
    (by first | (rw [addrM, hr]; decide +kernel) | (rw [hr]; decide +kernel))
    (by rw [hm]; exact $l) ?_
  iterate $u intro _
  refine ms_post (k := $k) (by omega) rfl ?_ hm ?_ (by decide +kernel)
  · first | (rw [hr, hs (by omega)]; decide +kernel) | (rw [hr]; decide +kernel)
  · intro hk
    first | exact hs (by omega) | omega))

/-- Directive 0, `cmovne rax, [rsi]`. -/
theorem ms_step_0 : ∀ s, msAt 0 s → step1C s (msAt 1) := by
  ms_step 0 ms_prog_0 cmovM64_instrEffect 0x600000#64, msMem_0_8 0

/-- Directive 1, `cmove ecx, [rsi+r8*4+4]`. -/
theorem ms_step_1 : ∀ s, msAt 1 s → step1C s (msAt 2) := by
  ms_step 1 ms_prog_1 cmovM32_instrEffect 0x600008#64, msMem_8_4 0

/-- Directive 2, `movsx edx, byte [rsi+3]`. -/
theorem ms_step_2 : ∀ s, msAt 2 s → step1C s (msAt 3) := by
  ms_step 2 ms_prog_2 movsxM32_instrEffect 0x600003#64, msMem_3_1 0

/-- Directive 3, `movsx ebx, word [rsi+r8*2+4]`. -/
theorem ms_step_3 : ∀ s, msAt 3 s → step1C s (msAt 4) := by
  ms_step 3 ms_prog_3 movsxM32_instrEffect 0x600006#64, msMem_6_2 0

/-- Directive 4, `movzx rdi, byte [rsi+7]`. -/
theorem ms_step_4 : ∀ s, msAt 4 s → step1C s (msAt 5) := by
  ms_step 4 ms_prog_4 movzxM64_instrEffect 0x600007#64, msMem_7_1 0

/-- Directive 5, `movzx r9, word [rsi+8]`. -/
theorem ms_step_5 : ∀ s, msAt 5 s → step1C s (msAt 6) := by
  ms_step 5 ms_prog_5 movzxM64_instrEffect 0x600008#64, msMem_8_2 0

/-- Directive 6, `imul r10, [rsi]`. -/
theorem ms_step_6 : ∀ s, msAt 6 s → step1C s (msAt 7) := by
  ms_step 6 ms_prog_6 imulRM64_instrEffect 0x600000#64, msMem_0_8 4

/-- Directive 7, `imul r11d, [rsi+8]`. -/
theorem ms_step_7 : ∀ s, msAt 7 s → step1C s (msAt 8) := by
  ms_step 7 ms_prog_7 imulRM32_instrEffect 0x600008#64, msMem_8_4 4

/-- Directive 8, `mul qword [rsi+r8*8]`. -/
theorem ms_step_8 : ∀ s, msAt 8 s → step1C s (msAt 9) := by
  ms_step 8 ms_prog_8 mulM64_instrEffect 0x600008#64, msMem_8_8 4

/-- Directive 9, `mul dword [rsi+12]`. -/
theorem ms_step_9 : ∀ s, msAt 9 s → step1C s (msAt 10) := by
  ms_step 9 ms_prog_9 mulM32_instrEffect 0x60000C#64, msMem_12_4 4

/-- Directive 10, `imul qword [rsi]`. -/
theorem ms_step_10 : ∀ s, msAt 10 s → step1C s (msAt 11) := by
  ms_step 10 ms_prog_10 imul1M64_instrEffect 0x600000#64, msMem_0_8 4

/-- Directive 11, `imul dword [rsi+r8*4+4]`. -/
theorem ms_step_11 : ∀ s, msAt 11 s → step1C s (msAt 12) := by
  ms_step 11 ms_prog_11 imul1M32_instrEffect 0x600008#64, msMem_8_4 4

/-- Kraken: from `startMemSrc`, the 12 directives reach `msAt 12`. -/
theorem memSrc_run : Eventually step1C (msAt 12) startMemSrc :=
  .step _ _ (ms_step_0 _ ⟨rfl, rfl, fun _ => rfl, rfl⟩) fun s h =>
  .step _ _ (ms_step_1 s h) fun s h =>
  .step _ _ (ms_step_2 s h) fun s h =>
  .step _ _ (ms_step_3 s h) fun s h =>
  .step _ _ (ms_step_4 s h) fun s h =>
  .step _ _ (ms_step_5 s h) fun s h =>
  .step _ _ (ms_step_6 s h) fun s h =>
  .step _ _ (ms_step_7 s h) fun s h =>
  .step _ _ (ms_step_8 s h) fun s h =>
  .step _ _ (ms_step_9 s h) fun s h =>
  .step _ _ (ms_step_10 s h) fun s h =>
  .step _ _ (ms_step_11 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `memSrcHost` from `startMemSrc`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 12 with the registers `msRegs 12`. -/
theorem headline_ext_memSrc_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := memSrcHost
    ∃ σ, R Enc.enc (fun _ => {}) startMemSrc σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = msRegs 12 ∧
        s'.pc = Host.addrOf 12 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := memSrcHost
  obtain ⟨σ, hR⟩ := startMemSrc_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, -, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMemSrc σ _ memSrcHost_progIn memSrc_encodable hR
      memSrc_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMemSrc σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
