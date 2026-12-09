import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.AddrAny
import KrakenRefinement.Ext.MemSrcWitness

/-!
# Stage S7 (`AddrAny`): non-vacuity of `headline_ext` through the new addressing modes

`addrAnyHost` lays out `aaProg` at 0x401000 with the bytes the encoder emits under the default
hint (`aaImage_check`, by kernel evaluation; the 52 bytes equal GNU `as` output):

```
0x401000  48 8b 05 f9 ef 1f 00        mov rax, [rip + 0x1feff9]     (rip-relative: 0x600000)
0x401007  48 8b 1c cd 10 00 00 00     mov rbx, [rcx*8 + 0x10]       (base-less, index only)
0x40100f  8b 14 25 04 00 60 00        mov edx, [0x600004]           (base-less, absolute)
0x401016  67 48 0f be 77 03           movsx rsi, byte [edi + 3]     (address size 32)
0x40101c  80 3d e0 ef 1f 00 07        cmp byte [rip + 0x1fefe0], 7  (rip-relative, imm8 after)
0x401023  67 8b 2c 3d 08 00 00 00     mov ebp, [edi*1 + 8]          (address size 32, index only)
0x40102b  f3 48 0f bc 05 cd ef 1f 00  tzcnt rax, [rip + 0x1fefcd]   (rip-relative bit count)
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`aaProg_progIn`, from the
classifier), `Encodable` (`aa_encodable`), `R` for the start state (`rTotal`, with the 16 data
bytes `msBytes` of `Ext/MemSrcWitness.lean` at 0x600000 outside the code), and a Kraken run
through the seven directives whose steps are not `False`: `aa_run` goes from `startAA`
(rcx = 0xbffff, rdi = 0xffffffff00600000) through each directive, each loading its operand from
`msMem` (`load_at`). The rip-relative load reads at the end of its instruction (0x401007) plus
the displacement, 0x600000; the index-only load at 8 * 0xbffff + 0x10 = 0x600008; the
address-size-32 load at the low 32 bits of rdi plus 3, 0x600003 (the upper half of rdi is
dropped). The `cmp` (cell `CmpMI8Any`, new at stage S7) reads at the end of its instruction
(0x401023, after the immediate byte) plus the displacement, 0x600003, and changes only the flags
(`aaAt 5` fixes them: `aaFlags5`, those of 0xf4 - 7).
The base-less address-size-32 load (cell `MovLoad32AAny`, ModRM r/m 100 + SIB base 101, index
rdi, scale 1) reads at the low 32 bits of rdi + 8, 0x600008. The `tzcnt` (cell `TzcntRM64Any`)
reads the 8 bytes at the end of its instruction (0x401034) plus the displacement, 0x600001
(0x0988078685f40302), and writes its trailing-zero count 1 to rax, for every choice of the
undefined flags. The run ends at directive 7 with the registers `aaRegs 7`, computed
independently (Python) from the x86 definitions.
`headline_ext_addrAny_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.AddrAny
  KrakenRefinement.Sim.Rep KrakenRefinement.Sim.AddrAny.Classify KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- The seven witness directives: rip-relative, index-only, absolute, address size 32,
rip-relative with an immediate, base-less at address size 32, a rip-relative bit count. -/
def aaProg : Program :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
     (.regOrMem (.mem ⟨some .rip, none, .int64 0x1FEFF9⟩)))),
   .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64))
     (.regOrMem (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩)))),
   .instr (.regular .W64 .W32 (.mov (.reg (.low .rdx .W32))
     (.regOrMem (.mem ⟨none, none, .int64 0x600004⟩)))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .rsi .W64))
     (.mem ⟨some (.reg .rdi), none, .int64 3⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W8 (.cmp (.mem ⟨some .rip, none, .int64 0x1FEFE0⟩) (.imm (.int64 7)))),
   .instr (.regular .W32 .W32 (.mov (.reg (.low .rbp .W32))
     (.regOrMem (.mem ⟨none, some ⟨.rdi, .W8⟩, .int64 8⟩)))),
   .instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.mem ⟨some .rip, none, .int64 0x1FEFCD⟩)))]

theorem aaProg_classified : allInstrs addrAnyB aaProg = true := by decide +kernel

theorem aaProg_progIn : ProgIn S_ext aaProg := progIn_ext_of_addrAny aaProg_classified

/-- The bytes of each directive of `aaProg` under the default hint. -/
def aaBytes : List (List Nat) :=
  [[0x48, 0x8B, 0x05, 0xF9, 0xEF, 0x1F, 0x00], [0x48, 0x8B, 0x1C, 0xCD, 0x10, 0x00, 0x00, 0x00],
   [0x8B, 0x14, 0x25, 0x04, 0x00, 0x60, 0x00], [0x67, 0x48, 0x0F, 0xBE, 0x77, 0x03],
   [0x80, 0x3D, 0xE0, 0xEF, 0x1F, 0x00, 0x07], [0x67, 0x8B, 0x2C, 0x3D, 0x08, 0x00, 0x00, 0x00],
   [0xF3, 0x48, 0x0F, 0xBC, 0x05, 0xCD, 0xEF, 0x1F, 0x00]]

/-- `aaProg` at 0x401000, no GOT. -/
def aaImage : Image := ⟨0x401000, aaProg, aaBytes, []⟩

theorem aa_wf : aaImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem aaImage_check : aaImage.check = true := by decide +kernel

/-- The `Host` of `aaProg`. -/
@[instance_reducible] def addrAnyHost : Host := aaImage.host aa_wf

theorem msMem_1_8 : Mem.loadBytes msMem 0x600001#64 8 =
    some [0x02, 0x03, 0xF4, 0x85, 0x86, 0x07, 0x88, 0x09] := by
  simp (disch := decide) only [msMem, msBytes, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel

theorem msMem_4_4 : Mem.loadBytes msMem 0x600004#64 4 = some [0x85, 0x86, 0x07, 0x88] := by
  simp (disch := decide) only [msMem, msBytes, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel

/-- The general registers before directive `k` of the run (`k ≤ 7`). -/
def aaRegs : Nat → Reg64s
  | 0 => { rax := 0xAAAA, rcx := 0xBFFFF, rdx := 0xFFFFFFFFFFFFFFFF, rdi := 0xFFFFFFFF00600000 }
  | 1 => { rax := 0x88078685F4030281, rcx := 0xBFFFF, rdx := 0xFFFFFFFFFFFFFFFF,
           rdi := 0xFFFFFFFF00600000 }
  | 2 => { rax := 0x88078685F4030281, rbx := 0x100F0E0D0C0B8A09, rcx := 0xBFFFF,
           rdx := 0xFFFFFFFFFFFFFFFF, rdi := 0xFFFFFFFF00600000 }
  | 3 => { rax := 0x88078685F4030281, rbx := 0x100F0E0D0C0B8A09, rcx := 0xBFFFF,
           rdx := 0x88078685, rdi := 0xFFFFFFFF00600000 }
  | 4 | 5 => { rax := 0x88078685F4030281, rbx := 0x100F0E0D0C0B8A09, rcx := 0xBFFFF,
               rdx := 0x88078685, rsi := 0xFFFFFFFFFFFFFFF4, rdi := 0xFFFFFFFF00600000 }
  | 6 => { rax := 0x88078685F4030281, rbx := 0x100F0E0D0C0B8A09, rcx := 0xBFFFF,
           rdx := 0x88078685, rsi := 0xFFFFFFFFFFFFFFF4, rdi := 0xFFFFFFFF00600000,
           rbp := 0x0C0B8A09 }
  | _ => { rax := 1, rbx := 0x100F0E0D0C0B8A09, rcx := 0xBFFFF,
           rdx := 0x88078685, rsi := 0xFFFFFFFFFFFFFFF4, rdi := 0xFFFFFFFF00600000,
           rbp := 0x0C0B8A09 }

/-- The flags after `cmp byte [0x600003], 7`: 0xf4 - 7 = 0xed (PF, AF, SF set). -/
def aaFlags5 : StatusFlags :=
  { cf := false, pf := true, af := true, zf := false, sf := true, of := false }

section
attribute [local instance] addrAnyHost

/-- Kraken's start state, at directive 0. -/
def startAA : MachineState := ⟨{ regs := aaRegs 0, dmem := msMem }, Host.addrOf 0⟩

theorem aa_end : aaImage.base + (aaImage.exeProg.map (·.size)).sum = 0x401034 := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem aa_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt aa_wf aa_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem aa_encodable : Encodable Enc.enc (fun _ => {}) :=
  aaImage.encodable aa_wf aaImage_check

theorem aaHost_progIn : ProgIn S_ext Host.prog := aaProg_progIn

private theorem aa_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
      (.regOrMem (.mem ⟨some .rip, none, .int64 0x1FEFF9⟩)))) : Directive) := rfl

private theorem aa_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64))
      (.regOrMem (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩)))) : Directive) := rfl

private theorem aa_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdx .W32))
      (.regOrMem (.mem ⟨none, none, .int64 0x600004⟩)))) : Directive) := rfl

private theorem aa_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W32 .W64 (.movsx (.reg (.low .rsi .W64))
      (.mem ⟨some (.reg .rdi), none, .int64 3⟩ : RegOrMem .W8))) : Directive) := rfl

private theorem aa_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W8 (.cmp (.mem ⟨some .rip, none, .int64 0x1FEFE0⟩)
      (.imm (.int64 7)))) : Directive) := rfl

private theorem aa_prog_5 :
    Host.prog[5]? = some (.instr (.regular .W32 .W32 (.mov (.reg (.low .rbp .W32))
      (.regOrMem (.mem ⟨none, some ⟨.rdi, .W8⟩, .int64 8⟩)))) : Directive) := rfl

private theorem aa_prog_6 :
    Host.prog[6]? = some (.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64)
      (.mem ⟨some .rip, none, .int64 0x1FEFCD⟩))) : Directive) := rfl

private theorem aa_next (k : Nat) (hk : k ≤ 6) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem aa_canonical (k : Nat) (hk : k ≤ 7) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startAA`. -/
theorem startAA_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startAA σ :=
  rTotal Enc.enc (fun _ => {}) _ hne aa_encodable (aaImage.codeConsistent aa_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (aa_canonical 0 (by omega)) (aa_codeDisjoint _)

/-- Before directive `k`: the registers `aaRegs k`, the data memory `msMem`, and before
directive 5 (after the `cmp`) the flags `aaFlags5`. -/
def aaAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = aaRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k ∧
    (k = 5 → s.data.status = aaFlags5)

private theorem aa_post {k : Nat} (hk : k ≤ 6) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = aaRegs (k + 1))
    (hm : dm = msMem) (hs : k + 1 = 5 → st = aaFlags5)
    (hrsp : Canonical ((aaRegs (k + 1)).get64 .rsp)) :
    aaAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧ CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, aa_next k hk, hs⟩, ?_, hrsp⟩
  rw [aa_next k hk]
  exact aa_canonical (k + 1) (by omega)

/-- One directive `k` of the run, `aaAt k` to `aaAt (k + 1)`: the operand loaded from `msMem` at
`a` by `l`, then `u` undefined flags. -/
local macro "aa_step" k:num p:ident eff:ident a:term "," l:ident u:num : tactic => `(tactic| (
  rintro s ⟨hr, hm, hp, -⟩
  unfold step1C
  rw [step1_eq_instrEffect $p hp, $eff:ident]
  refine load_at (a' := $a)
    (by first | (simp only [addrMA]; rw [hr]; decide +kernel) | (rw [hr]; decide +kernel))
    (by rw [hm]; exact $l) ?_
  iterate $u intro _
  refine aa_post (k := $k) (by omega) rfl ?_ hm ?_ (by decide +kernel)
  · rw [hr]; decide +kernel
  · intro h
    first | omega | decide +kernel))

/-- Directive 0, `mov rax, [rip + 0x1feff9]`. -/
theorem aa_step_0 : ∀ s, aaAt 0 s → step1C s (aaAt 1) := by
  aa_step 0 aa_prog_0 movLoad64Any_instrEffect 0x600000#64, msMem_0_8 0

/-- Directive 1, `mov rbx, [rcx*8 + 0x10]`. -/
theorem aa_step_1 : ∀ s, aaAt 1 s → step1C s (aaAt 2) := by
  aa_step 1 aa_prog_1 movLoad64Any_instrEffect 0x600008#64, msMem_8_8 0

/-- Directive 2, `mov edx, [0x600004]`. -/
theorem aa_step_2 : ∀ s, aaAt 2 s → step1C s (aaAt 3) := by
  aa_step 2 aa_prog_2 movLoad32Any_instrEffect 0x600004#64, msMem_4_4 0

/-- Directive 3, `movsx rsi, byte [edi + 3]`. -/
theorem aa_step_3 : ∀ s, aaAt 3 s → step1C s (aaAt 4) := by
  aa_step 3 aa_prog_3 movsx8M64AAny_instrEffect 0x600003#64, msMem_3_1 0

/-- Directive 4, `cmp byte [rip + 0x1fefe0], 7` (reads 0x600003; the flags become `aaFlags5`). -/
theorem aa_step_4 : ∀ s, aaAt 4 s → step1C s (aaAt 5) := by
  aa_step 4 aa_prog_4 cmpMI8Any_instrEffect 0x600003#64, msMem_3_1 0

/-- Directive 5, `mov ebp, [edi*1 + 8]` at address size 32, no base (reads 0x600008). -/
theorem aa_step_5 : ∀ s, aaAt 5 s → step1C s (aaAt 6) := by
  aa_step 5 aa_prog_5 movLoad32AAny_instrEffect 0x600008#64, msMem_8_4 0

/-- Directive 6, `tzcnt rax, [rip + 0x1fefcd]` (reads 0x600001; rax becomes 1). -/
theorem aa_step_6 : ∀ s, aaAt 6 s → step1C s (aaAt 7) := by
  aa_step 6 aa_prog_6 tzcntM64Any_instrEffect 0x600001#64, msMem_1_8 1

/-- Kraken: from `startAA`, the seven directives reach `aaAt 7`. -/
theorem aa_run : Eventually step1C (aaAt 7) startAA :=
  .step _ _ (aa_step_0 _ ⟨rfl, rfl, rfl, by decide⟩) fun s h =>
  .step _ _ (aa_step_1 s h) fun s h =>
  .step _ _ (aa_step_2 s h) fun s h =>
  .step _ _ (aa_step_3 s h) fun s h =>
  .step _ _ (aa_step_4 s h) fun s h =>
  .step _ _ (aa_step_5 s h) fun s h =>
  .step _ _ (aa_step_6 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `addrAnyHost` from `startAA`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 7 with the registers `aaRegs 7`. -/
theorem headline_ext_addrAny_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := addrAnyHost
    ∃ σ, R Enc.enc (fun _ => {}) startAA σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = aaRegs 7 ∧
        s'.pc = Host.addrOf 7 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := addrAnyHost
  obtain ⟨σ, hR⟩ := startAA_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, hpc, -⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startAA σ _ aaHost_progIn aa_encodable hR aa_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startAA σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
