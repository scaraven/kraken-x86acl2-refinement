import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.BitCount32
import KrakenRefinement.Ext.AddrAnyWitness

/-!
# Stage T5 pass 3 (`BitCount32`): non-vacuity of `headline_ext` through the bit counts at
address size 32

`bc32Host` lays out `bc32Prog` at 0x401000 with the bytes the encoder emits under the default
hint (`bc32Image_check`, by kernel evaluation; the 38 bytes equal GNU `as` output, the absolute
operand with `addr32`):

```
0x401000  67 f3 48 0f bc 43 f0           tzcnt rax, [ebx - 0x10]       (base, upper half dropped)
0x401007  67 f3 0f bd 14 25 04 00 60 00  lzcnt edx, [0x600004]         (absolute)
0x401011  67 66 f3 0f b8 34 cd 10 00 00 00
                                         popcnt si, [ecx*8 + 0x10]     (index only, wraps)
0x40101c  67 4e 0f bd 0c ad f8 ff ff ff  bsr r9, [r13d*4 - 8]          (index only, REX.X)
```

One directive per operation, each at a width and an operand the address-size-64 forms do not
reach. `bc32_run` is a Kraken run through the four directives from `startBC32` (rbx =
0xffffffff00600011, rcx = 0x1000bffff, r13 = 0xffffffff00180002, nonzero destinations) over the
data bytes `msBytes` at 0x600000 (`Ext/MemSrcWitness.lean`): the `tzcnt` reads the quadword at
the low 32 bits of rbx - 0x10, 0x600001 (0x0988078685f40302: count 1); the `lzcnt` the dword at
0x600004 (0x88078685: count 0, the upper half of rdx cleared); the `popcnt` the word at the low
32 bits of 8 * rcx + 0x10 = 0x800600008, 0x600008 (0x8a09: 5 bits, into the low word of rsi);
the `bsr` the quadword at the low 32 bits of 4 * r13 - 8, 0x600000 (0x88078685f4030281: bit 63).
No step is `False`, for every choice of the undefined flags. `headline_ext_bitCountAny32_witness`
applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.BitCount32
  KrakenRefinement.Sim.Rep KrakenRefinement.Sim.BitCount32.Classify KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- One bit count per operation at address size 32. -/
def bc32Prog : Program :=
  [.instr (.regular .W32 .W64 (.tzcnt (.low .rax .W64)
     (.mem ⟨some (.reg .rbx), none, .int64 (-0x10)⟩))),
   .instr (.regular .W32 .W32 (.lzcnt (.low .rdx .W32) (.mem ⟨none, none, .int64 0x600004⟩))),
   .instr (.regular .W32 .W16 (.popcnt (.low .rsi .W16)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W32 .W64 (.bsr (.low .r9 .W64)
     (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩)))]

theorem bc32Prog_classified : allInstrs bitCountAny32B bc32Prog = true := by decide +kernel

theorem bc32Prog_progIn : ProgIn S_ext bc32Prog := progIn_ext_of_bitCountAny32 bc32Prog_classified

/-- The bytes of each directive of `bc32Prog` under the default hint. -/
def bc32Bytes : List (List Nat) :=
  [[0x67, 0xF3, 0x48, 0x0F, 0xBC, 0x43, 0xF0],
   [0x67, 0xF3, 0x0F, 0xBD, 0x14, 0x25, 0x04, 0x00, 0x60, 0x00],
   [0x67, 0x66, 0xF3, 0x0F, 0xB8, 0x34, 0xCD, 0x10, 0x00, 0x00, 0x00],
   [0x67, 0x4E, 0x0F, 0xBD, 0x0C, 0xAD, 0xF8, 0xFF, 0xFF, 0xFF]]

/-- `bc32Prog` at 0x401000, no GOT. -/
def bc32Image : Image := ⟨0x401000, bc32Prog, bc32Bytes, []⟩

theorem bc32_wf : bc32Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem bc32Image_check : bc32Image.check = true := by decide +kernel

/-- The `Host` of `bc32Prog`. -/
@[instance_reducible] def bc32Host : Host := bc32Image.host bc32_wf

/-- The general registers before directive `k` of the run (`k ≤ 4`). -/
def bc32Regs : Nat → Reg64s
  | 0 => { rax := 0xAAAA, rbx := 0xFFFFFFFF00600011, rcx := 0x1000BFFFF,
           rdx := 0xFFFFFFFFFFFFFFFF, rsi := 0xFFFFFFFFFFFFFFFF, r9 := 0x9999,
           r13 := 0xFFFFFFFF00180002 }
  | 1 => { rax := 1, rbx := 0xFFFFFFFF00600011, rcx := 0x1000BFFFF,
           rdx := 0xFFFFFFFFFFFFFFFF, rsi := 0xFFFFFFFFFFFFFFFF, r9 := 0x9999,
           r13 := 0xFFFFFFFF00180002 }
  | 2 => { rax := 1, rbx := 0xFFFFFFFF00600011, rcx := 0x1000BFFFF,
           rdx := 0, rsi := 0xFFFFFFFFFFFFFFFF, r9 := 0x9999,
           r13 := 0xFFFFFFFF00180002 }
  | 3 => { rax := 1, rbx := 0xFFFFFFFF00600011, rcx := 0x1000BFFFF,
           rdx := 0, rsi := 0xFFFFFFFFFFFF0005, r9 := 0x9999,
           r13 := 0xFFFFFFFF00180002 }
  | _ => { rax := 1, rbx := 0xFFFFFFFF00600011, rcx := 0x1000BFFFF,
           rdx := 0, rsi := 0xFFFFFFFFFFFF0005, r9 := 63,
           r13 := 0xFFFFFFFF00180002 }

section
attribute [local instance] bc32Host

/-- Kraken's start state, at directive 0. -/
def startBC32 : MachineState := ⟨{ regs := bc32Regs 0, dmem := msMem }, Host.addrOf 0⟩

theorem bc32_end : bc32Image.base + (bc32Image.exeProg.map (·.size)).sum = 0x401026 := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem bc32_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt bc32_wf bc32_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem bc32_encodable : Encodable Enc.enc (fun _ => {}) :=
  bc32Image.encodable bc32_wf bc32Image_check

theorem bc32Host_progIn : ProgIn S_ext Host.prog := bc32Prog_progIn

private theorem bc32_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W32 .W64 (.tzcnt (.low .rax .W64)
      (.mem ⟨some (.reg .rbx), none, .int64 (-0x10)⟩))) : Directive) := rfl

private theorem bc32_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W32 .W32 (.lzcnt (.low .rdx .W32)
      (.mem ⟨none, none, .int64 0x600004⟩))) : Directive) := rfl

private theorem bc32_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W32 .W16 (.popcnt (.low .rsi .W16)
      (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))) : Directive) := rfl

private theorem bc32_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W32 .W64 (.bsr (.low .r9 .W64)
      (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩))) : Directive) := rfl

private theorem bc32_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem bc32_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startBC32`. -/
theorem startBC32_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBC32 σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bc32_encodable (bc32Image.codeConsistent bc32_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (bc32_canonical 0 (by omega)) (bc32_codeDisjoint _)

/-- Before directive `k`: the registers `bc32Regs k`, the data memory `msMem`. -/
def bc32At (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = bc32Regs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

private theorem bc32_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = bc32Regs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((bc32Regs (k + 1)).get64 .rsp)) :
    bc32At (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧ CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, bc32_next k hk⟩, ?_, hrsp⟩
  rw [bc32_next k hk]
  exact bc32_canonical (k + 1) (by omega)

/-- One directive `k` of the run, `bc32At k` to `bc32At (k + 1)`: the operand loaded from `msMem`
at `a` by `l`, then `u` undefined flags. -/
local macro "bc32_step" k:num p:ident eff:ident a:term "," l:ident u:num : tactic => `(tactic| (
  rintro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect $p hp, $eff:ident]
  refine load_at (a' := $a) (by rw [hr]; decide +kernel) (by rw [hm]; exact $l) ?_
  iterate $u intro _
  refine bc32_post (k := $k) (by omega) rfl ?_ hm (by decide +kernel)
  rw [hr]; decide +kernel))

/-- Directive 0, `tzcnt rax, [ebx - 0x10]` (reads 0x600001; rax becomes 1). -/
theorem bc32_step_0 : ∀ s, bc32At 0 s → step1C s (bc32At 1) := by
  bc32_step 0 bc32_prog_0 tzcntM64Any32_instrEffect 0x600001#64, msMem_1_8 1

/-- Directive 1, `lzcnt edx, [0x600004]` (reads 0x88078685; rdx becomes 0). -/
theorem bc32_step_1 : ∀ s, bc32At 1 s → step1C s (bc32At 2) := by
  bc32_step 1 bc32_prog_1 lzcntM32Any32_instrEffect 0x600004#64, msMem_4_4 1

/-- Directive 2, `popcnt si, [ecx*8 + 0x10]` (reads 0x8a09 at 0x600008; si becomes 5). -/
theorem bc32_step_2 : ∀ s, bc32At 2 s → step1C s (bc32At 3) := by
  bc32_step 2 bc32_prog_2 popcntM16Any32_instrEffect 0x600008#64, msMem_8_2 0

/-- Directive 3, `bsr r9, [r13d*4 - 8]` (reads 0x88078685f4030281 at 0x600000; r9 becomes 63). -/
theorem bc32_step_3 : ∀ s, bc32At 3 s → step1C s (bc32At 4) := by
  rintro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect bc32_prog_3 hp, bsrM64Any32_instrEffect]
  refine load_at (a' := 0x600000#64) (by rw [hr]; decide +kernel) (by rw [hm]; exact msMem_0_8) ?_
  intro _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide +kernel))]
  refine bc32_post (k := 3) (by omega) rfl ?_ hm (by decide +kernel)
  dsimp only; rw [hr]; decide +kernel

/-- Kraken: from `startBC32`, the four directives reach `bc32At 4`. -/
theorem bc32_run : Eventually step1C (bc32At 4) startBC32 :=
  .step _ _ (bc32_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (bc32_step_1 s h) fun s h =>
  .step _ _ (bc32_step_2 s h) fun s h =>
  .step _ _ (bc32_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `bc32Host` from `startBC32`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 4 with the registers `bc32Regs 4` (rax = 1, rdx = 0,
rsi = 0xffffffffffff0005, r9 = 63). -/
theorem headline_ext_bitCountAny32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := bc32Host
    ∃ σ, R Enc.enc (fun _ => {}) startBC32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = bc32Regs 4 ∧
        s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := bc32Host
  obtain ⟨σ, hR⟩ := startBC32_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBC32 σ _ bc32Host_progIn bc32_encodable hR bc32_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBC32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
