import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T4Mul
import KrakenRefinement.Ext.MemSrcWitness

/-!
# Stage T4 (round 3, `S_t4Mul`): non-vacuity of `headline_ext` through every cell

`t4MulHost` lays out `t4MulProg` (`Ext/T4Mul.lean`) at 0x401000 with the bytes the encoder emits
under the default hint (`t4MulImage_check`, by kernel evaluation; GNU `as --64` emits the same
34 bytes for these seven lines):

```
0x401000  f6 26                    mul byte [rsi]
0x401002  42 f6 6c 06 02           imul byte [rsi + r8*1 + 2]
0x401007  66 f7 66 04              mul word [rsi + 4]
0x40100b  66 42 f7 6c 46 04        imul word [rsi + r8*2 + 4]
0x401011  66 0f af 4e 08           imul cx, word [rsi + 8]
0x401016  66 46 69 4c 46 08 34 12  imul r9w, word [rsi + r8*2 + 8], 0x1234
0x40101e  66 6b 16 fd              imul dx, word [rsi], -3
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`t4MulProg_progIn`, from the
classifier), `Encodable` (`t4Mul_encodable`), `R` for the start state (`rTotal`, with S5's 16
data bytes `msBytes` at 0x600000), and a Kraken run through all seven directives whose steps
are not `False`: `t4Mul_run` goes from `startT4Mul` (al = 0xF3, cx = 7, rsi = 0x600000, r8 = 1)
through each cell, each loading its operand from `msMem`, for every choice of the flags the
instructions leave undefined, and ends at directive 7 with the registers `t4Regs 7`. The values
were computed independently (Python, `doc/design/EXTEND-3.md`) from the x86 definitions.
`headline_ext_t4Mul_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.T4
  KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `t4MulProg` under the default hint. -/
def t4MulBytes : List (List Nat) :=
  [[0xF6, 0x26], [0x42, 0xF6, 0x6C, 0x06, 0x02], [0x66, 0xF7, 0x66, 0x04],
   [0x66, 0x42, 0xF7, 0x6C, 0x46, 0x04], [0x66, 0x0F, 0xAF, 0x4E, 0x08],
   [0x66, 0x46, 0x69, 0x4C, 0x46, 0x08, 0x34, 0x12], [0x66, 0x6B, 0x16, 0xFD]]

/-- `t4MulProg` at 0x401000, no GOT. -/
def t4MulImage : Image := ⟨0x401000, t4MulProg, t4MulBytes, []⟩

theorem t4Mul_wf : t4MulImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem t4MulImage_check : t4MulImage.check = true := by decide +kernel

/-- The `Host` of `t4MulProg`. -/
@[instance_reducible] def t4MulHost : Host := t4MulImage.host t4Mul_wf

/-- `msMem` read at `0x600000 + o`, `n` bytes. -/
local macro "t4_mem" : tactic => `(tactic| (
  simp (disch := decide) only [msMem, msBytes, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel))

theorem msMem_0_1 : Mem.loadBytes msMem 0x600000#64 1 = some [0x81] := by t4_mem
theorem msMem_0_2 : Mem.loadBytes msMem 0x600000#64 2 = some [0x81, 0x02] := by t4_mem
theorem msMem_4_2 : Mem.loadBytes msMem 0x600004#64 2 = some [0x85, 0x86] := by t4_mem
theorem msMem_10_2 : Mem.loadBytes msMem 0x60000A#64 2 = some [0x0B, 0x0C] := by t4_mem

/-- The general registers before directive `k` of the run (`k ≤ 7`). -/
def t4Regs : Nat → Reg64s
  | 0 => { rax := 0x11111111111111F3, rcx := 0xCCCCCCCCCCCC0007, rdx := 0xDDDDDDDDDDDDDDDD,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 1 => { rax := 0x1111111111117A73, rcx := 0xCCCCCCCCCCCC0007, rdx := 0xDDDDDDDDDDDDDDDD,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 2 => { rax := 0x111111111111FA9C, rcx := 0xCCCCCCCCCCCC0007, rdx := 0xDDDDDDDDDDDDDDDD,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 3 => { rax := 0x111111111111DB0C, rcx := 0xCCCCCCCCCCCC0007, rdx := 0xDDDDDDDDDDDD83AF,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 4 => { rax := 0x1111111111115D54, rcx := 0xCCCCCCCCCCCC0007, rdx := 0xDDDDDDDDDDDD1151,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 5 => { rax := 0x1111111111115D54, rcx := 0xCCCCCCCCCCCCC63F, rdx := 0xDDDDDDDDDDDD1151,
           rsi := 0x600000, r8 := 0x1, r9 := 0x9999999999999999 }
  | 6 => { rax := 0x1111111111115D54, rcx := 0xCCCCCCCCCCCCC63F, rdx := 0xDDDDDDDDDDDD1151,
           rsi := 0x600000, r8 := 0x1, r9 := 0x999999999999383C }
  | _ => { rax := 0x1111111111115D54, rcx := 0xCCCCCCCCCCCCC63F, rdx := 0xDDDDDDDDDDDDF87D,
           rsi := 0x600000, r8 := 0x1, r9 := 0x999999999999383C }

section
attribute [local instance] t4MulHost

/-- Kraken's start state, at directive 0. -/
def startT4Mul : MachineState := ⟨{ regs := t4Regs 0, dmem := msMem }, Host.addrOf 0⟩

theorem t4Mul_end : t4MulImage.base + (t4MulImage.exeProg.map (·.size)).sum = 0x401022 := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem t4Mul_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt t4Mul_wf t4Mul_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem t4Mul_encodable : Encodable Enc.enc (fun _ => {}) :=
  t4MulImage.encodable t4Mul_wf t4MulImage_check

theorem t4MulHost_progIn : ProgIn S_ext Host.prog := t4MulProg_progIn

private theorem t4_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.mul (.mem (mRsi 0)))) : Directive) := rfl

private theorem t4_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W8
      (.imul1 (.mem ⟨some (.reg .rsi), some ⟨.r8, .W8⟩, .int64 2⟩))) : Directive) := rfl

private theorem t4_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W16 (.mul (.mem (mRsi 4)))) : Directive) := rfl

private theorem t4_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W16 (.imul1 (.mem (mRsiR8 .W16 4)))) :
      Directive) := rfl

private theorem t4_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W16 (.imul none (.reg (.low .rcx .W16))
      (.regOrMem (.mem (mRsi 8))))) : Directive) := rfl

private theorem t4_prog_5 :
    Host.prog[5]? = some (.instr (.regular .W64 .W16 (.imul (some (.reg (.low .r9 .W16)))
      (.mem (mRsiR8 .W16 8)) (.imm (.int64 0x1234)))) : Directive) := rfl

private theorem t4_prog_6 :
    Host.prog[6]? = some (.instr (.regular .W64 .W16 (.imul (some (.reg (.low .rdx .W16)))
      (.mem (mRsi 0)) (.imm (.int64 (-3))))) : Directive) := rfl

private theorem t4_next (k : Nat) (hk : k ≤ 6) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem t4_canonical (k : Nat) (hk : k ≤ 7) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startT4Mul`. -/
theorem startT4Mul_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startT4Mul σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t4Mul_encodable (t4MulImage.codeConsistent t4Mul_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (t4_canonical 0 (by omega)) (t4Mul_codeDisjoint _)

/-- Before directive `k`: the registers `t4Regs k` and the data memory `msMem`. -/
def t4At (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = t4Regs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k`, from its parts (as `ms_post` of `Ext/MemSrcWitness.lean`). -/
private theorem t4_post {k : Nat} (hk : k ≤ 6) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = t4Regs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((t4Regs (k + 1)).get64 .rsp)) :
    t4At (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, t4_next k hk⟩, ?_, hrsp⟩
  rw [t4_next k hk]
  exact t4_canonical (k + 1) (by omega)

/-- One directive `k` of the run, `t4At k` to `t4At (k + 1)`: the operand loaded from `msMem` at
`a` by `l`, then the four undefined flags. -/
local macro "t4_step" k:num p:ident eff:ident a:term "," l:term : tactic => `(tactic| (
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect $p hp]
  refine ($eff:ident ..).2 ?_
  refine load_at (a' := $a) (by rw [addrM, hr]; decide +kernel) (by rw [hm]; exact $l) ?_
  iterate 4 intro _
  exact t4_post (k := $k) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)))

/-- Directive 0, `mul byte [rsi]`. -/
theorem t4_step_0 : ∀ s, t4At 0 s → step1C s (t4At 1) := by
  t4_step 0 t4_prog_0 mulM8_instrEffect 0x600000#64, msMem_0_1

/-- Directive 1, `imul byte [rsi + r8*1 + 2]`. -/
theorem t4_step_1 : ∀ s, t4At 1 s → step1C s (t4At 2) := by
  t4_step 1 t4_prog_1 imulM8_instrEffect 0x600003#64, msMem_3_1

/-- Directive 2, `mul word [rsi + 4]`. -/
theorem t4_step_2 : ∀ s, t4At 2 s → step1C s (t4At 3) := by
  t4_step 2 t4_prog_2 mulM16_instrEffect 0x600004#64, msMem_4_2

/-- Directive 3, `imul word [rsi + r8*2 + 4]`. -/
theorem t4_step_3 : ∀ s, t4At 3 s → step1C s (t4At 4) := by
  t4_step 3 t4_prog_3 imulM16_instrEffect 0x600006#64, msMem_6_2

/-- Directive 4, `imul cx, word [rsi + 8]`. -/
theorem t4_step_4 : ∀ s, t4At 4 s → step1C s (t4At 5) := by
  t4_step 4 t4_prog_4 imulRM16_instrEffect 0x600008#64, msMem_8_2

/-- Directive 5, `imul r9w, word [rsi + r8*2 + 8], 0x1234`. -/
theorem t4_step_5 : ∀ s, t4At 5 s → step1C s (t4At 6) := by
  t4_step 5 t4_prog_5 imulRMI16_instrEffect 0x60000A#64, msMem_10_2

/-- Directive 6, `imul dx, word [rsi], -3`. -/
theorem t4_step_6 : ∀ s, t4At 6 s → step1C s (t4At 7) := by
  t4_step 6 t4_prog_6 imulRMI16_instrEffect 0x600000#64, msMem_0_2

/-- Kraken: from `startT4Mul`, the seven directives reach `t4At 7`. -/
theorem t4Mul_run : Eventually step1C (t4At 7) startT4Mul :=
  .step _ _ (t4_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (t4_step_1 s h) fun s h =>
  .step _ _ (t4_step_2 s h) fun s h =>
  .step _ _ (t4_step_3 s h) fun s h =>
  .step _ _ (t4_step_4 s h) fun s h =>
  .step _ _ (t4_step_5 s h) fun s h =>
  .step _ _ (t4_step_6 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `t4MulHost` from `startT4Mul`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 7 with the registers `t4Regs 7`. -/
theorem headline_ext_t4Mul_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t4MulHost
    ∃ σ, R Enc.enc (fun _ => {}) startT4Mul σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = t4Regs 7 ∧
        s'.pc = Host.addrOf 7 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t4MulHost
  obtain ⟨σ, hR⟩ := startT4Mul_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT4Mul σ _ t4MulHost_progIn t4Mul_encodable hR
      t4Mul_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT4Mul σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
