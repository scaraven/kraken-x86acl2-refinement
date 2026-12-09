import KrakenRefinement.Ext.MemSrcWitness

/-!
# Stage S5 (`MemSrc`): non-vacuity of `headline_ext` through `imul r, [m], imm`

`imulRmiHost` lays out `imulRmiProg` at 0x401000 with the bytes the encoder emits under the
default hint (`imulRmiImage_check`, by kernel evaluation), both opcodes at both widths:

```
0x401000  48 6b 4e 08 fd              imul rcx, [rsi + 8], -3
0x401005  42 69 54 86 04 45 23 01 00  imul edx, [rsi + r8*4 + 4], 0x12345
0x40100e  4c 69 0e 00 00 01 00        imul r9, [rsi], 0x10000
0x401015  44 6b 56 0c 05              imul r10d, [rsi + 12], 5
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`imulRmiProg_progIn`, from the
classifier `memSrcB`), `Encodable`, `R` for the start state (`rTotal`, with the data bytes `msMem`
of `Ext/MemSrcWitness.lean` at 0x600000), and a Kraken run through the four directives whose
steps are not `False`: `imulRmi_run` goes from `startImulRmi` (rsi = 0x600000, r8 = 1) through
every directive, each loading its operand from `msMem`, for every choice of the four flags `imul`
leaves undefined, and ends at directive 4 with the registers `imRegs 4` (the 32-bit products
clear the upper halves of rdx and r10). The values were computed independently (Python).
`headline_ext_imulRmi_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.MemSrc
  KrakenRefinement.Sim.Rep KrakenRefinement.Sim.Classify KrakenRefinement.Sim.MemSrc.Classify

namespace KrakenRefinement.Ext

/-- The four `imul r, [m], imm` instructions of the witness. -/
def imulRmiProg : Program :=
  [.instr (.regular .W64 .W64 (.imul (some (.reg (.low .rcx .W64))) (.mem (mRsi 8))
     (.imm (.int64 (-3))))),
   .instr (.regular .W64 .W32 (.imul (some (.reg (.low .rdx .W32))) (.mem (mRsiR8 .W32 4))
     (.imm (.int64 0x12345)))),
   .instr (.regular .W64 .W64 (.imul (some (.reg (.low .r9 .W64))) (.mem (mRsi 0))
     (.imm (.int64 0x10000)))),
   .instr (.regular .W64 .W32 (.imul (some (.reg (.low .r10 .W32))) (.mem (mRsi 12))
     (.imm (.int64 5))))]

/-- The classifier accepts every instruction of `imulRmiProg`. -/
theorem imulRmiProg_classified : allInstrs memSrcB imulRmiProg = true := by decide +kernel

theorem imulRmiProg_progIn : ProgIn S_ext imulRmiProg :=
  progIn_ext_of_memSrc imulRmiProg_classified

/-- The bytes of each directive of `imulRmiProg` under the default hint. -/
def imulRmiBytes : List (List Nat) :=
  [[0x48, 0x6B, 0x4E, 0x08, 0xFD], [0x42, 0x69, 0x54, 0x86, 0x04, 0x45, 0x23, 0x01, 0x00],
   [0x4C, 0x69, 0x0E, 0x00, 0x00, 0x01, 0x00], [0x44, 0x6B, 0x56, 0x0C, 0x05]]

/-- `imulRmiProg` at 0x401000, no GOT. -/
def imulRmiImage : Image := ⟨0x401000, imulRmiProg, imulRmiBytes, []⟩

theorem imulRmi_wf : imulRmiImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem imulRmiImage_check : imulRmiImage.check = true := by decide +kernel

/-- The `Host` of `imulRmiProg`. -/
@[instance_reducible] def imulRmiHost : Host := imulRmiImage.host imulRmi_wf

/-- The general registers before directive `k` of the run (`k ≤ 4`). -/
def imRegs : Nat → Reg64s
  | 0 => { rcx := 0x1111, rdx := 0xFFFFFFFF22222222, rsi := 0x600000, r8 := 0x1, r9 := 0x9999,
           r10 := 0xAAAAAAAAAAAAAAAA }
  | 1 => { rcx := 0xCFD2D5D8DBDD61E5, rdx := 0xFFFFFFFF22222222, rsi := 0x600000, r8 := 0x1,
           r9 := 0x9999, r10 := 0xAAAAAAAAAAAAAAAA }
  | 2 => { rcx := 0xCFD2D5D8DBDD61E5, rdx := 0x5D046F6D, rsi := 0x600000, r8 := 0x1,
           r9 := 0x9999, r10 := 0xAAAAAAAAAAAAAAAA }
  | 3 => { rcx := 0xCFD2D5D8DBDD61E5, rdx := 0x5D046F6D, rsi := 0x600000, r8 := 0x1,
           r9 := 0x8685F40302810000, r10 := 0xAAAAAAAAAAAAAAAA }
  | _ => { rcx := 0xCFD2D5D8DBDD61E5, rdx := 0x5D046F6D, rsi := 0x600000, r8 := 0x1,
           r9 := 0x8685F40302810000, r10 := 0x504B4641 }

section
attribute [local instance] imulRmiHost

/-- Kraken's start state, at directive 0. -/
def startImulRmi : MachineState := ⟨{ regs := imRegs 0, dmem := msMem }, Host.addrOf 0⟩

theorem imulRmi_end :
    imulRmiImage.base + (imulRmiImage.exeProg.map (·.size)).sum = 0x40101A := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem imulRmi_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt imulRmi_wf imulRmi_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem imulRmi_encodable : Encodable Enc.enc (fun _ => {}) :=
  imulRmiImage.encodable imulRmi_wf imulRmiImage_check

theorem imulRmiHost_progIn : ProgIn S_ext Host.prog := imulRmiProg_progIn

private theorem im_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.imul (some (.reg (.low .rcx .W64)))
      (.mem (mRsi 8)) (.imm (.int64 (-3))))) : Directive) := rfl

private theorem im_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.imul (some (.reg (.low .rdx .W32)))
      (.mem (mRsiR8 .W32 4)) (.imm (.int64 0x12345)))) : Directive) := rfl

private theorem im_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W64 (.imul (some (.reg (.low .r9 .W64)))
      (.mem (mRsi 0)) (.imm (.int64 0x10000)))) : Directive) := rfl

private theorem im_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W32 (.imul (some (.reg (.low .r10 .W32)))
      (.mem (mRsi 12)) (.imm (.int64 5)))) : Directive) := rfl

private theorem im_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem im_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startImulRmi`. -/
theorem startImulRmi_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startImulRmi σ :=
  rTotal Enc.enc (fun _ => {}) _ hne imulRmi_encodable (imulRmiImage.codeConsistent imulRmi_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (im_canonical 0 (by omega)) (imulRmi_codeDisjoint _)

/-- Before directive `k`: the registers `imRegs k` and the data memory `msMem`. -/
def imAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = imRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k`, from its parts (as `ms_post` of `Ext/MemSrcWitness.lean`). -/
private theorem im_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = imRegs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((imRegs (k + 1)).get64 .rsp)) :
    imAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, im_next k hk⟩, ?_, hrsp⟩
  rw [im_next k hk]
  exact im_canonical (k + 1) (by omega)

/-- One directive `k` of the run, `imAt k` to `imAt (k + 1)`: the operand loaded from `msMem` at
`a` by `l`, then the four undefined flags. -/
local macro "im_step" k:num p:ident eff:ident a:term "," l:ident : tactic => `(tactic| (
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect $p hp, $eff:ident]
  refine load_at (a' := $a) (by rw [addrM, hr]; decide +kernel) (by rw [hm]; exact $l) ?_
  iterate 4 intro _
  exact im_post (k := $k) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)))

/-- Directive 0, `imul rcx, [rsi + 8], -3`. -/
theorem im_step_0 : ∀ s, imAt 0 s → step1C s (imAt 1) := by
  im_step 0 im_prog_0 imulRMI64_instrEffect 0x600008#64, msMem_8_8

/-- Directive 1, `imul edx, [rsi + r8*4 + 4], 0x12345`. -/
theorem im_step_1 : ∀ s, imAt 1 s → step1C s (imAt 2) := by
  im_step 1 im_prog_1 imulRMI32_instrEffect 0x600008#64, msMem_8_4

/-- Directive 2, `imul r9, [rsi], 0x10000`. -/
theorem im_step_2 : ∀ s, imAt 2 s → step1C s (imAt 3) := by
  im_step 2 im_prog_2 imulRMI64_instrEffect 0x600000#64, msMem_0_8

/-- Directive 3, `imul r10d, [rsi + 12], 5`. -/
theorem im_step_3 : ∀ s, imAt 3 s → step1C s (imAt 4) := by
  im_step 3 im_prog_3 imulRMI32_instrEffect 0x60000C#64, msMem_12_4

/-- Kraken: from `startImulRmi`, the four directives reach `imAt 4`. -/
theorem imulRmi_run : Eventually step1C (imAt 4) startImulRmi :=
  .step _ _ (im_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (im_step_1 s h) fun s h =>
  .step _ _ (im_step_2 s h) fun s h =>
  .step _ _ (im_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `imulRmiHost` from `startImulRmi`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 4 with the registers `imRegs 4`. -/
theorem headline_ext_imulRmi_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := imulRmiHost
    ∃ σ, R Enc.enc (fun _ => {}) startImulRmi σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = imRegs 4 ∧
        s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := imulRmiHost
  obtain ⟨σ, hR⟩ := startImulRmi_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startImulRmi σ _ imulRmiHost_progIn imulRmi_encodable hR
      imulRmi_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startImulRmi σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
