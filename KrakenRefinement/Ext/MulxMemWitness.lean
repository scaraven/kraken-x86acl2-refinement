import KrakenRefinement.Ext.VexMemWitness
import KrakenRefinement.Ext.MemSrcWitness
import KrakenRefinement.HeadlineExtX

/-!
# Stage S5 (`MemSrc`, group C): `mulx` with a memory source in `S_extX`, and a run through
`headline_extX` (EXTEND-ABC §2.3 (5))

`extXS5B` extends E15's classifier `extXMB` with `mulxMemB` (`mulx` r64/r32 with the operand
`[b + ix + e]`); it is sound for `S_extX` (`extXS5B_sound`). `mulxMemB_cases` checks by kernel
evaluation that it accepts both widths (with an index, registers above 7, `hi = lo`) and rejects
neighbouring forms it does not accept: address size 32, a rip-relative and a base-less operand
(none of them in `S_extX`), and `vpaddd` with a memory source, which is in `S_extX`
(`S_vpadddMem`) but is accepted only by the later classifier `extXS5VB`.

`mulxMemHost` lays out `mulxMemProg` at 0x401000 with the bytes `Enc.encX` emits under the default
hint (`mulxMemImage_checkX`; the 12 bytes equal GNU `as` output):

```
0x401000  c4 62 b3 f6 06           mulx r8, r9, qword [rsi]
0x401005  c4 62 23 f6 54 8e 04     mulx r10d, r11d, dword [rsi + rcx*4 + 4]
```

Every premise of `headline_extX` holds on it, and `mulxMem_run` is a Kraken run from
`startMulxMem` (rdx = 0xFFFFFFFF_80000003, rsi = 0x600000, rcx = 1, the data memory `msMem` of
`Ext/MemSrcWitness.lean`) through both directives, each loading its operand (`load_at`): it ends
with r9:r8 = the 128-bit product of the 8 bytes at 0x600000 and rdx, and r11d:r10d (zero-extended)
that of the 4 bytes at 0x600008 and edx (values computed independently, Python).
`headline_extX_mulxMem_witness` applies `headline_extX` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Ext

/-- `mulx` r64/r32 with the memory operand `[b + ix + e]` at address size 64 (`S_mulxMem`). -/
def mulxMemB : Instr → Bool
  | .regular .W64 .W64 (.mulx (.low _ .W64) (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W64 .W32 (.mulx (.low _ .W32) (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem mulxMemB_sound {i : Instr} (h : mulxMemB i = true) : S_mulxMem i := by
  unfold mulxMemB at h
  repeat' split at h
  all_goals first
    | exact .inl ⟨_, _, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, _, rfl⟩
    | exact absurd h Bool.false_ne_true

/-- Classifier for `S_extX` through stage S5's group C batch. -/
def extXS5B (i : Instr) : Bool := extXMB i || mulxMemB i

theorem extXS5B_sound {i : Instr} (h : extXS5B i = true) : S_extX i := by
  simp only [extXS5B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact extXMB_sound h
  · have h := mulxMemB_sound h
    simp only [S_extX, S_C, h, true_or, or_true]

theorem mulxMemB_cases :
    [Instr.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
       (.mem ⟨some (.reg .r12), some ⟨.r13, .W64⟩, .int64 (-8)⟩)),
     .regular .W64 .W32 (.mulx (.low .rax .W32) (.low .rax .W32)
       (.mem ⟨some (.reg .rsp), none, .int64 0⟩))].all extXS5B = true ∧
    [Instr.regular .W32 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
       (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
       (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0⟩)),
     .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩))].all (fun i => !extXS5B i) = true := by
  decide +kernel

/-- The two `mulx` memory forms. -/
def mulxMemProg : Program :=
  [.instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64) (.mem (mRsi 0)))),
   .instr (.regular .W64 .W32 (.mulx (.low .r10 .W32) (.low .r11 .W32)
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W32⟩, .int64 4⟩)))]

theorem mulxMemProg_classified : allInstrs extXS5B mulxMemProg = true := by decide +kernel

theorem mulxMemProg_progIn : ProgIn S_extX mulxMemProg :=
  progIn_of_all (fun _ => extXS5B_sound) mulxMemProg_classified

/-- The bytes of each directive of `mulxMemProg` under `Enc.encX` and the default hint. -/
def mulxMemBytes : List (List Nat) :=
  [[0xC4, 0x62, 0xB3, 0xF6, 0x06], [0xC4, 0x62, 0x23, 0xF6, 0x54, 0x8E, 0x04]]

/-- `mulxMemProg` at 0x401000, no GOT. -/
def mulxMemImage : Image := ⟨0x401000, mulxMemProg, mulxMemBytes, []⟩

theorem mulxMem_wf : mulxMemImage.WF := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem mulxMemImage_checkX : mulxMemImage.checkX = true := by decide +kernel

/-- The `Host` of `mulxMemProg`. -/
@[instance_reducible] def mulxMemHost : Host := mulxMemImage.host mulxMem_wf

theorem mulxMem_end :
    mulxMemImage.base + (mulxMemImage.exeProg.map (·.size)).sum = 0x40100C := by
  decide +kernel

/-- The general registers of the run: at the start, after directive 0, after directive 1. -/
def mxRegs : Nat → Reg64s
  | 0 => { rdx := 0xFFFFFFFF80000003, rsi := 0x600000, rcx := 1 }
  | 1 => { rdx := 0xFFFFFFFF80000003, rsi := 0x600000, rcx := 1, r8 := 0x88078685AFFF3F3F,
           r9 := 0x9E1512515C090783 }
  | _ => { rdx := 0xFFFFFFFF80000003, rsi := 0x600000, rcx := 1, r8 := 0x88078685AFFF3F3F,
           r9 := 0x9E1512515C090783, r10 := 0x605C504, r11 := 0xA4229E1B }

section
attribute [local instance] mulxMemHost

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem msMem_codeDisjointX (hints : Nat → Enc.encX.Hint) :
    CodeDisjoint Enc.encX hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt mulxMem_wf mulxMem_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem mulxMem_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  mulxMemImage.encodableX mulxMem_wf mulxMemImage_checkX

theorem mulxMemHost_progIn : ProgIn S_extX Host.prog := mulxMemProg_progIn

private theorem mx_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
      (.mem (mRsi 0)))) : Directive) := rfl

private theorem mx_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.mulx (.low .r10 .W32) (.low .r11 .W32)
      (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W32⟩, .int64 4⟩))) : Directive) := rfl

private theorem mx_next (k : Nat) (hk : k ≤ 1) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem mx_canonical (k : Nat) (hk : k ≤ 2) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startMulxMem : MachineState := ⟨{ regs := mxRegs 0, dmem := msMem }, Host.addrOf 0⟩

/-- `R` holds for `startMulxMem`. -/
theorem startMulxMem_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startMulxMem σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne mulxMem_encodableX
    (mulxMemImage.codeConsistentX mulxMem_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (mx_canonical 0 (by omega)) (msMem_codeDisjointX _)

/-- Before directive `k`: the registers `mxRegs k` and the data memory `msMem`. -/
def mxAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = mxRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k` from its parts (as `ms_post`). -/
private theorem mx_post {k : Nat} (hk : k ≤ 1) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = mxRegs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((mxRegs (k + 1)).get64 .rsp)) :
    mxAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, mx_next k hk⟩, ?_, hrsp⟩
  rw [mx_next k hk]
  exact mx_canonical (k + 1) (by omega)

theorem mx_step_0 : ∀ s, mxAt 0 s → step1C s (mxAt 1) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect mx_prog_0 hp, mulxM64_instrEffect]
  refine load_at (a' := 0x600000#64) (by rw [addrM, hr]; decide +kernel)
    (by rw [hm]; exact msMem_0_8) ?_
  exact mx_post (k := 0) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

theorem mx_step_1 : ∀ s, mxAt 1 s → step1C s (mxAt 2) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect mx_prog_1 hp, mulxM32_instrEffect]
  refine load_at (a' := 0x600008#64) (by rw [addrM, hr]; decide +kernel)
    (by rw [hm]; exact msMem_8_4) ?_
  exact mx_post (k := 1) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Kraken: from `startMulxMem`, the two `mulx` reach `mxAt 2`. -/
theorem mulxMem_run : Eventually step1C (mxAt 2) startMulxMem :=
  .step _ _ (mx_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (mx_step_1 s h) fun _ h =>
  .done _ h

end

/-- `headline_extX` on `mulxMemHost` from `startMulxMem`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 2 with the registers `mxRegs 2`. -/
theorem headline_extX_mulxMem_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := mulxMemHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startMulxMem σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = mxRegs 2 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := mulxMemHost
  obtain ⟨σ, hR⟩ := startMulxMem_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, -, hpc⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startMulxMem σ _ mulxMemHost_progIn
      mulxMem_encodableX hR mulxMem_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startMulxMem σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
