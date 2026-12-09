import KrakenRefinement.Ext.VexMemWitness

/-!
# Stage S1: the BMI2 batch `S_bmi2` in `S_extX`, its classifier, and a run through every form

* `extXBB`: E15's classifier `extXMB` extended with `Vex.bmi2B`, sound for `S_extX`
  (`extXBB_sound`); `extXBB_cases` checks by kernel evaluation that it accepts the eight register
  forms (the four operations at both widths) and rejects their memory-source and 16-bit neighbours;
* `bmi2Prog`: `shlx`, `sarx`, `shrx` and `rorx` at 64 and 32 bits (REX-range registers in every
  field, counts and immediates above the mask) and `ret`; `bmi2Image_checkX` checks the encoder emits the bytes of GNU
  `as` for it;
* `bmi2_eight_steps`: Kraken runs the eight instructions from `startBmi2` to `bmi2Post`;
  `headline_extX_bmi2_witness` carries that run to the model through `headline_extX`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- Classifier for `S_extX` through stage S1's BMI2 batch. -/
def extXBB (i : Instr) : Bool := extXMB i || Vex.bmi2B i

-- `true_or` is unused while `S_bmi2` is the last disjunct of `S_C`; it keeps the proof working
-- when a later batch is appended after it.
set_option linter.unusedSimpArgs false in
theorem extXBB_sound {i : Instr} (h : extXBB i = true) : S_extX i := by
  simp only [extXBB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact extXMB_sound h
  · have h := Vex.bmi2B_sound h
    simp only [S_extX, S_C, h, true_or, or_true]

theorem extXBB_cases :
    [Instr.regular .W64 .W64 (.shlx (.low .rax .W64) (.reg (.low .rbx .W64)) (.low .rcx .W64)),
     .regular .W32 .W64 (.sarx (.low .r15 .W64) (.reg (.low .r15 .W64)) (.low .r15 .W64)),
     .regular .W64 .W32 (.shrx (.low .r9 .W32) (.reg (.low .rsp .W32)) (.low .rbp .W32)),
     .regular .W64 .W64 (.rorx (.low .rax .W64) (.reg (.low .rbx .W64)) (.int64 3)),
     .regular .W32 .W32 (.rorx (.low .r12 .W32) (.reg (.low .r12 .W32)) (.int64 200)),
     .regular .W64 .W32 (.shlx (.low .rdx .W32) (.reg (.low .r8 .W32)) (.low .rdx .W32)),
     .regular .W64 .W32 (.sarx (.low .r11 .W32) (.reg (.low .rbx .W32)) (.low .r13 .W32)),
     .regular .W64 .W64 (.shrx (.low .r9 .W64) (.reg (.low .r10 .W64)) (.low .r12 .W64))].all
      extXBB = true ∧
    [Instr.regular .W64 .W64 (.shlx (.low .rax .W64) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.low .rcx .W64)),
     .regular .W64 .W16 (.sarx (.low .rax .W16) (.reg (.low .rbx .W16)) (.low .rcx .W16)),
     .regular .W64 .W64 (.rorx (.low .rax .W64) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .regular .W64 .W16 (.rorx (.low .rax .W16) (.reg (.low .rbx .W16)) (.int64 3))].all
      (fun i => !extXBB i) = true := by decide +kernel

/-- The eight BMI2 register forms (Intel order `d, src, cnt` / `d, src, imm`), then `ret`. -/
def bmi2Prog : Program :=
  [.instr (.regular .W64 .W64 (.shlx (.low .rdx .W64) (.reg (.low .rax .W64)) (.low .rcx .W64))),
   .instr (.regular .W64 .W64 (.sarx (.low .r8 .W64) (.reg (.low .rax .W64)) (.low .rcx .W64))),
   .instr (.regular .W64 .W64 (.shrx (.low .r9 .W64) (.reg (.low .r10 .W64)) (.low .r12 .W64))),
   .instr (.regular .W64 .W32 (.shlx (.low .r10 .W32) (.reg (.low .rax .W32)) (.low .rcx .W32))),
   .instr (.regular .W64 .W32 (.sarx (.low .r11 .W32) (.reg (.low .rbx .W32)) (.low .r13 .W32))),
   .instr (.regular .W64 .W32 (.shrx (.low .rsi .W32) (.reg (.low .r14 .W32)) (.low .rcx .W32))),
   .instr (.regular .W64 .W64 (.rorx (.low .rdi .W64) (.reg (.low .rax .W64)) (.int64 4))),
   .instr (.regular .W64 .W32 (.rorx (.low .r15 .W32) (.reg (.low .rbx .W32)) (.int64 35))),
   .instr (.regular .W64 .W64 .ret)]

theorem bmi2Prog_classified : allInstrs extXBB bmi2Prog = true := by decide +kernel

theorem bmi2Prog_progIn : ProgIn S_extX bmi2Prog :=
  progIn_of_all (fun _ => extXBB_sound) bmi2Prog_classified

/-- The bytes of each directive of `bmi2Prog` (GNU `as`, `objdump`). -/
def bmi2Bytes : List (List Nat) :=
  [[0xC4, 0xE2, 0xF1, 0xF7, 0xD0], [0xC4, 0x62, 0xF2, 0xF7, 0xC0], [0xC4, 0x42, 0x9B, 0xF7, 0xCA],
   [0xC4, 0x62, 0x71, 0xF7, 0xD0], [0xC4, 0x62, 0x12, 0xF7, 0xDB], [0xC4, 0xC2, 0x73, 0xF7, 0xF6],
   [0xC4, 0xE3, 0xFB, 0xF0, 0xF8, 0x04], [0xC4, 0x63, 0x7B, 0xF0, 0xFB, 0x23], [0xC3]]

/-- `bmi2Prog` at 0x401000, no GOT. -/
def bmi2Image : Image := ⟨0x401000, bmi2Prog, bmi2Bytes, []⟩

theorem bmi2_wf : bmi2Image.WF := by decide +kernel

theorem bmi2Image_checkX : bmi2Image.checkX = true := by decide +kernel

/-- The `Host` of `bmi2Prog`. -/
@[instance_reducible] def bmi2Host : Host := bmi2Image.host bmi2_wf

/-- The start registers: counts 65 (`rcx`), 3 (`r12`), 33 (`r13`), above the masks. -/
def bmi2Regs0 : Reg64s :=
  { rax := 0x8000000000000001, rcx := 65, r10 := 0x8000000000000000, r12 := 3,
    rbx := 0x80000000, r13 := 33, r14 := 0xF0 }

/-- The registers after each step. -/
def bmi2Regs1 : Reg64s := bmi2Regs0.set64 .rdx
  (Model.Vex.shxRes 1 (bmi2Regs0.get64 .rax) ((bmi2Regs0.get64 .rcx).toNat % 64))
def bmi2Regs2 : Reg64s := bmi2Regs1.set64 .r8
  (Model.Vex.shxRes 2 (bmi2Regs1.get64 .rax) ((bmi2Regs1.get64 .rcx).toNat % 64))
def bmi2Regs3 : Reg64s := bmi2Regs2.set64 .r9
  (Model.Vex.shxRes 3 (bmi2Regs2.get64 .r10) ((bmi2Regs2.get64 .r12).toNat % 64))
def bmi2Regs4 : Reg64s := bmi2Regs3.set64 .r10
  ((Model.Vex.shxRes 1 (bmi2Regs3.get (.low .rax .W32))
    ((bmi2Regs3.get (.low .rcx .W32)).toNat % 32)).zeroExtend 64)
def bmi2Regs5 : Reg64s := bmi2Regs4.set64 .r11
  ((Model.Vex.shxRes 2 (bmi2Regs4.get (.low .rbx .W32))
    ((bmi2Regs4.get (.low .r13 .W32)).toNat % 32)).zeroExtend 64)
def bmi2Regs6 : Reg64s := bmi2Regs5.set64 .rsi
  ((Model.Vex.shxRes 3 (bmi2Regs5.get (.low .r14 .W32))
    ((bmi2Regs5.get (.low .rcx .W32)).toNat % 32)).zeroExtend 64)

def bmi2Regs7 : Reg64s := bmi2Regs6.set64 .rdi ((bmi2Regs6.get64 .rax).rotateRight (4 % 64))
def bmi2Regs8 : Reg64s := bmi2Regs7.set64 .r15
  (((bmi2Regs7.get (.low .rbx .W32)).rotateRight (35 % 32)).zeroExtend 64)

/-- The values the eight instructions compute (as on hardware). -/
def bmi2Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rdx = 2 ∧ s.data.regs.get64 .r8 = 0xC000000000000000 ∧
    s.data.regs.get64 .r9 = 0x1000000000000000 ∧ s.data.regs.get64 .r10 = 2 ∧
    s.data.regs.get64 .r11 = 0xC0000000 ∧ s.data.regs.get64 .rsi = 0x78 ∧
    s.data.regs.get64 .rdi = 0x1800000000000000 ∧ s.data.regs.get64 .r15 = 0x10000000

theorem bmi2Regs8_post : bmi2Regs8.get64 .rdx = 2 ∧ bmi2Regs8.get64 .r8 = 0xC000000000000000 ∧
    bmi2Regs8.get64 .r9 = 0x1000000000000000 ∧ bmi2Regs8.get64 .r10 = 2 ∧
    bmi2Regs8.get64 .r11 = 0xC0000000 ∧ bmi2Regs8.get64 .rsi = 0x78 ∧
    bmi2Regs8.get64 .rdi = 0x1800000000000000 ∧ bmi2Regs8.get64 .r15 = 0x10000000 := by
  decide +kernel

section
attribute [local instance] bmi2Host

theorem bmi2_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  bmi2Image.encodableX bmi2_wf bmi2Image_checkX

theorem bmi2Host_progIn : ProgIn S_extX Host.prog := bmi2Prog_progIn

private theorem bmi2_next (k : Nat) (hk : k ≤ 7) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +kernel

private theorem bmi2_canonical (k : Nat) (hk : k ≤ 8) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startBmi2 : MachineState := ⟨{ regs := bmi2Regs0 }, Host.addrOf 0⟩

/-- `R` holds for `startBmi2`. -/
theorem startBmi2_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startBmi2 σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne bmi2_encodableX (bmi2Image.codeConsistentX bmi2_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bmi2_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- The state after step `k`: registers `rs`, at directive `k`. -/
private def AtK (rs : Reg64s) (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = rs ∧ s.pc = Host.addrOf k

/-- Kraken: the eight BMI2 instructions from `startBmi2` reach `bmi2Post`. -/
theorem bmi2_eight_steps : Eventually step1C bmi2Post startBmi2 := by
  refine .step _ (AtK bmi2Regs1 1) ?_ fun s ⟨hr1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl]
    refine (Vex.shx64_instrEffect (p := 1) _ _ _ _ _ _ _ (.inl rfl)).mpr
      ⟨⟨rfl, bmi2_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 0 (by omega)]; exact bmi2_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtK bmi2Regs2 2) ?_ fun s ⟨hr2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1]
    refine (Vex.shx64_instrEffect (p := 2) _ _ _ _ _ _ _ (.inr (.inl rfl))).mpr
      ⟨⟨by rw [hr1]; rfl, bmi2_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 1 (by omega)]; exact bmi2_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ (AtK bmi2Regs3 3) ?_ fun s ⟨hr3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 2) rfl hp2]
    refine (Vex.shx64_instrEffect (p := 3) _ _ _ _ _ _ _ (.inr (.inr rfl))).mpr
      ⟨⟨by rw [hr2]; rfl, bmi2_next 2 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 2 (by omega)]; exact bmi2_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
  refine .step _ (AtK bmi2Regs4 4) ?_ fun s ⟨hr4, hp4⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 3) rfl hp3]
    refine (Vex.shx32_instrEffect (p := 1) _ _ _ _ _ _ _ (.inl rfl)).mpr
      ⟨⟨by rw [hr3]; rfl, bmi2_next 3 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 3 (by omega)]; exact bmi2_canonical 4 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr3]; decide +kernel
  refine .step _ (AtK bmi2Regs5 5) ?_ fun s ⟨hr5, hp5⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 4) rfl hp4]
    refine (Vex.shx32_instrEffect (p := 2) _ _ _ _ _ _ _ (.inr (.inl rfl))).mpr
      ⟨⟨by rw [hr4]; rfl, bmi2_next 4 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 4 (by omega)]; exact bmi2_canonical 5 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr4]; decide +kernel
  refine .step _ (AtK bmi2Regs6 6) ?_ fun s ⟨hr6, hp6⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 5) rfl hp5]
    refine (Vex.shx32_instrEffect (p := 3) _ _ _ _ _ _ _ (.inr (.inr rfl))).mpr
      ⟨⟨by rw [hr5]; rfl, bmi2_next 5 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 5 (by omega)]; exact bmi2_canonical 6 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr5]; decide +kernel
  refine .step _ (AtK bmi2Regs7 7) ?_ fun s ⟨hr7, hp7⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 6) rfl hp6, Vex.rorx64_instrEffect]
    have hi : (Sse.immByte 6 (.int64 4)).toNat = 4 := by decide +kernel
    refine ⟨⟨by rw [hr6, hi]; rfl, bmi2_next 6 (by omega)⟩, ?_, ?_⟩
    · rw [bmi2_next 6 (by omega)]; exact bmi2_canonical 7 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr6]; decide +kernel
  refine .step _ bmi2Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 7) rfl hp7, Vex.rorx32_instrEffect]
  have hi : (Sse.immByte 7 (.int64 35)).toNat = 35 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · show bmi2Post ⟨{ s.data with regs := _ }, _⟩
    simp only [bmi2Post]
    rw [hr7, hi]
    exact bmi2Regs8_post
  · rw [bmi2_next 7 (by omega)]; exact bmi2_canonical 8 (by omega)
  · show Canonical (rspOf { s.data with regs := _ })
    rw [rspOf]; dsimp only; rw [hr7]; decide +kernel
end

/-- `headline_extX` on `bmi2Host` from `startBmi2`: a model run of at least one step to a state
`R`-related to a Kraken state with the eight BMI2 results of `bmi2Post`. -/
theorem headline_extX_bmi2_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := bmi2Host
    ∃ σ, R Enc.encX (fun _ => hintX0) startBmi2 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ bmi2Post s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := bmi2Host
  obtain ⟨σ, hR⟩ := startBmi2_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startBmi2 σ _ bmi2Host_progIn bmi2_encodableX hR
      bmi2_eight_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startBmi2 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Ext
