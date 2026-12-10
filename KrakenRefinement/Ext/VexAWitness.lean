import KrakenRefinement.Ext.AddrAnyXWitness

/-!
# Stage T2 (`S_vexA`): the batch in `S_extX`, its classifier, and a run through `headline_extX`

* `vexA_le_extX`, `progIn_extX_of_vexA`: `S_vexA ⊆ S_extX` and `ProgIn S_extX p` from the
  classifier `Sim.VexA.vexAB`;
* `vexAProg`: one instruction of each of the 18 forms, the memory operands cycling through `aaxOp`
  (rip-relative, absolute, index only with an r8-r15 index, base + index);
  `vexAProg_classified` checks it by kernel evaluation, and `vexAB_rejects` that the classifier
  rejects the neighbours outside the batch: the ymm stores (I-7), address size 32, BMI2 at 16 bits;
* `tvaHost` lays out `tvaProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
  (`tvaImage_checkX`, by kernel evaluation):

```
0x401000  c4 62 e9 f7 05 f7 ef 1f 00        shlx r8, qword [rip + 0x1feff7], rdx   (rip: 0x600000)
0x401009  c4 63 7b f0 14 8d 08 00 00 00 25  rorx r10d, dword [rcx*4 + 8], 37      (index only)
0x401014  c5 f8 28 14 25 00 00 60 00        vmovaps xmm2, [0x600000]              (absolute)
0x40101d  c5 f9 6f da                       vmovdqa xmm3, xmm2
```

  With `msBytes` (`Ext/MemSrcWitness.lean`) at 0x600000 and rdx = 68, rcx = 0x180000,
  `tva_run` is a Kraken run through the four directives: `shlx` shifts the qword
  0x88078685F4030281 left by 68 mod 64 = 4 (r8 = 0x8078685F40302810); `rorx` rotates the dword at
  4 * 0x180000 + 8 = 0x600008, 0x0C0B8A09, right by 37 mod 32 = 5 (r10 = 0x48605C50); the aligned
  load reads the 16 bytes at 0x600000 into xmm2 (`aaxXmm2`, a 16-byte-aligned address: Kraken's
  alignment check passes), and `vmovdqa` copies them to xmm3. The two values were computed
  independently (Python). `headline_extX_vexA_witness` applies `headline_extX`; its conclusion
  includes r8, r10 and the low 128 bits of xmm3.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.VexA

namespace KrakenRefinement.Ext

/-! ## The batch in `S_extX` -/

-- `true_or` once a batch follows `S_vexA` in `S_C` (`S_addrAny32X`), `or_true` while it is last;
-- the linter flags whichever is unused.
set_option linter.unusedSimpArgs false in
/-- The batch `S_vexA` is contained in `S_extX`. -/
theorem vexA_le_extX : ∀ i, S_vexA i → S_extX i := fun _ h => by
  simp only [S_extX, S_C, h, true_or, or_true]

/-- `ProgIn S_extX` from the batch classifier. -/
theorem progIn_extX_of_vexA {p : Program} (h : allInstrs vexAB p = true) : ProgIn S_extX p :=
  progIn_of_all (fun _ hi => vexA_le_extX _ (vexAB_sound hi)) h

/-- One instruction of each form of `S_vexA`. -/
def vexAProg : Program :=
  [.instr (.avx .W64 .W128 (.vmovaps (.avx (.xmm .mm1)) (.avx (.xmm .mm9)))),
   .instr (.avx .W32 .W128 (.vmovdqa (.avx (.xmm .mm10)) (.avx (.xmm .mm2)))),
   .instr (.avx .W64 .W256 (.vmovaps (.avx (.ymm .mm3)) (.avx (.ymm .mm15)))),
   .instr (.avx .W16 .W256 (.vmovdqa (.avx (.ymm .mm12)) (.avx (.ymm .mm4)))),
   .instr (.avx .W64 .W128 (.vmovaps (.avx (.xmm .mm1)) (.mem (aaxOp 0)))),
   .instr (.avx .W64 .W128 (.vmovdqa (.avx (.xmm .mm9)) (.mem (aaxOp 1)))),
   .instr (.avx .W64 .W256 (.vmovaps (.avx (.ymm .mm2)) (.mem (aaxOp 2)))),
   .instr (.avx .W64 .W256 (.vmovdqa (.avx (.ymm .mm15)) (.mem (aaxOp 3)))),
   .instr (.avx .W64 .W128 (.vmovaps (.mem (aaxOp 4)) (.avx (.xmm .mm3)))),
   .instr (.avx .W64 .W128 (.vmovdqa (.mem (aaxOp 5)) (.avx (.xmm .mm10)))),
   .instr (.regular .W64 .W64 (.shlx (.low .rax .W64) (.mem (aaxOp 6)) (.low .rcx .W64))),
   .instr (.regular .W64 .W64 (.sarx (.low .r9 .W64) (.mem (aaxOp 7)) (.low .r14 .W64))),
   .instr (.regular .W64 .W64 (.shrx (.low .rdx .W64) (.mem (aaxOp 8)) (.low .rdx .W64))),
   .instr (.regular .W64 .W32 (.shlx (.low .r11 .W32) (.mem (aaxOp 9)) (.low .rbx .W32))),
   .instr (.regular .W64 .W32 (.sarx (.low .rsi .W32) (.mem (aaxOp 10)) (.low .r8 .W32))),
   .instr (.regular .W64 .W32 (.shrx (.low .r15 .W32) (.mem (aaxOp 11)) (.low .rax .W32))),
   .instr (.regular .W64 .W64 (.rorx (.low .rdi .W64) (.mem (aaxOp 12)) (.int64 4))),
   .instr (.regular .W64 .W32 (.rorx (.low .r12 .W32) (.mem (aaxOp 13)) (.int64 35)))]

theorem vexAProg_classified : allInstrs vexAB vexAProg = true := by decide +kernel

theorem vexAProg_progIn : ProgIn S_extX vexAProg := progIn_extX_of_vexA vexAProg_classified

/-- Neighbouring forms the classifier rejects. -/
theorem vexAB_rejects :
    [Instr.avx .W64 .W256 (.vmovaps (.mem (aaxOp 0)) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovdqa (.mem (aaxOp 2)) (.avx (.ymm .mm1))),
     .avx .W32 .W128 (.vmovaps (.avx (.xmm .mm1)) (.mem (aaxOp 1))),
     .avx .W32 .W128 (.vmovdqa (.mem (aaxOp 3)) (.avx (.xmm .mm1))),
     .regular .W32 .W64 (.shlx (.low .rax .W64) (.mem (aaxOp 3)) (.low .rcx .W64)),
     .regular .W32 .W32 (.rorx (.low .rax .W32) (.mem (aaxOp 3)) (.int64 3)),
     .regular .W64 .W16 (.sarx (.low .rax .W16) (.mem (aaxOp 1)) (.low .rcx .W16))].all
      (fun i => !vexAB i) = true := by
  decide +kernel

/-! ## A run through `headline_extX` -/

/-- The four witness directives. -/
def tvaProg : Program :=
  [.instr (.regular .W64 .W64 (.shlx (.low .r8 .W64) (.mem ⟨some .rip, none, .int64 0x1FEFF7⟩)
     (.low .rdx .W64))),
   .instr (.regular .W64 .W32 (.rorx (.low .r10 .W32)
     (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 8⟩) (.int64 37))),
   .instr (.avx .W64 .W128 (.vmovaps (.avx (.xmm .mm2)) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.avx .W64 .W128 (.vmovdqa (.avx (.xmm .mm3)) (.avx (.xmm .mm2))))]

theorem tvaProg_classified : allInstrs vexAB tvaProg = true := by decide +kernel

theorem tvaProg_progIn : ProgIn S_extX tvaProg := progIn_extX_of_vexA tvaProg_classified

/-- The bytes of each directive of `tvaProg` under `Enc.encX` and the default hint. -/
def tvaBytes : List (List Nat) :=
  [[0xC4, 0x62, 0xE9, 0xF7, 0x05, 0xF7, 0xEF, 0x1F, 0x00],
   [0xC4, 0x63, 0x7B, 0xF0, 0x14, 0x8D, 0x08, 0x00, 0x00, 0x00, 0x25],
   [0xC5, 0xF8, 0x28, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00],
   [0xC5, 0xF9, 0x6F, 0xDA]]

/-- `tvaProg` at 0x401000, no GOT. -/
def tvaImage : Image := ⟨0x401000, tvaProg, tvaBytes, []⟩

theorem tva_wf : tvaImage.WF := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem tvaImage_checkX : tvaImage.checkX = true := by decide +kernel

/-- The `Host` of `tvaProg`. -/
@[instance_reducible] def tvaHost : Host := tvaImage.host tva_wf

theorem tva_end :
    tvaImage.base + (tvaImage.exeProg.map (·.size)).sum = 0x401021 := by
  decide +kernel

/-- The general registers before directive `k` of the run (`k ≤ 4`). -/
def tvaRegs : Nat → Reg64s
  | 0 => { rdx := 68, rcx := 0x180000 }
  | 1 => { rdx := 68, rcx := 0x180000, r8 := 0x8078685F40302810 }
  | _ => { rdx := 68, rcx := 0x180000, r8 := 0x8078685F40302810, r10 := 0x48605C50 }

theorem take_zx128 (y : BitVec 128) : (y.zeroExtend 512).take 128 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]
  omega

section
attribute [local instance] tvaHost

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem tva_codeDisjointX (hints : Nat → Enc.encX.Hint) :
    CodeDisjoint Enc.encX hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt tva_wf tva_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem tva_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  tvaImage.encodableX tva_wf tvaImage_checkX

theorem tvaHost_progIn : ProgIn S_extX Host.prog := tvaProg_progIn

private theorem tva_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.shlx (.low .r8 .W64)
      (.mem ⟨some .rip, none, .int64 0x1FEFF7⟩) (.low .rdx .W64))) : Directive) := rfl

private theorem tva_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.rorx (.low .r10 .W32)
      (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 8⟩) (.int64 37))) : Directive) := rfl

private theorem tva_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 (.vmovaps (.avx (.xmm .mm2))
      (.mem ⟨none, none, .int64 0x600000⟩))) : Directive) := rfl

private theorem tva_prog_3 :
    Host.prog[3]? = some (.instr (.avx .W64 .W128 (.vmovdqa (.avx (.xmm .mm3))
      (.avx (.xmm .mm2)))) : Directive) := rfl

private theorem tva_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem tva_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startTVA : MachineState := ⟨{ regs := tvaRegs 0, dmem := msMem }, Host.addrOf 0⟩

/-- `R` holds for `startTVA`. -/
theorem startTVA_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startTVA σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne tva_encodableX
    (tvaImage.codeConsistentX tva_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (tva_canonical 0 (by omega)) (tva_codeDisjointX _)

/-- Before directive `k`: the registers `tvaRegs k` and the data memory `msMem`. -/
def tvaAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = tvaRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k` from its parts (as `aax_post`). -/
private theorem tva_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = tvaRegs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((tvaRegs (k + 1)).get64 .rsp)) :
    tvaAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, tva_next k hk⟩, ?_, hrsp⟩
  rw [tva_next k hk]
  exact tva_canonical (k + 1) (by omega)

/-- Directive 0, `shlx r8, qword [rip + 0x1feff7], rdx` (reads 0x600000). -/
theorem tva_step_0 : ∀ s, tvaAt 0 s → step1C s (tvaAt 1) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tva_prog_0 hp]
  refine (shxM64Any_instrEffect (p := 1) _ _ _ _ _ _ (.inl rfl)).mpr ?_
  refine load_at (a' := 0x600000#64) (by simp only [addrMA]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_0_8) ?_
  exact tva_post (k := 0) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Directive 1, `rorx r10d, dword [rcx*4 + 8], 37` (reads 0x600008). -/
theorem tva_step_1 : ∀ s, tvaAt 1 s → step1C s (tvaAt 2) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tva_prog_1 hp, rorxM32Any_instrEffect]
  refine load_at (a' := 0x600008#64) (by simp only [addrMA]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_8_4) ?_
  exact tva_post (k := 1) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Before directive 3: `tvaAt 3` and the low 128 bits of xmm2 are `aaxXmm2`. -/
def tvaAt3 (s : MachineState) : Prop :=
  tvaAt 3 s ∧ (s.data.zmms.get512 .mm2).take 128 = aaxXmm2

/-- Directive 2, `vmovaps xmm2, [0x600000]` (16-byte aligned; reads 0x600000-0x60000f). -/
theorem tva_step_2 : ∀ s, tvaAt 2 s → step1C s tvaAt3 := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tva_prog_2 hp]
  show (vloadEffXAnyC 2 .mm2 ⟨none, none, .int64 0x600000⟩ s.data true).All _
  have ha : krAddrAny s.data.regs ⟨none, none, .int64 0x600000⟩ (Sse.rngOf 2) = 0x600000#64 := by
    rw [hr]; decide +kernel
  simp only [vloadEffXAnyC]
  rw [ha]
  refine Sse.loadAvx_intro (fun _ => by decide) (hm ▸ msMem_0_16) ?_
  have hp' := tva_post (k := 2) (by omega) rfl (by rw [hr]; rfl) hm (by decide +kernel)
    (r := s.data.regs) (dm := s.data.dmem)
    (z := s.data.zmms.set512 .mm2 ((BitVec.ofInt 128 (Int.ofBytes msBytes)).zeroExtend 512))
    (st := s.data.status) (df := s.data.df)
  refine ⟨⟨hp'.1, ?_⟩, hp'.2⟩
  show ((BitVec.ofInt 128 (Int.ofBytes msBytes)).zeroExtend 512).take 128 = aaxXmm2
  rw [take_zx128, aaxXmm2_ofBytes]

/-- At directive 4: `tvaAt 4` and the low 128 bits of xmm3 are `aaxXmm2`. -/
def tvaEnd (s : MachineState) : Prop :=
  tvaAt 4 s ∧ (s.data.zmms.get512 .mm3).take 128 = aaxXmm2

/-- Directive 3, `vmovdqa xmm3, xmm2`. -/
theorem tva_step_3 : ∀ s, tvaAt3 s → step1C s tvaEnd := by
  intro s ⟨⟨hr, hm, hp⟩, hx⟩
  unfold step1C
  rw [step1_eq_instrEffect tva_prog_3 hp]
  have hp' := tva_post (k := 3) (by omega) rfl (by rw [hr]; rfl) hm (by decide +kernel)
    (r := s.data.regs) (dm := s.data.dmem)
    (z := s.data.zmms.set512 .mm3 (((s.data.zmms.get512 .mm2).take 128).zeroExtend 512))
    (st := s.data.status) (df := s.data.df)
  refine ⟨⟨hp'.1, ?_⟩, hp'.2⟩
  show (((s.data.zmms.get512 .mm2).take 128).zeroExtend 512).take 128 = aaxXmm2
  rw [take_zx128, hx]

/-- Kraken: from `startTVA`, the four directives reach `tvaEnd`. -/
theorem tva_run : Eventually step1C tvaEnd startTVA :=
  .step _ _ (tva_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (tva_step_1 s h) fun s h =>
  .step _ _ (tva_step_2 s h) fun s h =>
  .step _ _ (tva_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_extX` on `tvaHost` from `startTVA`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 4 with the registers `tvaRegs 4` (r8 =
0x8078685F40302810, r10 = 0x48605C50) and the low 128 bits of xmm3 `aaxXmm2`. -/
theorem headline_extX_vexA_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := tvaHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startTVA σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = tvaRegs 4 ∧
        (s'.data.zmms.get512 .mm3).take 128 = aaxXmm2 ∧ s'.pc = Host.addrOf 4 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := tvaHost
  obtain ⟨σ, hR⟩ := startTVA_R hne
  obtain ⟨n, σ', s', hrun, ⟨⟨hr, -, hpc⟩, hx⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startTVA σ _ tvaHost_progIn
      tva_encodableX hR tva_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startTVA σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
