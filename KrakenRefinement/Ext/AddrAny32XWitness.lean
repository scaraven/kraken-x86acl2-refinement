import KrakenRefinement.Ext.VexAWitness

/-!
# Stage T2 (`S_addrAny32X`): the batch in `S_extX`, its classifier, and a run through `headline_extX`

* `addrAny32X_le_extX`, `progIn_extX_of_addrAny32X`: `S_addrAny32X ⊆ S_extX` and
  `ProgIn S_extX p` from the classifier `Sim.AddrAny32X.addrAny32XB`;
* `a32xProg`: one instruction of each of the 34 forms, the memory operands alternating between
  a base register with an index and no base with an index; `a32xProg_classified` checks it by
  kernel evaluation, and `addrAny32XB_rejects` that the classifier rejects the neighbours outside
  the batch: a rip-relative operand at address size 32, the ymm stores (I-7), address size 16;
* `tvbHost` lays out `tvbProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
  (`tvbImage_checkX`, by kernel evaluation; `objdump -D -b binary -mi386:x86-64` decodes them to
  the same four instructions):

```
0x401000  67 c4 62 e9 f7 04 8d 00 00 00 00  shlx r8, qword [ecx*4], rdx        (index only)
0x40100b  67 c4 63 7b f0 56 08 25           rorx r10d, dword [esi + 8], 37
0x401013  67 c5 f8 28 14 25 00 00 60 00     vmovaps xmm2, [0x600000]          (absolute)
0x40101d  67 f3 0f 6f 1e                    movdqu xmm3, [esi]
```

  With `msBytes` (`Ext/MemSrcWitness.lean`) at 0x600000, rdx = 68, rcx = 0xFFFFFFFF00180000 and
  rsi = 0x5A5A5A5A00600000 (high halves the 32-bit address ignores; at address size 64 both
  operands would be non-canonical), `tvb_run` is a Kraken run through the four directives: `shlx`
  shifts the qword at 4 * 0x180000 = 0x600000, 0x88078685F4030281, left by 4 (r8 =
  0x8078685F40302810); `rorx` rotates the dword at 0x600008, 0x0C0B8A09, right by 5 (r10 =
  0x48605C50); the aligned load and `movdqu` read the 16 bytes at 0x600000 into xmm2 and xmm3
  (`aaxXmm2`). The values are those of `Ext/VexAWitness.lean` (computed independently, Python).
  `headline_extX_a32x_witness` applies `headline_extX`; its conclusion includes r8, r10 and the
  low 128 bits of xmm2 and xmm3.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.AddrAny32X

namespace KrakenRefinement.Ext

/-! ## The batch in `S_extX` -/

-- `or_true` closes the goal while `S_addrAny32X` is the last disjunct of `S_C`, `true_or` once a
-- batch follows it; the linter flags whichever is unused.
set_option linter.unusedSimpArgs false in
/-- The batch `S_addrAny32X` is contained in `S_extX`. -/
theorem addrAny32X_le_extX : ∀ i, S_addrAny32X i → S_extX i := fun _ h => by
  simp only [S_extX, S_C, h, true_or, or_true]

/-- `ProgIn S_extX` from the batch classifier. -/
theorem progIn_extX_of_addrAny32X {p : Program} (h : allInstrs addrAny32XB p = true) :
    ProgIn S_extX p :=
  progIn_of_all (fun _ hi => addrAny32X_le_extX _ (addrAny32XB_sound hi)) h

/-- The two address-size-32 operands of `a32xProg`: a base register with an index, no base with
an index. -/
def a32xOp (k : Nat) : AddrExpr :=
  if k % 2 = 0 then ⟨some (.reg .rsi), some ⟨.r9, .W64⟩, .int64 16⟩
  else ⟨none, some ⟨.rcx, .W32⟩, .int64 (-32)⟩

/-- One instruction of each form of `S_addrAny32X`. -/
def a32xProg : Program :=
  [.instr (.avx .W32 .W128 (.movups (.avx (.xmm .mm1)) (.mem (a32xOp 1)))),
   .instr (.avx .W32 .W128 (.movaps (.avx (.xmm .mm1)) (.mem (a32xOp 2)))),
   .instr (.avx .W32 .W128 (.movdqu (.avx (.xmm .mm1)) (.mem (a32xOp 3)))),
   .instr (.avx .W32 .W128 (.movdqa (.avx (.xmm .mm1)) (.mem (a32xOp 4)))),
   .instr (.avx .W32 .W128 (.movups (.mem (a32xOp 5)) (.avx (.xmm .mm9)))),
   .instr (.avx .W32 .W128 (.movaps (.mem (a32xOp 6)) (.avx (.xmm .mm9)))),
   .instr (.avx .W32 .W128 (.movdqu (.mem (a32xOp 7)) (.avx (.xmm .mm9)))),
   .instr (.avx .W32 .W128 (.movdqa (.mem (a32xOp 8)) (.avx (.xmm .mm9)))),
   .instr (.avx .W32 .W128 (.paddd (.avx (.xmm .mm2)) (.mem (a32xOp 9)))),
   .instr (.avx .W32 .W128 (.pshufd (.avx (.xmm .mm3)) (.mem (a32xOp 10)) (.int64 27))),
   .instr (.avx .W32 .W128 (.vmovups (.avx (.xmm .mm4)) (.mem (a32xOp 11)))),
   .instr (.avx .W32 .W128 (.vmovdqu (.avx (.xmm .mm4)) (.mem (a32xOp 12)))),
   .instr (.avx .W32 .W256 (.vmovups (.avx (.ymm .mm12)) (.mem (a32xOp 13)))),
   .instr (.avx .W32 .W256 (.vmovdqu (.avx (.ymm .mm12)) (.mem (a32xOp 14)))),
   .instr (.avx .W32 .W128 (.vmovups (.mem (a32xOp 15)) (.avx (.xmm .mm5)))),
   .instr (.avx .W32 .W128 (.vmovdqu (.mem (a32xOp 16)) (.avx (.xmm .mm5)))),
   .instr (.avx .W32 .W128 (.vpaddd (.avx (.xmm .mm6)) (.avx (.xmm .mm7)) (.mem (a32xOp 17)))),
   .instr (.avx .W32 .W256 (.vpaddd (.avx (.ymm .mm8)) (.avx (.ymm .mm10)) (.mem (a32xOp 18)))),
   .instr (.regular .W32 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64) (.mem (a32xOp 19)))),
   .instr (.regular .W32 .W32 (.mulx (.low .r11 .W32) (.low .rbx .W32) (.mem (a32xOp 20)))),
   .instr (.avx .W32 .W128 (.vmovaps (.avx (.xmm .mm1)) (.mem (a32xOp 21)))),
   .instr (.avx .W32 .W128 (.vmovdqa (.avx (.xmm .mm1)) (.mem (a32xOp 22)))),
   .instr (.avx .W32 .W256 (.vmovaps (.avx (.ymm .mm2)) (.mem (a32xOp 23)))),
   .instr (.avx .W32 .W256 (.vmovdqa (.avx (.ymm .mm2)) (.mem (a32xOp 24)))),
   .instr (.avx .W32 .W128 (.vmovaps (.mem (a32xOp 25)) (.avx (.xmm .mm3)))),
   .instr (.avx .W32 .W128 (.vmovdqa (.mem (a32xOp 26)) (.avx (.xmm .mm3)))),
   .instr (.regular .W32 .W64 (.shlx (.low .r8 .W64) (.mem (a32xOp 27)) (.low .rdx .W64))),
   .instr (.regular .W32 .W64 (.sarx (.low .r8 .W64) (.mem (a32xOp 28)) (.low .rdx .W64))),
   .instr (.regular .W32 .W64 (.shrx (.low .r8 .W64) (.mem (a32xOp 29)) (.low .rdx .W64))),
   .instr (.regular .W32 .W32 (.shlx (.low .r13 .W32) (.mem (a32xOp 30)) (.low .rdx .W32))),
   .instr (.regular .W32 .W32 (.sarx (.low .r13 .W32) (.mem (a32xOp 31)) (.low .rdx .W32))),
   .instr (.regular .W32 .W32 (.shrx (.low .r13 .W32) (.mem (a32xOp 32)) (.low .rdx .W32))),
   .instr (.regular .W32 .W64 (.rorx (.low .r10 .W64) (.mem (a32xOp 33)) (.int64 37))),
   .instr (.regular .W32 .W32 (.rorx (.low .r12 .W32) (.mem (a32xOp 34)) (.int64 35)))]

theorem a32xProg_classified : allInstrs addrAny32XB a32xProg = true := by decide +kernel

theorem a32xProg_progIn : ProgIn S_extX a32xProg := progIn_extX_of_addrAny32X a32xProg_classified

/-- Neighbouring forms the classifier rejects: a rip-relative operand at address size 32, the
ymm stores (I-7), address size 16, `mulx` at 16 bits. -/
theorem addrAny32XB_rejects :
    [Instr.avx .W32 .W128 (.vmovaps (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 64⟩)),
     .avx .W32 .W128 (.movdqu (.mem ⟨some .rip, none, .int64 64⟩) (.avx (.xmm .mm1))),
     .regular .W32 .W64 (.shlx (.low .rax .W64) (.mem ⟨some .rip, none, .int64 8⟩)
       (.low .rcx .W64)),
     .avx .W32 .W256 (.vmovups (.mem (a32xOp 0)) (.avx (.ymm .mm1))),
     .avx .W32 .W256 (.vmovaps (.mem (a32xOp 1)) (.avx (.ymm .mm1))),
     .avx .W16 .W128 (.movups (.avx (.xmm .mm1)) (.mem (a32xOp 0))),
     .regular .W16 .W32 (.rorx (.low .rax .W32) (.mem (a32xOp 1)) (.int64 3)),
     .regular .W32 .W16 (.mulx (.low .rax .W16) (.low .rbx .W16) (.mem (a32xOp 0)))].all
      (fun i => !addrAny32XB i) = true := by
  decide +kernel

/-! ## A run through `headline_extX` -/

/-- The four witness directives. -/
def tvbProg : Program :=
  [.instr (.regular .W32 .W64 (.shlx (.low .r8 .W64) (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩)
     (.low .rdx .W64))),
   .instr (.regular .W32 .W32 (.rorx (.low .r10 .W32)
     (.mem ⟨some (.reg .rsi), none, .int64 8⟩) (.int64 37))),
   .instr (.avx .W32 .W128 (.vmovaps (.avx (.xmm .mm2)) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.avx .W32 .W128 (.movdqu (.avx (.xmm .mm3)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)))]

theorem tvbProg_classified : allInstrs addrAny32XB tvbProg = true := by decide +kernel

theorem tvbProg_progIn : ProgIn S_extX tvbProg := progIn_extX_of_addrAny32X tvbProg_classified

/-- The bytes of each directive of `tvbProg` under `Enc.encX` and the default hint. -/
def tvbBytes : List (List Nat) :=
  [[0x67, 0xC4, 0x62, 0xE9, 0xF7, 0x04, 0x8D, 0x00, 0x00, 0x00, 0x00],
   [0x67, 0xC4, 0x63, 0x7B, 0xF0, 0x56, 0x08, 0x25],
   [0x67, 0xC5, 0xF8, 0x28, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00],
   [0x67, 0xF3, 0x0F, 0x6F, 0x1E]]

/-- `tvbProg` at 0x401000, no GOT. -/
def tvbImage : Image := ⟨0x401000, tvbProg, tvbBytes, []⟩

theorem tvb_wf : tvbImage.WF := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem tvbImage_checkX : tvbImage.checkX = true := by decide +kernel

/-- The `Host` of `tvbProg`. -/
@[instance_reducible] def tvbHost : Host := tvbImage.host tvb_wf

theorem tvb_end :
    tvbImage.base + (tvbImage.exeProg.map (·.size)).sum = 0x401022 := by
  decide +kernel

/-- The general registers before directive `k` of the run (`k ≤ 4`). -/
def tvbRegs : Nat → Reg64s
  | 0 => { rdx := 68, rcx := 0xFFFFFFFF00180000, rsi := 0x5A5A5A5A00600000 }
  | 1 => { rdx := 68, rcx := 0xFFFFFFFF00180000, rsi := 0x5A5A5A5A00600000,
           r8 := 0x8078685F40302810 }
  | _ => { rdx := 68, rcx := 0xFFFFFFFF00180000, rsi := 0x5A5A5A5A00600000,
           r8 := 0x8078685F40302810, r10 := 0x48605C50 }

private theorem take_replaceLow (x : BitVec 512) (v : BitVec 128) :
    (x.replaceLow v).take 128 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.take, BitVec.replaceLow, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  rw [show (x.drop 128).append v = x.drop 128 ++ v from rfl, BitVec.getLsbD_append]
  simp [hi]
  omega

section
attribute [local instance] tvbHost

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem tvb_codeDisjointX (hints : Nat → Enc.encX.Hint) :
    CodeDisjoint Enc.encX hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt tvb_wf tvb_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem tvb_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  tvbImage.encodableX tvb_wf tvbImage_checkX

theorem tvbHost_progIn : ProgIn S_extX Host.prog := tvbProg_progIn

private theorem tvb_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W32 .W64 (.shlx (.low .r8 .W64)
      (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) (.low .rdx .W64))) : Directive) := rfl

private theorem tvb_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W32 .W32 (.rorx (.low .r10 .W32)
      (.mem ⟨some (.reg .rsi), none, .int64 8⟩) (.int64 37))) : Directive) := rfl

private theorem tvb_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W32 .W128 (.vmovaps (.avx (.xmm .mm2))
      (.mem ⟨none, none, .int64 0x600000⟩))) : Directive) := rfl

private theorem tvb_prog_3 :
    Host.prog[3]? = some (.instr (.avx .W32 .W128 (.movdqu (.avx (.xmm .mm3))
      (.mem ⟨some (.reg .rsi), none, .int64 0⟩))) : Directive) := rfl

private theorem tvb_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem tvb_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startTVB : MachineState := ⟨{ regs := tvbRegs 0, dmem := msMem }, Host.addrOf 0⟩

/-- `R` holds for `startTVB`. -/
theorem startTVB_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startTVB σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne tvb_encodableX
    (tvbImage.codeConsistentX tvb_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (tvb_canonical 0 (by omega)) (tvb_codeDisjointX _)

/-- Before directive `k`: the registers `tvbRegs k` and the data memory `msMem`. -/
def tvbAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = tvbRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k` from its parts (as `aax_post`). -/
private theorem tvb_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = tvbRegs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((tvbRegs (k + 1)).get64 .rsp)) :
    tvbAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, tvb_next k hk⟩, ?_, hrsp⟩
  rw [tvb_next k hk]
  exact tvb_canonical (k + 1) (by omega)

/-- Directive 0, `shlx r8, qword [ecx*4], rdx` (reads 0x600000). -/
theorem tvb_step_0 : ∀ s, tvbAt 0 s → step1C s (tvbAt 1) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tvb_prog_0 hp]
  refine (shxM64A32_instrEffect (p := 1) _ _ _ _ _ _ (.inl rfl)).mpr ?_
  refine load_at (a' := 0x600000#64) (by simp only [addrMA32A]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_0_8) ?_
  exact tvb_post (k := 0) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Directive 1, `rorx r10d, dword [esi + 8], 37` (reads 0x600008). -/
theorem tvb_step_1 : ∀ s, tvbAt 1 s → step1C s (tvbAt 2) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tvb_prog_1 hp, rorxM32A32_instrEffect]
  refine load_at (a' := 0x600008#64) (by simp only [addrMA32A]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_8_4) ?_
  exact tvb_post (k := 1) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Before directive 3: `tvbAt 3` and the low 128 bits of xmm2 are `aaxXmm2`. -/
def tvbAt3 (s : MachineState) : Prop :=
  tvbAt 3 s ∧ (s.data.zmms.get512 .mm2).take 128 = aaxXmm2

/-- Directive 2, `vmovaps xmm2, [0x600000]` at address size 32 (16-byte aligned; reads
0x600000-0x60000f). -/
theorem tvb_step_2 : ∀ s, tvbAt 2 s → step1C s tvbAt3 := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect tvb_prog_2 hp]
  show (vloadEffX32C 2 .mm2 ⟨none, none, .int64 0x600000⟩ s.data true).All _
  have ha : krAddrAny32 s.data.regs ⟨none, none, .int64 0x600000⟩ (Sse.rngOf 2) = 0x600000#64 := by
    rw [hr]; decide +kernel
  simp only [vloadEffX32C]
  rw [ha]
  refine Sse.loadAvx_intro (fun _ => by decide) (hm ▸ msMem_0_16) ?_
  have hp' := tvb_post (k := 2) (by omega) rfl (by rw [hr]; rfl) hm (by decide +kernel)
    (r := s.data.regs) (dm := s.data.dmem)
    (z := s.data.zmms.set512 .mm2 ((BitVec.ofInt 128 (Int.ofBytes msBytes)).zeroExtend 512))
    (st := s.data.status) (df := s.data.df)
  refine ⟨⟨hp'.1, ?_⟩, hp'.2⟩
  show ((BitVec.ofInt 128 (Int.ofBytes msBytes)).zeroExtend 512).take 128 = aaxXmm2
  rw [take_zx128, aaxXmm2_ofBytes]

/-- At directive 4: `tvbAt 4` and the low 128 bits of xmm2 and xmm3 are `aaxXmm2`. -/
def tvbEnd (s : MachineState) : Prop :=
  tvbAt 4 s ∧ (s.data.zmms.get512 .mm2).take 128 = aaxXmm2 ∧
    (s.data.zmms.get512 .mm3).take 128 = aaxXmm2

/-- Directive 3, `movdqu xmm3, [esi]` at address size 32 (reads 0x600000-0x60000f). -/
theorem tvb_step_3 : ∀ s, tvbAt3 s → step1C s tvbEnd := by
  intro s ⟨⟨hr, hm, hp⟩, hx⟩
  unfold step1C
  rw [step1_eq_instrEffect tvb_prog_3 hp]
  show (sseLoadEff32 3 .mm3 ⟨some (.reg .rsi), none, .int64 0⟩ s.data false).All _
  have ha : krAddrAny32 s.data.regs ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf 3) =
      0x600000#64 := by
    rw [hr]; decide +kernel
  simp only [sseLoadEff32]
  rw [ha]
  refine Sse.loadAvx_intro (fun h => by cases h) (hm ▸ msMem_0_16) ?_
  have hp' := tvb_post (k := 3) (by omega) rfl (by rw [hr]; rfl) hm (by decide +kernel)
    (r := s.data.regs) (dm := s.data.dmem)
    (z := s.data.zmms.set512 .mm3
      ((s.data.zmms.get512 .mm3).replaceLow (BitVec.ofInt 128 (Int.ofBytes msBytes))))
    (st := s.data.status) (df := s.data.df)
  refine ⟨⟨hp'.1, ?_, ?_⟩, hp'.2⟩
  · exact hx
  · show ((s.data.zmms.get512 .mm3).replaceLow (BitVec.ofInt 128 (Int.ofBytes msBytes))).take 128 =
      aaxXmm2
    rw [take_replaceLow, aaxXmm2_ofBytes]

/-- Kraken: from `startTVB`, the four directives reach `tvbEnd`. -/
theorem tvb_run : Eventually step1C tvbEnd startTVB :=
  .step _ _ (tvb_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (tvb_step_1 s h) fun s h =>
  .step _ _ (tvb_step_2 s h) fun s h =>
  .step _ _ (tvb_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_extX` on `tvbHost` from `startTVB`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 4 with the registers `tvbRegs 4` (r8 =
0x8078685F40302810, r10 = 0x48605C50) and the low 128 bits of xmm2 and xmm3 `aaxXmm2`. -/
theorem headline_extX_a32x_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := tvbHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startTVB σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = tvbRegs 4 ∧
        (s'.data.zmms.get512 .mm2).take 128 = aaxXmm2 ∧
        (s'.data.zmms.get512 .mm3).take 128 = aaxXmm2 ∧ s'.pc = Host.addrOf 4 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := tvbHost
  obtain ⟨σ, hR⟩ := startTVB_R hne
  obtain ⟨n, σ', s', hrun, ⟨⟨hr, -, hpc⟩, hx2, hx⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startTVB σ _ tvbHost_progIn
      tvb_encodableX hR tvb_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hx2, hx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startTVB σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
