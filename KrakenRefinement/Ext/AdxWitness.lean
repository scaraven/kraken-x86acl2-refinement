import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Adx
import KrakenRefinement.Ext.AddrAnyWitness

/-!
# Stage P5 (round 4, `Adx`): non-vacuity of `headline_ext` through `adcx` and `adox`

`adxHost` lays out `adxWProg` at 0x401000 with the bytes the encoder emits under the default hint
(`adxImage_check`, by kernel evaluation; the 32 bytes equal GNU `as` output,
`test/hw/r4-P5/witness-as.out`):

```
0x401000  66 48 0f 38 f6 c3              adcx rax, rbx
0x401006  f3 44 0f 38 f6 c9              adox r9d, ecx
0x40100c  66 48 0f 38 f6 14 25 00 00 60 00
                                         adcx rdx, qword ptr [0x600000]
0x401017  f3 0f 38 f6 b3 07 00 60 00     adox esi, dword ptr [rbx + 0x600007]
```

One directive per cell kind (`adcx`/`adox`, 64/32 bits, register/memory source). `adx_run` is a
Kraken run through the four directives from `startAdx` (rax = 2^64 - 1, rbx = 1, rcx = 2,
rdx = rsi = 0, r9 = 0x12345678ffffffff; CF = 0, OF = 1, PF = ZF = 1) over the data bytes
`msBytes` at 0x600000 (`Ext/MemSrcWitness.lean`): the `adcx` makes rax = 0 with CF = 1; the
`adox` adds ecx, r9d and OF into r9 = 2 (upper half cleared), OF = 1; the second `adcx` adds the
quadword at 0x600000 (0x88078685f4030281) and CF into rdx = 0x88078685f4030282, CF = 0; the
second `adox` the dword at 0x600008 (0x0c0b8a09) and OF into rsi = 0x0c0b8a0a, OF = 0. PF, AF,
ZF and SF stay as they were (`adxSt`). `headline_ext_adx_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Adx
  KrakenRefinement.Sim.Rep KrakenRefinement.Sim.Adx.Classify KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- One directive per operation, width and source kind. -/
def adxWProg : Program :=
  [.instr (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W32 (.adox (.low .r9 .W32) (.reg (.low .rcx .W32)))),
   .instr (.regular .W64 .W64 (.adcx (.low .rdx .W64) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W32 (.adox (.low .rsi .W32)
     (.mem ⟨some (.reg .rbx), none, .int64 0x600007⟩)))]

theorem adxWProg_classified : allInstrs adxB adxWProg = true := by decide +kernel

theorem adxWProg_progIn : ProgIn S_ext adxWProg := progIn_ext_of_adx adxWProg_classified

/-- The bytes of each directive of `adxWProg` under the default hint. -/
def adxWBytes : List (List Nat) :=
  [[0x66, 0x48, 0x0F, 0x38, 0xF6, 0xC3],
   [0xF3, 0x44, 0x0F, 0x38, 0xF6, 0xC9],
   [0x66, 0x48, 0x0F, 0x38, 0xF6, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00],
   [0xF3, 0x0F, 0x38, 0xF6, 0xB3, 0x07, 0x00, 0x60, 0x00]]

/-- `adxWProg` at 0x401000, no GOT. -/
def adxImage : Image := ⟨0x401000, adxWProg, adxWBytes, []⟩

theorem adx_wf : adxImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem adxImage_check : adxImage.check = true := by decide +kernel

/-- The `Host` of `adxWProg`. -/
@[instance_reducible] def adxHost : Host := adxImage.host adx_wf

/-- The general registers before directive `k` of the run (`k ≤ 4`). -/
def adxRegs : Nat → Reg64s
  | 0 => { rax := 0xFFFFFFFFFFFFFFFF, rbx := 1, rcx := 2, rdx := 0, rsi := 0,
           r9 := 0x12345678FFFFFFFF }
  | 1 => { rax := 0, rbx := 1, rcx := 2, rdx := 0, rsi := 0, r9 := 0x12345678FFFFFFFF }
  | 2 => { rax := 0, rbx := 1, rcx := 2, rdx := 0, rsi := 0, r9 := 2 }
  | 3 => { rax := 0, rbx := 1, rcx := 2, rdx := 0x88078685F4030282, rsi := 0, r9 := 2 }
  | _ => { rax := 0, rbx := 1, rcx := 2, rdx := 0x88078685F4030282, rsi := 0x0C0B8A0A,
           r9 := 2 }

/-- The status flags (CF, PF, AF, ZF, SF, OF) before directive `k` of the run (`k ≤ 4`). -/
def adxSt : Nat → StatusFlags
  | 0 => ⟨false, true, false, true, false, true⟩
  | 1 => ⟨true, true, false, true, false, true⟩
  | 2 => ⟨true, true, false, true, false, true⟩
  | 3 => ⟨false, true, false, true, false, true⟩
  | _ => ⟨false, true, false, true, false, false⟩

section
attribute [local instance] adxHost

/-- Kraken's start state, at directive 0. -/
def startAdx : MachineState :=
  ⟨{ regs := adxRegs 0, status := adxSt 0, dmem := msMem }, Host.addrOf 0⟩

theorem adx_end : adxImage.base + (adxImage.exeProg.map (·.size)).sum = 0x401020 := by
  decide +kernel

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem adx_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt adx_wf adx_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem adx_encodable : Encodable Enc.enc (fun _ => {}) :=
  adxImage.encodable adx_wf adxImage_check

theorem adxHost_progIn : ProgIn S_ext Host.prog := adxWProg_progIn

private theorem adx_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.adcx (.low .rax .W64)
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem adx_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.adox (.low .r9 .W32)
      (.reg (.low .rcx .W32)))) : Directive) := rfl

private theorem adx_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W64 (.adcx (.low .rdx .W64)
      (.mem ⟨none, none, .int64 0x600000⟩))) : Directive) := rfl

private theorem adx_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W32 (.adox (.low .rsi .W32)
      (.mem ⟨some (.reg .rbx), none, .int64 0x600007⟩))) : Directive) := rfl

private theorem adx_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem adx_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startAdx`. -/
theorem startAdx_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startAdx σ :=
  rTotal Enc.enc (fun _ => {}) _ hne adx_encodable (adxImage.codeConsistent adx_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (adx_canonical 0 (by omega)) (adx_codeDisjoint _)

/-- Before directive `k`: the registers `adxRegs k`, the status flags `adxSt k`, the data memory
`msMem`. -/
def adxAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = adxRegs k ∧ s.data.status = adxSt k ∧ s.data.dmem = msMem ∧
    s.pc = Host.addrOf k

private theorem adx_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = adxRegs (k + 1))
    (hst : st = adxSt (k + 1)) (hm : dm = msMem) (hrsp : Canonical ((adxRegs (k + 1)).get64 .rsp)) :
    adxAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧ CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hst hm
  refine ⟨⟨rfl, rfl, rfl, adx_next k hk⟩, ?_, hrsp⟩
  rw [adx_next k hk]
  exact adx_canonical (k + 1) (by omega)

/-- Directive 0, `adcx rax, rbx` (rax becomes 0, CF 1). -/
theorem adx_step_0 : ∀ s, adxAt 0 s → step1C s (adxAt 1) := by
  rintro s ⟨hr, hs, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect adx_prog_0 hp, adcx64_instrEffect]
  refine adx_post (k := 0) (by omega) rfl ?_ ?_ hm (by decide +kernel)
  · rw [hr, hs]; decide +kernel
  · rw [hr, hs]; decide +kernel

/-- Directive 1, `adox r9d, ecx` (r9 becomes 2, OF stays 1). -/
theorem adx_step_1 : ∀ s, adxAt 1 s → step1C s (adxAt 2) := by
  rintro s ⟨hr, hs, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect adx_prog_1 hp, adox32_instrEffect]
  refine adx_post (k := 1) (by omega) rfl ?_ ?_ hm (by decide +kernel)
  · rw [hr, hs]; decide +kernel
  · rw [hr, hs]; decide +kernel

/-- Directive 2, `adcx rdx, [0x600000]` (reads 0x88078685f4030281; rdx becomes
0x88078685f4030282, CF 0). -/
theorem adx_step_2 : ∀ s, adxAt 2 s → step1C s (adxAt 3) := by
  rintro s ⟨hr, hs, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect adx_prog_2 hp, adcxM64_instrEffect]
  refine load_at (a' := 0x600000#64) (by rw [hr]; decide +kernel) (by rw [hm]; exact msMem_0_8) ?_
  refine adx_post (k := 2) (by omega) rfl ?_ ?_ hm (by decide +kernel)
  · rw [hr, hs]; decide +kernel
  · rw [hr, hs]; decide +kernel

/-- Directive 3, `adox esi, [rbx + 0x600007]` (reads 0x0c0b8a09 at 0x600008; rsi becomes
0x0c0b8a0a, OF 0). -/
theorem adx_step_3 : ∀ s, adxAt 3 s → step1C s (adxAt 4) := by
  rintro s ⟨hr, hs, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect adx_prog_3 hp, adoxM32_instrEffect]
  refine load_at (a' := 0x600008#64) (by rw [hr]; decide +kernel) (by rw [hm]; exact msMem_8_4) ?_
  refine adx_post (k := 3) (by omega) rfl ?_ ?_ hm (by decide +kernel)
  · rw [hr, hs]; decide +kernel
  · rw [hr, hs]; decide +kernel

/-- Kraken: from `startAdx`, the four directives reach `adxAt 4`. -/
theorem adx_run : Eventually step1C (adxAt 4) startAdx :=
  .step _ _ (adx_step_0 _ ⟨rfl, rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (adx_step_1 s h) fun s h =>
  .step _ _ (adx_step_2 s h) fun s h =>
  .step _ _ (adx_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `adxHost` from `startAdx`: a model run of at least one step to a state
`R`-related to a Kraken state at directive 4 with the registers `adxRegs 4` (rax = 0, r9 = 2,
rdx = 0x88078685f4030282, rsi = 0x0c0b8a0a) and the flags `adxSt 4` (CF = OF = 0). -/
theorem headline_ext_adx_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := adxHost
    ∃ σ, R Enc.enc (fun _ => {}) startAdx σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = adxRegs 4 ∧
        s'.data.status = adxSt 4 ∧ s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := adxHost
  obtain ⟨σ, hR⟩ := startAdx_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, hs, -, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startAdx σ _ adxHost_progIn adx_encodable hR adx_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hs, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startAdx σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
