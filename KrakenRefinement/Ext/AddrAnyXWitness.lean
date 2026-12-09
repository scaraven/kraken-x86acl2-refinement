import KrakenRefinement.Ext.AddrAnyX
import KrakenRefinement.Ext.MulxMemWitness
import KrakenRefinement.HeadlineExtX

/-!
# Stage S7 (`AddrAnyX`): non-vacuity of `headline_extX` through the new addressing modes

`aaxHost` lays out `aaxProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
(`aaxImage_checkX`, by kernel evaluation; the 37 bytes equal GNU `as` 2.42 output):

```
0x401000  c4 62 b3 f6 05 f7 ef 1f 00        mulx r8, r9, qword [rip + 0x1feff7]   (rip: 0x600000)
0x401009  c4 62 23 f6 14 8d 08 00 00 00     mulx r10d, r11d, dword [rcx*4 + 8]    (index only)
0x401013  c4 62 93 f6 24 25 08 00 60 00     mulx r12, r13, qword [0x600008]       (absolute)
0x40101d  f3 0f 6f 15 db ef 1f 00           movdqu xmm2, [rip + 0x1fefdb]         (rip: 0x600000)
```

Every premise of `headline_extX` holds on it (`ProgIn S_extX` from the classifier `addrAnyXB`,
`Encodable`, `R` for the start state by `rTotal`, with the 16 data bytes `msBytes` of
`Ext/MemSrcWitness.lean` at 0x600000), and `aax_run` is a Kraken run from `startAAX`
(rdx = 0xFFFFFFFF_80000003, rcx = 0x180000) through the four directives, each loading its
operand from `msMem` (`load_at`, `Sse.loadAvx_intro`): the rip-relative one at the end of its
instruction (0x401009) plus the displacement, 0x600000; the index-only one at
4 * 0x180000 + 8 = 0x600008; the absolute one at 0x600008; the legacy SSE load `movdqu`
(`SseMovLoadAny`, through `enc_sseMemAny`) the 16 bytes at the end of its instruction (0x401025)
plus the displacement, 0x600000, into the low 128 bits of xmm2 (`aaxXmm2`, the 16 bytes read
little-endian; the general registers do not change). The products (`aaxRegs 3`) were computed
independently (Python); the first two are those of `Ext/MulxMemWitness.lean`'s run, which reads
the same bytes with the same rdx.
`headline_extX_addrAnyX_witness` applies `headline_extX`; its conclusion includes the value of
xmm2.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
  KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-- The four witness directives: rip-relative, index-only, absolute `mulx`, rip-relative
`movdqu`. -/
def aaxProg : Program :=
  [.instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
     (.mem ⟨some .rip, none, .int64 0x1FEFF7⟩))),
   .instr (.regular .W64 .W32 (.mulx (.low .r10 .W32) (.low .r11 .W32)
     (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.mulx (.low .r12 .W64) (.low .r13 .W64)
     (.mem ⟨none, none, .int64 0x600008⟩))),
   .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm2)) (.mem ⟨some .rip, none, .int64 0x1FEFDB⟩)))]

theorem aaxProg_classified : allInstrs addrAnyXB aaxProg = true := by decide +kernel

theorem aaxProg_progIn : ProgIn S_extX aaxProg := progIn_extX_of_addrAnyX aaxProg_classified

/-- The bytes of each directive of `aaxProg` under `Enc.encX` and the default hint. -/
def aaxBytes : List (List Nat) :=
  [[0xC4, 0x62, 0xB3, 0xF6, 0x05, 0xF7, 0xEF, 0x1F, 0x00],
   [0xC4, 0x62, 0x23, 0xF6, 0x14, 0x8D, 0x08, 0x00, 0x00, 0x00],
   [0xC4, 0x62, 0x93, 0xF6, 0x24, 0x25, 0x08, 0x00, 0x60, 0x00],
   [0xF3, 0x0F, 0x6F, 0x15, 0xDB, 0xEF, 0x1F, 0x00]]

/-- `aaxProg` at 0x401000, no GOT. -/
def aaxImage : Image := ⟨0x401000, aaxProg, aaxBytes, []⟩

theorem aax_wf : aaxImage.WF := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem aaxImage_checkX : aaxImage.checkX = true := by decide +kernel

/-- The `Host` of `aaxProg`. -/
@[instance_reducible] def aaxHost : Host := aaxImage.host aax_wf

theorem aax_end :
    aaxImage.base + (aaxImage.exeProg.map (·.size)).sum = 0x401025 := by
  decide +kernel

/-- The general registers before directive `k` of the run (`k ≤ 4`; the `movdqu` leaves them). -/
def aaxRegs : Nat → Reg64s
  | 0 => { rdx := 0xFFFFFFFF80000003, rcx := 0x180000 }
  | 1 => { rdx := 0xFFFFFFFF80000003, rcx := 0x180000, r8 := 0x88078685AFFF3F3F,
           r9 := 0x9E1512515C090783 }
  | 2 => { rdx := 0xFFFFFFFF80000003, rcx := 0x180000, r8 := 0x88078685AFFF3F3F,
           r9 := 0x9E1512515C090783, r10 := 0x605C504, r11 := 0xA4229E1B }
  | _ => { rdx := 0xFFFFFFFF80000003, rcx := 0x180000, r8 := 0x88078685AFFF3F3F,
           r9 := 0x9E1512515C090783, r10 := 0x605C504, r11 := 0xA4229E1B,
           r12 := 0x100F0E0D04040302, r13 := 0xAA276522A4229E1B }

section
attribute [local instance] aaxHost

/-- No code byte is in `msMem` (0x600000-0x60000f). -/
theorem aax_codeDisjointX (hints : Nat → Enc.encX.Hint) :
    CodeDisjoint Enc.encX hints msMem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt aax_wf aax_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [msBytes] at h2
    omega

theorem aax_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  aaxImage.encodableX aax_wf aaxImage_checkX

theorem aaxHost_progIn : ProgIn S_extX Host.prog := aaxProg_progIn

private theorem aax_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64)
      (.mem ⟨some .rip, none, .int64 0x1FEFF7⟩))) : Directive) := rfl

private theorem aax_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W32 (.mulx (.low .r10 .W32) (.low .r11 .W32)
      (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 8⟩))) : Directive) := rfl

private theorem aax_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W64 (.mulx (.low .r12 .W64) (.low .r13 .W64)
      (.mem ⟨none, none, .int64 0x600008⟩))) : Directive) := rfl

private theorem aax_prog_3 :
    Host.prog[3]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm2))
      (.mem ⟨some .rip, none, .int64 0x1FEFDB⟩))) : Directive) := rfl

private theorem aax_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem aax_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startAAX : MachineState := ⟨{ regs := aaxRegs 0, dmem := msMem }, Host.addrOf 0⟩

/-- `R` holds for `startAAX`. -/
theorem startAAX_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startAAX σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne aax_encodableX
    (aaxImage.codeConsistentX aax_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [msBytes] at h
      exact canonical_of_lt (by omega))
    (aax_canonical 0 (by omega)) (aax_codeDisjointX _)

/-- Before directive `k`: the registers `aaxRegs k` and the data memory `msMem`. -/
def aaxAt (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = aaxRegs k ∧ s.data.dmem = msMem ∧ s.pc = Host.addrOf k

/-- The post of directive `k` from its parts (as `ms_post`). -/
private theorem aax_post {k : Nat} (hk : k ≤ 3) {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)) (hr : r = aaxRegs (k + 1))
    (hm : dm = msMem) (hrsp : Canonical ((aaxRegs (k + 1)).get64 .rsp)) :
    aaxAt (k + 1) ⟨⟨r, z, st, df, dm⟩, pc⟩ ∧
      CanonSucc ⟨⟨r, z, st, df, dm⟩, pc⟩ := by
  subst hpc hr hm
  refine ⟨⟨rfl, rfl, aax_next k hk⟩, ?_, hrsp⟩
  rw [aax_next k hk]
  exact aax_canonical (k + 1) (by omega)

/-- Directive 0, `mulx r8, r9, qword [rip + 0x1feff7]` (reads 0x600000). -/
theorem aax_step_0 : ∀ s, aaxAt 0 s → step1C s (aaxAt 1) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect aax_prog_0 hp, mulxM64Any_instrEffect]
  refine load_at (a' := 0x600000#64) (by simp only [addrMA]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_0_8) ?_
  exact aax_post (k := 0) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Directive 1, `mulx r10d, r11d, dword [rcx*4 + 8]` (reads 0x600008). -/
theorem aax_step_1 : ∀ s, aaxAt 1 s → step1C s (aaxAt 2) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect aax_prog_1 hp, mulxM32Any_instrEffect]
  refine load_at (a' := 0x600008#64) (by simp only [addrMA]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_8_4) ?_
  exact aax_post (k := 1) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- Directive 2, `mulx r12, r13, qword [0x600008]`. -/
theorem aax_step_2 : ∀ s, aaxAt 2 s → step1C s (aaxAt 3) := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect aax_prog_2 hp, mulxM64Any_instrEffect]
  refine load_at (a' := 0x600008#64) (by simp only [addrMA]; rw [hr]; decide +kernel)
    (by rw [hm]; exact msMem_8_8) ?_
  exact aax_post (k := 2) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)

/-- The sixteen bytes of `msMem` at 0x600000. -/
theorem msMem_0_16 : Mem.loadBytes msMem 0x600000#64 16 = some msBytes := by
  simp (disch := decide) only [msMem, msBytes, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel

/-- The low 128 bits of xmm2 after the `movdqu`: `msBytes` read little-endian. -/
def aaxXmm2 : BitVec 128 := 0x100F0E0D0C0B8A0988078685F4030281#128

theorem aaxXmm2_ofBytes : BitVec.ofInt 128 (Int.ofBytes msBytes) = aaxXmm2 := by decide +kernel

private theorem take_replaceLow (x : BitVec 512) (v : BitVec 128) :
    (x.replaceLow v).take 128 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.take, BitVec.replaceLow, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  rw [show (x.drop 128).append v = x.drop 128 ++ v from rfl, BitVec.getLsbD_append]
  simp [hi]
  omega

/-- At directive 4: `aaxAt 4` and the low 128 bits of xmm2 are `aaxXmm2`. -/
def aaxEnd (s : MachineState) : Prop :=
  aaxAt 4 s ∧ (s.data.zmms.get512 .mm2).take 128 = aaxXmm2

/-- Directive 3, `movdqu xmm2, [rip + 0x1fefdb]` (reads 0x600000-0x60000f into xmm2). -/
theorem aax_step_3 : ∀ s, aaxAt 3 s → step1C s aaxEnd := by
  intro s ⟨hr, hm, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect aax_prog_3 hp]
  show (loadEffAny 3 .mm2 ⟨some .rip, none, .int64 0x1FEFDB⟩ s.data false).All _
  have ha : krAddrAny s.data.regs ⟨some .rip, none, .int64 0x1FEFDB⟩ (Sse.rngOf 3) =
      0x600000#64 := by
    rw [hr]; decide +kernel
  simp only [loadEffAny]
  rw [ha]
  refine Sse.loadAvx_intro (fun h => absurd h (by decide)) (hm ▸ msMem_0_16) ?_
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (aax_post (k := 3) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)).1
  · show ((s.data.zmms.get512 .mm2).replaceLow (BitVec.ofInt 128 (Int.ofBytes msBytes))).take 128 =
      aaxXmm2
    rw [take_replaceLow, aaxXmm2_ofBytes]
  · exact (aax_post (k := 3) (by omega) rfl (by rw [hr]; decide +kernel) hm (by decide +kernel)).2

/-- Kraken: from `startAAX`, the three `mulx` and the `movdqu` reach `aaxEnd`. -/
theorem aax_run : Eventually step1C aaxEnd startAAX :=
  .step _ _ (aax_step_0 _ ⟨rfl, rfl, rfl⟩) fun s h =>
  .step _ _ (aax_step_1 s h) fun s h =>
  .step _ _ (aax_step_2 s h) fun s h =>
  .step _ _ (aax_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_extX` on `aaxHost` from `startAAX`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 4 with the registers `aaxRegs 4` and the low
128 bits of xmm2 `aaxXmm2`. -/
theorem headline_extX_addrAnyX_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := aaxHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startAAX σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs = aaxRegs 4 ∧
        (s'.data.zmms.get512 .mm2).take 128 = aaxXmm2 ∧ s'.pc = Host.addrOf 4 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := aaxHost
  obtain ⟨σ, hR⟩ := startAAX_R hne
  obtain ⟨n, σ', s', hrun, ⟨⟨hr, -, hpc⟩, hx⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startAAX σ _ aaxHost_progIn
      aax_encodableX hR aax_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startAAX σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr (by decide +kernel)

end KrakenRefinement.Ext
