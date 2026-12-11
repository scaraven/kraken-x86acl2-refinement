import KrakenRefinement.Manual.WitnessLegacy
import KrakenRefinement.Ext.SseMemWitness

/-!
# Stage P3: a run through the memory-operand `S_D` batches, carried to the model with manual
semantics

* `mProg`: `pshufb xmm1, [rsi]` (`SseShufM`), `sha256msg1 xmm11, [rsi]` (`ShaM`, REX.R) and
  `vmovq [rsi], xmm1` (`VexMovMem`, the `66 D6` store), then `ret`; `mImage_checkX` checks the
  encoder emits the bytes of GNU `as` for it;
* `m_steps`: Kraken runs the three instructions from `startM` (rsi = 0x600000, the sixteen
  16-byte-aligned data bytes `01 02 .. 10` there, the vector registers of `startL`) to `mPost`,
  whose register values and data bytes are the ones this CPU (AMD EPYC 9254) computes for the
  same instructions and inputs (`test/hw/r4-P3/mw.c`, `mw.out`: the store writes the eight bytes
  `ee dd cc bb aa 99 88 77`, the little-endian bytes of `0x778899aabbccddee`);
* `headline_extM_m_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

/-- One memory form of each stage-P3 batch, then `ret`. -/
def mProg : Program :=
  [.instr (.avx .W64 .W128 (.pshufb (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128
     (.sha256msg1 (.avx (.xmm .mm11)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
   .instr (.avx .W64 .W128 (.vmovOut .W64 (.mem ⟨some (.reg .rsi), none, .int64 0⟩) (.xmm .mm1))),
   .instr (.regular .W64 .W64 .ret)]

theorem mProg_classified : allInstrs extMB mProg = true := by decide +kernel

theorem mProg_progIn : ProgIn S_extM mProg :=
  progIn_of_all (fun _ => extMB_sound) mProg_classified

/-- The bytes of each directive of `mProg` (GNU `as`, `objdump`). -/
def mBytes : List (List Nat) :=
  [[0x66, 0x0F, 0x38, 0x00, 0x0E], [0x44, 0x0F, 0x38, 0xCC, 0x1E], [0xC5, 0xF9, 0xD6, 0x0E],
   [0xC3]]

/-- `mProg` at 0x401000, no GOT. -/
def mImage : Image := ⟨0x401000, mProg, mBytes, []⟩

theorem m_wf : mImage.WF := by decide +kernel

theorem mImage_checkX : mImage.checkX = true := by decide +kernel

/-- The `Host` of `mProg`. -/
@[instance_reducible] def mHost : Host := mImage.host m_wf

/-- The general registers of `startM`: rsi = 0x600000, the others zero. -/
def mRegs0 : Reg64s := ({} : Reg64s).set64 .rsi 0x600000#64

def mZmms1 : RegZmms := setLo lZmms0 .mm1 (pshufb128 (lo lZmms0 .mm1) memVal)
def mZmms2 : RegZmms := setLo mZmms1 .mm11 (sha256msg1 (lo mZmms1 .mm11) memVal)

/-- The eight bytes of `mem16` at 0x600000. -/
theorem mem16_loadBytes8 : Mem.loadBytes mem16 0x600000#64 8 = some [1, 2, 3, 4, 5, 6, 7, 8] := by
  simp (disch := decide) only [mem16, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide +kernel

/-- The values the three instructions compute on this CPU (`test/hw/r4-P3/mw.out`), bits 511:128
of each destination kept, and the data memory after the 8-byte store. -/
def mPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm1 = up 0xff00112233445566778899aabbccddee#128 ∧
    s.data.zmms.get512 .mm11 = up 0x77c92313a0d64fa36296da462469859f#128 ∧
    s.data.dmem = Mem.storeInt mem16 0x600000#64 8 (0x778899aabbccddee#64).toInt

theorem m_post :
    mZmms2.get512 .mm1 = up 0xff00112233445566778899aabbccddee#128 ∧
      mZmms2.get512 .mm11 = up 0x77c92313a0d64fa36296da462469859f#128 ∧
      (mZmms2.get512 .mm1).extractLsb' 0 64 = 0x778899aabbccddee#64 := by
  decide +kernel

section
attribute [local instance] mHost

theorem m_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  mImage.encodableX m_wf mImage_checkX

theorem mHost_progIn : ProgIn S_extM Host.prog := mProg_progIn

private theorem m_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem m_canonical (k : Nat) (hk : k ≤ 3) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startM : MachineState := ⟨{ regs := mRegs0, zmms := lZmms0, dmem := mem16 }, Host.addrOf 0⟩

theorem m_end : mImage.base + (mImage.exeProg.map (·.size)).sum = 0x40100f := by
  decide +kernel

/-- No code byte is in `mem16` (0x600000-0x60000f). -/
theorem m_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem16 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt m_wf m_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startM`. -/
theorem startM_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startM σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne m_encodableX (mImage.codeConsistentX m_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (m_canonical 0 (by omega)) (m_codeDisjoint _)

/-- The state after step `k`: vector registers `z`, the start's general registers and data
memory, at directive `k`. -/
private def AtM (z : RegZmms) (k : Nat) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = mRegs0 ∧ s.data.dmem = mem16 ∧ s.pc = Host.addrOf k

private theorem m_addr (k : Nat) (hk : k ≤ 2) :
    AddrAny.krAddrAny mRegs0 ⟨some (.reg .rsi), none, .int64 0⟩ (Sse.rngOf k) = 0x600000#64 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- Kraken: the three instructions from `startM` reach `mPost`. -/
theorem m_steps : Eventually step1C mPost startM := by
  refine .step _ (AtM mZmms1 1) ?_ fun s ⟨hz1, hr1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, pshufbM_instrEffect (e := .int64 0)]
    show (startM.data.loadAvx _ .W128 _ true).All _
    rw [show startM.data.regs = mRegs0 from rfl, m_addr 0 (by omega)]
    refine Sse.loadAvx_intro (fun _ => by decide +kernel) mem16_loadBytes ?_
    refine ⟨⟨?_, rfl, rfl, m_next 0 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes]
      rfl
    · rw [m_next 0 (by omega)]; exact m_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtM mZmms2 2) ?_ fun s ⟨hz2, hr2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1, sha256msg1M_instrEffect (e := .int64 0)]
    show (s.data.loadAvx _ .W128 _ true).All _
    rw [hr1, m_addr 1 (by omega)]
    refine Sse.loadAvx_intro (fun _ => by decide +kernel) (hm1 ▸ mem16_loadBytes) ?_
    refine ⟨⟨?_, hr1, hm1, m_next 1 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [hz1, memVal_ofBytes]
      rfl
    · rw [m_next 1 (by omega)]; exact m_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ mPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 2) rfl hp2, vmovOut64M_instrEffect]
  rw [hr2, m_addr 2 (by omega)]
  refine Rep.store_intro (hm2 ▸ mem16_loadBytes8) ?_
  obtain ⟨p1, p2, p3⟩ := m_post
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hz2]; exact p1
  · rw [hz2]; exact p2
  · dsimp only
    rw [hm2, hz2, p3]
  · rw [m_next 2 (by omega)]; exact m_canonical 3 (by omega)
  · show Canonical (rspOf { s.data with dmem := _ })
    rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
end

/-- `headline_extM` on `mHost` from `startM`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `mPost`. -/
theorem headline_extM_m_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := mHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startM σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ mPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := mHost
  obtain ⟨σ, hR⟩ := startM_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startM σ _ mHost_progIn m_encodableX hR m_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
