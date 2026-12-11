import KrakenRefinement.Manual.Witness

/-!
# Stage U2: a run through the six legacy `S_D` forms, carried to the model with manual semantics

* `extMB_cases_legacy`: `extMB` accepts the six legacy register forms and their address-size-64
  memory-source forms (stage P3) and rejects their address-size-32 memory-source and ymm
  neighbours;
* `lProg`: `pshufb xmm1, xmm9` (REX.B), `palignr xmm10, xmm2, 20` (REX.R, a shift above 16
  bytes), `pblendw xmm3, xmm4, 0xA5`, `sha256rnds2 xmm5, xmm6` (implicit `xmm0`),
  `sha256msg1 xmm11, xmm12` (REX.RB), `sha256msg2 xmm7, xmm8` (REX.B), then `ret`;
  `lImage_checkX` checks the encoder emits the bytes of GNU `as` for it;
* `l_steps`: Kraken runs the six instructions from `startL` to `lPost`, whose values are the ones
  this CPU (AMD EPYC 9254) computes for the same instructions and inputs
  (`test/u2/witness/lw.c`, `lw.out`); bits 511:128 of every destination are kept;
* `headline_extM_l_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

theorem extMB_cases_legacy :
    [Instr.avx .W64 .W128 (.pshufb (.avx (.xmm .mm1)) (.avx (.xmm .mm9))),
     .avx .W32 .W128 (.palignr (.avx (.xmm .mm15)) (.avx (.xmm .mm0)) (.int64 255)),
     .avx .W64 .W128 (.pblendw (.avx (.xmm .mm3)) (.avx (.xmm .mm4)) (.int64 0xA5)),
     .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm .mm5)) (.avx (.xmm .mm6))),
     .avx .W64 .W128 (.sha256msg1 (.avx (.xmm .mm11)) (.avx (.xmm .mm12))),
     .avx .W64 .W128 (.sha256msg2 (.avx (.xmm .mm7)) (.avx (.xmm .mm8))),
     .avx .W64 .W128 (.pshufb (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.palignr (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W128 (.pblendw (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.sha256msg1 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.sha256msg2 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩))].all
      extMB = true ∧
    [Instr.avx .W32 .W128 (.pshufb (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.pshufb (.avx (.ymm .mm1)) (.avx (.ymm .mm9))),
     .avx .W32 .W128 (.palignr (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W32 .W128 (.pblendw (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W32 .W128 (.sha256rnds2 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W32 .W128 (.sha256msg1 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W32 .W128 (.sha256msg2 (.avx (.xmm .mm5)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩))].all
      (fun i => !extMB i) = true := by decide +kernel

/-- The six legacy `S_D` forms, then `ret`. -/
def lProg : Program :=
  [.instr (.avx .W64 .W128 (.pshufb (.avx (.xmm .mm1)) (.avx (.xmm .mm9)))),
   .instr (.avx .W64 .W128 (.palignr (.avx (.xmm .mm10)) (.avx (.xmm .mm2)) (.int64 20))),
   .instr (.avx .W64 .W128 (.pblendw (.avx (.xmm .mm3)) (.avx (.xmm .mm4)) (.int64 0xA5))),
   .instr (.avx .W64 .W128 (.sha256rnds2 (.avx (.xmm .mm5)) (.avx (.xmm .mm6)))),
   .instr (.avx .W64 .W128 (.sha256msg1 (.avx (.xmm .mm11)) (.avx (.xmm .mm12)))),
   .instr (.avx .W64 .W128 (.sha256msg2 (.avx (.xmm .mm7)) (.avx (.xmm .mm8)))),
   .instr (.regular .W64 .W64 .ret)]

theorem lProg_classified : allInstrs extMB lProg = true := by decide +kernel

theorem lProg_progIn : ProgIn S_extM lProg :=
  progIn_of_all (fun _ => extMB_sound) lProg_classified

/-- The bytes of each directive of `lProg` (GNU `as`, `objdump`). -/
def lBytes : List (List Nat) :=
  [[0x66, 0x41, 0x0F, 0x38, 0x00, 0xC9], [0x66, 0x44, 0x0F, 0x3A, 0x0F, 0xD2, 0x14],
   [0x66, 0x0F, 0x3A, 0x0E, 0xDC, 0xA5], [0x0F, 0x38, 0xCB, 0xEE],
   [0x45, 0x0F, 0x38, 0xCC, 0xDC], [0x41, 0x0F, 0x38, 0xCD, 0xF8], [0xC3]]

/-- `lProg` at 0x401000, no GOT. -/
def lImage : Image := ⟨0x401000, lProg, lBytes, []⟩

theorem l_wf : lImage.WF := by decide +kernel

theorem lImage_checkX : lImage.checkX = true := by decide +kernel

/-- The `Host` of `lProg`. -/
@[instance_reducible] def lHost : Host := lImage.host l_wf

/-- A 512-bit register value with bits 511:128 set and `x` below. -/
def up (x : BitVec 128) : BitVec 512 := BitVec.allOnes 384 ++ x

/-- The start vector registers (`lw.c`), bits 511:128 set. -/
def lZmms0 : RegZmms :=
  { zmm0 := up 0x0011223344556677_8899AABBCCDDEEFF#128,
    zmm1 := up 0x0011223344556677_8899AABBCCDDEEFF#128,
    zmm9 := up 0x0F0E0D0C0B0A0908_8706850403020100#128,
    zmm10 := up 0x0123456789ABCDEF_FEDCBA9876543210#128,
    zmm2 := up 0xDEADBEEFCAFEBABE_0BADF00D12345678#128,
    zmm3 := up 0x1111111111111111_1111111111111111#128,
    zmm4 := up 0x2222222222222222_2222222222222222#128,
    zmm5 := up 0x3C6EF372A54FF53A_6A09E667BB67AE85#128,
    zmm6 := up 0x1F83D9AB5BE0CD19_510E527F9B05688C#128,
    zmm11 := up 0xB5C0FBCFE9B5DBA5_428A2F9871374491#128,
    zmm12 := up 0x923F82A4AB1C5ED5_3956C25B59F111F1#128,
    zmm7 := up 0x243185BE550C7DC3_D807AA9812835B01#128,
    zmm8 := up 0x9BDC06A7C19BF174_72BE5D7480DEB1FE#128 }

/-- Low 128 bits of register `r` of `z`. -/
abbrev lo (z : RegZmms) (r : RegMm) : BitVec 128 := (z.get512 r).extractLsb' 0 128

/-- Bits 127:0 of `r` replaced by `v`. -/
abbrev setLo (z : RegZmms) (r : RegMm) (v : BitVec 128) : RegZmms :=
  z.set512 r ((z.get512 r).replaceLow v)

def lZmms1 : RegZmms := setLo lZmms0 .mm1 (pshufb128 (lo lZmms0 .mm1) (lo lZmms0 .mm9))
def lZmms2 : RegZmms := setLo lZmms1 .mm10 (palignr128 (lo lZmms1 .mm10) (lo lZmms1 .mm2) 20#8)
def lZmms3 : RegZmms := setLo lZmms2 .mm3 (pblendw128 (lo lZmms2 .mm3) (lo lZmms2 .mm4) 0xA5#8)
def lZmms4 : RegZmms :=
  setLo lZmms3 .mm5 (sha256rnds2 (lo lZmms3 .mm5) (lo lZmms3 .mm6) (lo lZmms3 .mm0))
def lZmms5 : RegZmms := setLo lZmms4 .mm11 (sha256msg1 (lo lZmms4 .mm11) (lo lZmms4 .mm12))
def lZmms6 : RegZmms := setLo lZmms5 .mm7 (sha256msg2 (lo lZmms5 .mm7) (lo lZmms5 .mm8))

/-- The values the six instructions compute on this CPU (`test/u2/witness/lw.out`), with bits
511:128 of each destination kept. -/
def lPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm1 = up 0x0011223344556677009900bbccddeeff#128 ∧
    s.data.zmms.get512 .mm10 = up 0x000000000123456789abcdeffedcba98#128 ∧
    s.data.zmms.get512 .mm3 = up 0x22221111222211111111222211112222#128 ∧
    s.data.zmms.get512 .mm5 = up 0xb3b77e6e1e942800b99fa9fc9e229df5#128 ∧
    s.data.zmms.get512 .mm11 = up 0x63b29230a0d64fa36296da462469859f#128 ∧
    s.data.zmms.get512 .mm7 = up 0xb8b6d2ba5894740c5ba9742c9927f903#128

theorem l_post : lPost ⟨{ regs := {}, zmms := lZmms6 }, 0⟩ := by
  unfold lPost; decide +kernel

section
attribute [local instance] lHost

theorem l_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  lImage.encodableX l_wf lImage_checkX

theorem lHost_progIn : ProgIn S_extM Host.prog := lProg_progIn

private theorem l_next (k : Nat) (hk : k ≤ 5) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel

private theorem l_canonical (k : Nat) (hk : k ≤ 6) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel

/-- Kraken's start state, at directive 0 (general registers zero). -/
def startL : MachineState := ⟨{ regs := {}, zmms := lZmms0 }, Host.addrOf 0⟩

/-- `R` holds for `startL`. -/
theorem startL_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startL σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne l_encodableX (lImage.codeConsistentX l_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (l_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- The state after step `k`: vector registers `z`, the start's general registers, at
directive `k`. -/
private def AtZ (z : RegZmms) (k : Nat) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = startL.data.regs ∧ s.pc = Host.addrOf k

/-- Kraken: the six instructions from `startL` reach `lPost`. -/
theorem l_steps : Eventually step1C lPost startL := by
  refine .step _ (AtZ lZmms1 1) ?_ fun s ⟨hz1, hr1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, pshufb_instrEffect (e := .int64 0)]
    refine ⟨⟨rfl, rfl, l_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [l_next 0 (by omega)]; exact l_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtZ lZmms2 2) ?_ fun s ⟨hz2, hr2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1, palignr_instrEffect]
    have hi : Sse.immByte 1 (.int64 20) = 20#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz1, hi]; rfl, hr1, l_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [l_next 1 (by omega)]; exact l_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ (AtZ lZmms3 3) ?_ fun s ⟨hz3, hr3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 2) rfl hp2, pblendw_instrEffect]
    have hi : Sse.immByte 2 (.int64 0xA5) = 0xA5#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz2, hi]; rfl, hr2, l_next 2 (by omega)⟩, ?_, ?_⟩
    · rw [l_next 2 (by omega)]; exact l_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
  refine .step _ (AtZ lZmms4 4) ?_ fun s ⟨hz4, hr4, hp4⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 3) rfl hp3, sha256rnds2_instrEffect (e := .int64 0)]
    refine ⟨⟨by dsimp only; rw [hz3]; rfl, hr3, l_next 3 (by omega)⟩, ?_, ?_⟩
    · rw [l_next 3 (by omega)]; exact l_canonical 4 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr3]; decide +kernel
  refine .step _ (AtZ lZmms5 5) ?_ fun s ⟨hz5, hr5, hp5⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 4) rfl hp4, sha256msg1_instrEffect (e := .int64 0)]
    refine ⟨⟨by dsimp only; rw [hz4]; rfl, hr4, l_next 4 (by omega)⟩, ?_, ?_⟩
    · rw [l_next 4 (by omega)]; exact l_canonical 5 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr4]; decide +kernel
  refine .step _ lPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 5) rfl hp5, sha256msg2_instrEffect (e := .int64 0)]
  refine ⟨?_, ?_, ?_⟩
  · show lPost ⟨{ s.data with zmms := _ }, _⟩
    have h := l_post
    simp only [lPost] at h ⊢
    rw [hz5]
    exact h
  · rw [l_next 5 (by omega)]; exact l_canonical 6 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr5]; decide +kernel
end

/-- `headline_extM` on `lHost` from `startL`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `lPost`. -/
theorem headline_extM_l_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := lHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startL σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ lPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := lHost
  obtain ⟨σ, hR⟩ := startL_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startL σ _ lHost_progIn l_encodableX hR l_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startL σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
