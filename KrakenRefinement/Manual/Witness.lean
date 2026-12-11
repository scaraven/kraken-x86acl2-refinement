import KrakenRefinement.HeadlineExtM
import KrakenRefinement.Ext.Bmi2Witness

/-!
# Stage U2: a run through every `S_D` form, carried to the model with manual semantics

* `extMB`: a classifier for `S_extM` (S1's `extXBB` or `dB`), sound (`extMB_sound`);
  `extMB_cases` checks by kernel evaluation that it accepts the `S_D` forms (with the EVEX
  `vpsrld zmm` and `vprord` forms among them, and the address-size-64 memory `vmovq` and (pass 3)
  memory-source `vpsrld` forms of stage P3) and rejects their address-size-32 memory-source
  `vpsrld`, ymm `vmovq`, 16-bit `vmovd` and address-size-32 memory `vmovq` neighbours;
* `dProg`: `vpsrld xmm1, xmm9, 3` (`C4` prefix: REX-range source), `vpsrld ymm12, ymm2, 40`
  (`C5`, a count above 31), `vmovq xmm3, xmm9` (the `66 D6` form) and `vmovq xmm10, xmm4` (the
  `F3 7E` form), `vmovd xmm5, r9d`, `vmovq r11, xmm1`, `vmovq xmm6, r9` and `vmovd r10d, xmm1`
  (`C4` prefixes; one instruction per VEX cell of `S_D`, two for `vmovq xmm, xmm`), then `ret`;
  `dImage_checkX` checks the encoder emits the bytes of GNU `as` for it;
* `d_steps`: Kraken runs the eight instructions from `startD` to `dPost`;
  `headline_extM_d_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

/-- Classifier for `S_extM`. -/
def extMB (i : Instr) : Bool := extXBB i || dB i

theorem extMB_sound {i : Instr} (h : extMB i = true) : S_extM i := by
  simp only [extMB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact extX_le_extM i (extXBB_sound h)
  · exact D_le_extM i (dB_sound h)

theorem extMB_cases :
    [Instr.avx .W64 .W128 (.vpsrld (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.int64 3)),
     .avx .W32 .W256 (.vpsrld (.avx (.ymm .mm15)) (.avx (.ymm .mm0)) (.int64 255)),
     .avx .W64 .W128 (.vmovq (.xmm .mm3) (.xmm .mm9)),
     .avx .W64 .W128 (.vmovIn .W32 (.xmm .mm5) (.reg (.low .r9 .W32))),
     .avx .W32 .W128 (.vmovOut .W64 (.reg (.low .r11 .W64)) (.xmm .mm15)),
     .avx .W64 .W128 (.vmovIn .W64 (.xmm .mm6) (.reg (.low .r9 .W64))),
     .avx .W64 .W128 (.vmovOut .W32 (.reg (.low .r10 .W32)) (.xmm .mm1)),
     .avx .W64 .W512 (.vpsrld (.avx (.zmm .mm1)) (.avx (.zmm .mm9)) (.int64 3)),
     .avx .W64 .W128 (.vprord (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.int64 3)),
     .avx .W64 .W128 (.vmovIn .W64 (.xmm .mm5) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovOut .W64 (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.xmm .mm1)),
     .avx .W64 .W128 (.vpsrld (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W256 (.vpsrld (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3))].all
      extMB = true ∧
    [Instr.avx .W32 .W128 (.vpsrld (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W32 .W256 (.vpsrld (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W256 (.vmovq (.ymm .mm3) (.ymm .mm9)),
     .avx .W64 .W128 (.vmovIn .W16 (.xmm .mm5) (.reg (.low .r9 .W16))),
     .avx .W32 .W128 (.vmovIn .W64 (.xmm .mm5) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W32 .W128 (.vmovOut .W64 (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.xmm .mm1))].all
      (fun i => !extMB i) = true := by decide +kernel

/-- The `S_D` forms, then `ret`. -/
def dProg : Program :=
  [.instr (.avx .W64 .W128 (.vpsrld (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.int64 3))),
   .instr (.avx .W64 .W256 (.vpsrld (.avx (.ymm .mm12)) (.avx (.ymm .mm2)) (.int64 40))),
   .instr (.avx .W64 .W128 (.vmovq (.xmm .mm3) (.xmm .mm9))),
   .instr (.avx .W64 .W128 (.vmovq (.xmm .mm10) (.xmm .mm4))),
   .instr (.avx .W64 .W128 (.vmovIn .W32 (.xmm .mm5) (.reg (.low .r9 .W32)))),
   .instr (.avx .W64 .W128 (.vmovOut .W64 (.reg (.low .r11 .W64)) (.xmm .mm1))),
   .instr (.avx .W64 .W128 (.vmovIn .W64 (.xmm .mm6) (.reg (.low .r9 .W64)))),
   .instr (.avx .W64 .W128 (.vmovOut .W32 (.reg (.low .r10 .W32)) (.xmm .mm1))),
   .instr (.regular .W64 .W64 .ret)]

theorem dProg_classified : allInstrs extMB dProg = true := by decide +kernel

theorem dProg_progIn : ProgIn S_extM dProg :=
  progIn_of_all (fun _ => extMB_sound) dProg_classified

/-- The bytes of each directive of `dProg` (GNU `as`, `objdump`). -/
def dBytes : List (List Nat) :=
  [[0xC4, 0xC1, 0x71, 0x72, 0xD1, 0x03], [0xC5, 0x9D, 0x72, 0xD2, 0x28], [0xC5, 0x79, 0xD6, 0xCB],
   [0xC5, 0x7A, 0x7E, 0xD4], [0xC4, 0xC1, 0x79, 0x6E, 0xE9], [0xC4, 0xC1, 0xF9, 0x7E, 0xCB],
   [0xC4, 0xC1, 0xF9, 0x6E, 0xF1], [0xC4, 0xC1, 0x79, 0x7E, 0xCA], [0xC3]]

/-- `dProg` at 0x401000, no GOT. -/
def dImage : Image := ⟨0x401000, dProg, dBytes, []⟩

theorem d_wf : dImage.WF := by decide +kernel

theorem dImage_checkX : dImage.checkX = true := by decide +kernel

/-- The `Host` of `dProg`. -/
@[instance_reducible] def dHost : Host := dImage.host d_wf

/-- The start vector registers: `zmm9` with four distinct low dwords, `zmm2` all ones, `zmm1` and
`zmm12` with bits above 255 set (which the VEX forms clear); `zmm6` all ones. -/
def dZmms0 : RegZmms :=
  { zmm1 := BitVec.allOnes 512, zmm12 := BitVec.allOnes 512,
    zmm9 := 0xDEADBEEF_DEADBEEF_DEADBEEF_DEADBEEF_80000001_FFFFFFFF_12345678_87654321#512,
    zmm2 := BitVec.allOnes 512, zmm3 := BitVec.allOnes 512, zmm10 := BitVec.allOnes 512,
    zmm4 := 0xFFFFFFFF_FFFFFFFF_01234567_89ABCDEF#512, zmm5 := BitVec.allOnes 512,
    zmm6 := BitVec.allOnes 512 }

/-- The start general registers: `r9` with both halves nonzero, `r10` all ones (so that
`vmovd r10d, xmm1` has upper bits to clear). -/
def dRegs0 : Reg64s := { r9 := 0xFFFFFFFF_87654321, r10 := 0xFFFFFFFF_FFFFFFFF }

def dZmms1 : RegZmms := dZmms0.set512 .mm1
  ((psrldImm 4 ((dZmms0.get512 .mm9).extractLsb' 0 (32 * 4)) 3#8).setWidth 512)
def dZmms2 : RegZmms := dZmms1.set512 .mm12
  ((psrldImm 8 ((dZmms1.get512 .mm2).extractLsb' 0 (32 * 8)) 40#8).setWidth 512)
def dZmms3 : RegZmms := dZmms2.set512 .mm3 (((dZmms2.get512 .mm9).extractLsb' 0 64).setWidth 512)
def dZmms4 : RegZmms := dZmms3.set512 .mm10 (((dZmms3.get512 .mm4).extractLsb' 0 64).setWidth 512)
def dZmms5 : RegZmms := dZmms4.set512 .mm5 (((dRegs0.get64 .r9).extractLsb' 0 32).setWidth 512)
def dRegs6 : Reg64s := dRegs0.set64 .r11 ((dZmms5.get512 .mm1).extractLsb' 0 64)
def dZmms7 : RegZmms := dZmms5.set512 .mm6 ((dRegs6.get64 .r9).setWidth 512)
def dRegs8 : Reg64s := dRegs6.set64 .r10
  ((((dZmms7.get512 .mm1).extractLsb' 0 64).extractLsb' 0 32).setWidth 64)

/-- The values the eight instructions compute (this CPU's values: `test/u2/witness/dw.c`,
`dw.out`): each dword of `xmm9` shifted right by 3 in `xmm1`, bits 511:128 cleared; `ymm12` all
zero (count 40 > 31), bits 511:256 cleared; the low quadwords of `xmm9` and `xmm4` in `xmm3` and
`xmm10`, bits 511:64 cleared; the low dword of `r9` in `xmm5`, bits 511:32 cleared; the low
quadword of `xmm1` in `r11`; all of `r9` in `xmm6`, bits 511:64 cleared; the low dword of
`xmm1` in `r10`, bits 63:32 cleared. -/
def dPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm1 = 0x10000000_1FFFFFFF_02468ACF_10ECA864#512 ∧
    s.data.zmms.get512 .mm12 = 0#512 ∧ s.data.zmms.get512 .mm3 = 0x12345678_87654321#512 ∧
    s.data.zmms.get512 .mm10 = 0x01234567_89ABCDEF#512 ∧
    s.data.zmms.get512 .mm5 = 0x87654321#512 ∧ s.data.regs.get64 .r11 = 0x02468ACF_10ECA864 ∧
    s.data.zmms.get512 .mm6 = 0xFFFFFFFF_87654321#512 ∧ s.data.regs.get64 .r10 = 0x10ECA864

theorem d_post : dZmms7.get512 .mm1 = 0x10000000_1FFFFFFF_02468ACF_10ECA864#512 ∧
    dZmms7.get512 .mm12 = 0#512 ∧ dZmms7.get512 .mm3 = 0x12345678_87654321#512 ∧
    dZmms7.get512 .mm10 = 0x01234567_89ABCDEF#512 ∧
    dZmms7.get512 .mm5 = 0x87654321#512 ∧ dRegs8.get64 .r11 = 0x02468ACF_10ECA864 ∧
    dZmms7.get512 .mm6 = 0xFFFFFFFF_87654321#512 ∧ dRegs8.get64 .r10 = 0x10ECA864 := by
  decide +kernel

section
attribute [local instance] dHost

theorem d_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  dImage.encodableX d_wf dImage_checkX

theorem dHost_progIn : ProgIn S_extM Host.prog := dProg_progIn

private theorem d_next (k : Nat) (hk : k ≤ 7) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +kernel

private theorem d_canonical (k : Nat) (hk : k ≤ 8) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startD : MachineState := ⟨{ regs := dRegs0, zmms := dZmms0 }, Host.addrOf 0⟩

/-- `R` holds for `startD`. -/
theorem startD_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startD σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne d_encodableX (dImage.codeConsistentX d_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (d_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- The state after step `k`: vector registers `z`, the start's general registers, at
directive `k`. -/
private def AtZ (z : RegZmms) (k : Nat) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = startD.data.regs ∧ s.pc = Host.addrOf k

/-- The state after step `k`: vector registers `z`, general registers `r`, at directive `k`. -/
private def AtZR (z : RegZmms) (r : Reg64s) (k : Nat) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = r ∧ s.pc = Host.addrOf k

/-- Kraken: the eight instructions from `startD` reach `dPost`. -/
theorem d_steps : Eventually step1C dPost startD := by
  refine .step _ (AtZ dZmms1 1) ?_ fun s ⟨hz1, hr1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, vpsrldX_instrEffect]
    have hi : Sse.immByte 0 (.int64 3) = 3#8 := by decide +kernel
    refine ⟨⟨by rw [hi]; rfl, rfl, d_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 0 (by omega)]; exact d_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtZ dZmms2 2) ?_ fun s ⟨hz2, hr2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1, vpsrldY_instrEffect]
    have hi : Sse.immByte 1 (.int64 40) = 40#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz1, hi]; rfl, hr1, d_next 1 (by omega)⟩,
      ?_, ?_⟩
    · rw [d_next 1 (by omega)]; exact d_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ (AtZ dZmms3 3) ?_ fun s ⟨hz3, hr3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 2) rfl hp2, vmovq_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz2]; rfl, hr2, d_next 2 (by omega)⟩,
      ?_, ?_⟩
    · rw [d_next 2 (by omega)]; exact d_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
  refine .step _ (AtZ dZmms4 4) ?_ fun s ⟨hz4, hr4, hp4⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 3) rfl hp3, vmovq_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz3]; rfl, hr3, d_next 3 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 3 (by omega)]; exact d_canonical 4 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr3]; decide +kernel
  refine .step _ (AtZ dZmms5 5) ?_ fun s ⟨hz5, hr5, hp5⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 4) rfl hp4, vmovIn32_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz4, hr4]; rfl, hr4, d_next 4 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 4 (by omega)]; exact d_canonical 5 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr4]; decide +kernel
  refine .step _ (AtZR dZmms5 dRegs6 6) ?_ fun s ⟨hz6, hr6, hp6⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 5) rfl hp5, vmovOut64_instrEffect]
    refine ⟨⟨hz5, by dsimp only; rw [hr5, hz5]; rfl, d_next 5 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 5 (by omega)]; exact d_canonical 6 (by omega)
    · show Canonical (rspOf { s.data with regs := _ })
      rw [rspOf]; dsimp only; rw [hr5, hz5]; decide +kernel
  refine .step _ (AtZR dZmms7 dRegs6 7) ?_ fun s ⟨hz7, hr7, hp7⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 6) rfl hp6, vmovIn64_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz6, hr6]; rfl, hr6, d_next 6 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 6 (by omega)]; exact d_canonical 7 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr6]; decide +kernel
  refine .step _ dPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 7) rfl hp7, vmovOut32_instrEffect]
  refine ⟨?_, ?_, ?_⟩
  · show dPost ⟨{ s.data with regs := _ }, _⟩
    simp only [dPost]
    rw [hz7, hr7]
    exact d_post
  · rw [d_next 7 (by omega)]; exact d_canonical 8 (by omega)
  · show Canonical (rspOf { s.data with regs := _ })
    rw [rspOf]; dsimp only; rw [hr7, hz7]; decide +kernel
end

/-- `headline_extM` on `dHost` from `startD`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `dPost`. -/
theorem headline_extM_d_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := dHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startD σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ dPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := dHost
  obtain ⟨σ, hR⟩ := startD_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startD σ _ dHost_progIn d_encodableX hR d_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startD σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
