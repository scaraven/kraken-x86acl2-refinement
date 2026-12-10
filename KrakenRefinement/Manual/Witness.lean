import KrakenRefinement.HeadlineExtM
import KrakenRefinement.Ext.Bmi2Witness

/-!
# Stage U2: a run through every `S_D` form, carried to the model with manual semantics

* `extMB`: a classifier for `S_extM` (S1's `extXBB` or `dB`), sound (`extMB_sound`);
  `extMB_cases` checks by kernel evaluation that it accepts the `S_D` forms and rejects their
  zmm, memory-source and `vprord` neighbours;
* `dProg`: `vpsrld xmm1, xmm9, 3` (`C4` prefix: REX-range source) and `vpsrld ymm12, ymm2, 40`
  (`C5`, a count above 31), then `ret`; `dImage_checkX` checks the encoder emits the bytes of GNU
  `as` for it;
* `d_steps`: Kraken runs the two instructions from `startD` to `dPost`;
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
     .avx .W32 .W256 (.vpsrld (.avx (.ymm .mm15)) (.avx (.ymm .mm0)) (.int64 255))].all
      extMB = true ∧
    [Instr.avx .W64 .W512 (.vpsrld (.avx (.zmm .mm1)) (.avx (.zmm .mm9)) (.int64 3)),
     .avx .W64 .W128 (.vpsrld (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W256 (.vpsrld (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 3)),
     .avx .W64 .W128 (.vprord (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.int64 3))].all
      (fun i => !extMB i) = true := by decide +kernel

/-- The two `S_D` forms, then `ret`. -/
def dProg : Program :=
  [.instr (.avx .W64 .W128 (.vpsrld (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.int64 3))),
   .instr (.avx .W64 .W256 (.vpsrld (.avx (.ymm .mm12)) (.avx (.ymm .mm2)) (.int64 40))),
   .instr (.regular .W64 .W64 .ret)]

theorem dProg_classified : allInstrs extMB dProg = true := by decide +kernel

theorem dProg_progIn : ProgIn S_extM dProg :=
  progIn_of_all (fun _ => extMB_sound) dProg_classified

/-- The bytes of each directive of `dProg` (GNU `as`, `objdump`). -/
def dBytes : List (List Nat) :=
  [[0xC4, 0xC1, 0x71, 0x72, 0xD1, 0x03], [0xC5, 0x9D, 0x72, 0xD2, 0x28], [0xC3]]

/-- `dProg` at 0x401000, no GOT. -/
def dImage : Image := ⟨0x401000, dProg, dBytes, []⟩

theorem d_wf : dImage.WF := by decide +kernel

theorem dImage_checkX : dImage.checkX = true := by decide +kernel

/-- The `Host` of `dProg`. -/
@[instance_reducible] def dHost : Host := dImage.host d_wf

/-- The start vector registers: `zmm9` with four distinct low dwords, `zmm2` all ones, `zmm1` and
`zmm12` with bits above 255 set (which the VEX forms clear). -/
def dZmms0 : RegZmms :=
  { zmm1 := BitVec.allOnes 512, zmm12 := BitVec.allOnes 512,
    zmm9 := 0xDEADBEEF_DEADBEEF_DEADBEEF_DEADBEEF_80000001_FFFFFFFF_12345678_87654321#512,
    zmm2 := BitVec.allOnes 512 }

def dZmms1 : RegZmms := dZmms0.set512 .mm1
  ((psrldImm 4 ((dZmms0.get512 .mm9).extractLsb' 0 (32 * 4)) 3#8).setWidth 512)
def dZmms2 : RegZmms := dZmms1.set512 .mm12
  ((psrldImm 8 ((dZmms1.get512 .mm2).extractLsb' 0 (32 * 8)) 40#8).setWidth 512)

/-- The values the two instructions compute (as on hardware): each dword of `xmm9` shifted right
by 3 in `xmm1`, bits 511:128 cleared; `ymm12` all zero (count 40 > 31), bits 511:256 cleared. -/
def dPost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm1 = 0x10000000_1FFFFFFF_02468ACF_10ECA864#512 ∧
    s.data.zmms.get512 .mm12 = 0#512

theorem dZmms2_post : dZmms2.get512 .mm1 = 0x10000000_1FFFFFFF_02468ACF_10ECA864#512 ∧
    dZmms2.get512 .mm12 = 0#512 := by
  decide +kernel

section
attribute [local instance] dHost

theorem d_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  dImage.encodableX d_wf dImage_checkX

theorem dHost_progIn : ProgIn S_extM Host.prog := dProg_progIn

private theorem d_next (k : Nat) (hk : k ≤ 1) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel

private theorem d_canonical (k : Nat) (hk : k ≤ 2) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startD : MachineState := ⟨{ zmms := dZmms0 }, Host.addrOf 0⟩

/-- `R` holds for `startD`. -/
theorem startD_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startD σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne d_encodableX (dImage.codeConsistentX d_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (d_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: the two `vpsrld` from `startD` reach `dPost`. -/
theorem d_steps : Eventually step1C dPost startD := by
  refine .step _ (fun s => s.data.zmms = dZmms1 ∧ s.data.regs = startD.data.regs ∧
    s.pc = Host.addrOf 1) ?_ fun s ⟨hz1, hr1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, vpsrldX_instrEffect]
    have hi : Sse.immByte 0 (.int64 3) = 3#8 := by decide +kernel
    refine ⟨⟨by rw [hi]; rfl, rfl, d_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [d_next 0 (by omega)]; exact d_canonical 1 (by omega)
    · decide +kernel
  refine .step _ dPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 1) rfl hp1, vpsrldY_instrEffect]
  have hi : Sse.immByte 1 (.int64 40) = 40#8 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · show dPost ⟨{ s.data with zmms := _ }, _⟩
    simp only [dPost]
    rw [hz1, hi]
    exact dZmms2_post
  · rw [d_next 1 (by omega)]; exact d_canonical 2 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
end

/-- `headline_extM` on `dHost` from `startD`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the two `vpsrld` results of `dPost`. -/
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
  exact absurd hp.2 (by decide +kernel)

end KrakenRefinement.Manual
