import KrakenRefinement.Ext.VexWitness

/-!
# Stage E13a: classifier for the group C batches and an encoded program using them

`extXCB` extends E12's classifier `extXVB` with the E13a batches `S_vexPadd` (`Vex.vexPaddB`) and
`S_mulx` (`Vex.mulxB`); it is sound for `S_extX` (`extXCB_sound`). `extXCB_cases` checks by kernel
evaluation that it accepts the new register forms (both widths, REX-range registers, repeated
registers) and still rejects the VEX memory forms (loads and stores, both widths), `vpaddd` with
a memory source, `mulx` with a memory source and at 16 bits.

`vexCProg` holds two `vpaddd` and two `mulx`; `vexCProg_progIn` (from the classifier) and
`vexCImage_checkX` (every directive encodes under `Enc.encX` and the default hint to the bytes
listed, at its address) give the `ProgIn S_extX` and `Encodable Enc.encX` premises of
`headline_extX` for it (`vexC_encodableX`). No Kraken run is stepped through here.
-/

open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- Classifier for `S_extX` through stage E13a's group C batches. -/
def extXCB (i : Instr) : Bool := extXVB i || Vex.vexPaddB i || Vex.mulxB i

theorem extXCB_sound {i : Instr} (h : extXCB i = true) : S_extX i := by
  simp only [extXCB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact extXVB_sound h
  · have h := Vex.vexPaddB_sound h
    simp only [S_extX, S_C, h, true_or, or_true]
  · have h := Vex.mulxB_sound h
    simp only [S_extX, S_C, h, true_or, or_true]

theorem extXCB_cases :
    [Instr.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.avx (.xmm .mm3))),
     .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm9)) (.avx (.ymm .mm15)) (.avx (.ymm .mm9))),
     .regular .W64 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64) (.reg (.low .rcx .W64))),
     .regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r8 .W64) (.reg (.low .rdx .W64))),
     .regular .W64 .W32 (.mulx (.low .r9 .W32) (.low .r10 .W32) (.reg (.low .r11 .W32))),
     .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))].all extXCB = true ∧
    [Instr.avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vmovups (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W256 (.vmovdqu (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .regular .W64 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64)
       (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .regular .W64 .W16 (.mulx (.low .rax .W16) (.low .rbx .W16) (.reg (.low .rcx .W16)))].all
      (fun i => !extXCB i) = true := by decide +kernel

/-- Two `vpaddd` (ymm, and xmm with REX-range registers), two `mulx` (64 and 32 bits), `ret`. -/
def vexCProg : Program :=
  [.instr (.avx .W64 .W256 (.vpaddd (.avx (.ymm .mm1)) (.avx (.ymm .mm2)) (.avx (.ymm .mm3)))),
   .instr (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm9)) (.avx (.xmm .mm10)) (.avx (.xmm .mm11)))),
   .instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .rax .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W32 (.mulx (.low .r9 .W32) (.low .r10 .W32) (.reg (.low .r11 .W32)))),
   .instr (.regular .W64 .W64 .ret)]

theorem vexCProg_classified : allInstrs extXCB vexCProg = true := by decide +kernel

theorem vexCProg_progIn : ProgIn S_extX vexCProg :=
  progIn_of_all (fun _ => extXCB_sound) vexCProg_classified

/-- The bytes of each directive of `vexCProg` under `Enc.encX` and the default hint. -/
def vexCBytes : List (List Nat) :=
  [[0xC5, 0xED, 0xFE, 0xCB], [0xC4, 0x41, 0x29, 0xFE, 0xCB], [0xC4, 0x62, 0xFB, 0xF6, 0xC1],
   [0xC4, 0x42, 0x2B, 0xF6, 0xCB], [0xC3]]

/-- `vexCProg` at 0x401000, no GOT. -/
def vexCImage : Image := ⟨0x401000, vexCProg, vexCBytes, []⟩

theorem vexC_noWrap : vexCImage.NoWrap := by decide +kernel

theorem vexCImage_checkX : vexCImage.checkX = true := by decide +kernel

/-- The `Host` of `vexCProg`. -/
@[instance_reducible] def vexCHost : Host := vexCImage.host vexC_noWrap

section
attribute [local instance] vexCHost

theorem vexC_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vexCImage.encodableX vexC_noWrap vexCImage_checkX

theorem vexCHost_progIn : ProgIn S_extX Host.prog := vexCProg_progIn

end

end KrakenRefinement.Ext
