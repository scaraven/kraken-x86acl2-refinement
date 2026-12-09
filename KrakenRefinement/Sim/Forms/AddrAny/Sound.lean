import KrakenRefinement.Sim.Forms.AddrAny
import KrakenRefinement.Sim.Forms.AddrAny.Classify

/-!
# Stage S7 (`AddrAny`): soundness of the classifier

`addrAnyB_sound`: an instruction `addrAnyB` accepts is in `S_addrAny`.
-/

namespace KrakenRefinement.Sim.AddrAny.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;>
    first
    | exact ⟨_, rfl⟩
    | exact ⟨_, _, rfl⟩
    | exact ⟨_, _, _, rfl⟩
    | exact ⟨_, _, _, _, rfl⟩
    | exact ⟨_, _, _, _, _, rfl⟩
    | cases $h:ident))

theorem addrAnyB_sound {i : Instr} (h : addrAnyB i = true) : S_addrAny i := by
  simp only [addrAnyB, Bool.or_eq_true] at h
  unfold S_addrAny
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h
  · left; classify_sound movLoad64AnyB h
  · (iterate 1 right); left; classify_sound movStore64AnyB h
  · (iterate 2 right); left; classify_sound lea64AnyB h
  · (iterate 3 right); left; classify_sound xorRM64AnyB h
  · (iterate 4 right); left; classify_sound adcRM64AnyB h
  · (iterate 5 right); left; classify_sound sbbRM64AnyB h
  · (iterate 6 right); left; classify_sound movLoad32AnyB h
  · (iterate 7 right); left; classify_sound movStore32AnyB h
  · (iterate 8 right); left; classify_sound xorMR64AnyB h
  · (iterate 9 right); left; classify_sound movStore8AnyB h
  · (iterate 10 right); left; classify_sound movStore16AnyB h
  · (iterate 11 right); left; classify_sound movMI64AnyB h
  · (iterate 12 right); left; classify_sound movMI32AnyB h
  · (iterate 13 right); left; classify_sound movMI16AnyB h
  · (iterate 14 right); left; classify_sound movMI8AnyB h
  · (iterate 15 right); left; classify_sound lea32AnyB h
  · (iterate 16 right); left; classify_sound movzx8MAnyB h
  · (iterate 17 right); left; classify_sound movzx16MAnyB h
  · (iterate 18 right); left; classify_sound movsx8M32AnyB h
  · (iterate 19 right); left; classify_sound movsx16M32AnyB h
  · (iterate 20 right); left; classify_sound movzx8M64AnyB h
  · (iterate 21 right); left; classify_sound movzx16M64AnyB h
  · (iterate 22 right); left; classify_sound movsx8M64AnyB h
  · (iterate 23 right); left; classify_sound movsx16M64AnyB h
  · (iterate 24 right); left; classify_sound movsxd64MAnyB h
  · (iterate 25 right); left; classify_sound xorMI8AnyB h
  · (iterate 26 right); left; classify_sound cmpMI8AnyB h
  · (iterate 27 right); left; classify_sound cmovM64AnyB h
  · (iterate 28 right); left; classify_sound cmovM32AnyB h
  · (iterate 29 right); left; classify_sound imulRM64AnyB h
  · (iterate 30 right); left; classify_sound imulRM32AnyB h
  · (iterate 31 right); left; classify_sound imulRMI64AnyB h
  · (iterate 32 right); left; classify_sound imulRMI32AnyB h
  · (iterate 33 right); left; classify_sound mulM64AnyB h
  · (iterate 34 right); left; classify_sound mulM32AnyB h
  · (iterate 35 right); left; classify_sound imul1M64AnyB h
  · (iterate 36 right); left; classify_sound imul1M32AnyB h
  · (iterate 37 right); left; classify_sound jmpMemAnyB h
  · (iterate 38 right); left; classify_sound callMemAnyB h
  · (iterate 39 right); left; classify_sound movsx8M64AB h
  · (iterate 40 right); left; classify_sound movsx16M64AB h
  · (iterate 41 right); left; classify_sound movsx8M32AB h
  · (iterate 42 right); left; classify_sound movsx16M32AB h
  · (iterate 43 right); left; classify_sound movzx8M64AB h
  · (iterate 44 right); left; classify_sound movzx16M64AB h
  · (iterate 45 right); left; classify_sound cmovM64AB h
  · (iterate 46 right); left; classify_sound cmovM32AB h
  · (iterate 47 right); left; classify_sound imulRM64AB h
  · (iterate 48 right); left; classify_sound imulRM32AB h
  · (iterate 49 right); left; classify_sound mulM64AB h
  · (iterate 50 right); left; classify_sound mulM32AB h
  · (iterate 51 right); left; classify_sound imul1M64AB h
  · (iterate 52 right); left; classify_sound imul1M32AB h
  · (iterate 53 right); left; classify_sound adcRM64AB h
  · (iterate 54 right); left; classify_sound sbbRM64AB h
  · (iterate 55 right); left; classify_sound movsxd64MAB h
  · (iterate 56 right); left; classify_sound jmpMemAB h
  · (iterate 57 right); left; classify_sound callMemAB h
  · (iterate 58 right); left; classify_sound imulRMI64AB h
  · (iterate 59 right); left; classify_sound imulRMI32AB h
  · (iterate 60 right); left; unfold movLoad64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 61 right); left; unfold movLoad32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 62 right); left; unfold movStore64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 63 right); left; unfold movStore32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 64 right); left; unfold movStore16AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 65 right); left; unfold movStore8AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 66 right); left; unfold lea64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 67 right); left; unfold lea32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 68 right); left; unfold xorRM64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 69 right); left; unfold xorMR64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 70 right); left; unfold movzx8MAAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 71 right); left; unfold movzx16MAAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 72 right); left; unfold movsx8M64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 73 right); left; unfold movsx16M64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 74 right); left; unfold movsx8M32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 75 right); left; unfold movsx16M32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 76 right); left; unfold movzx8M64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 77 right); left; unfold movzx16M64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 78 right); left; unfold cmovM64AAnyB at h
    split at h <;> first | exact ⟨_, _, none, _, _, rfl⟩ | exact ⟨_, _, some _, _, _, rfl⟩ | cases h
  · (iterate 79 right); left; unfold cmovM32AAnyB at h
    split at h <;> first | exact ⟨_, _, none, _, _, rfl⟩ | exact ⟨_, _, some _, _, _, rfl⟩ | cases h
  · (iterate 80 right); left; unfold imulRM64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 81 right); left; unfold imulRM32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 82 right); left; unfold mulM64AAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 83 right); left; unfold mulM32AAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 84 right); left; unfold imul1M64AAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 85 right); left; unfold imul1M32AAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 86 right); left; unfold adcRM64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 87 right); left; unfold sbbRM64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 88 right); left; unfold movsxd64MAAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, rfl⟩ | exact ⟨_, some _, _, _, rfl⟩ | cases h
  · (iterate 89 right); left; unfold jmpMemAAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 90 right); left; unfold callMemAAnyB at h
    split at h <;> first | exact ⟨none, _, _, rfl⟩ | exact ⟨some _, _, _, rfl⟩ | cases h
  · (iterate 91 right); left; unfold movMI64AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 92 right); left; unfold movMI32AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 93 right); left; unfold movMI16AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 94 right); left; unfold movMI8AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 95 right); left; unfold xorMI8AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 96 right); left; unfold cmpMI8AAnyB at h
    split at h <;> first | exact ⟨none, _, _, _, rfl⟩ | exact ⟨some _, _, _, _, rfl⟩ | cases h
  · (iterate 97 right); left; unfold imulRMI64AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, _, rfl⟩ | exact ⟨_, some _, _, _, _, rfl⟩ | cases h
  · (iterate 98 right); unfold imulRMI32AAnyB at h
    split at h <;> first | exact ⟨_, none, _, _, _, rfl⟩ | exact ⟨_, some _, _, _, _, rfl⟩ | cases h

end KrakenRefinement.Sim.AddrAny.Classify
