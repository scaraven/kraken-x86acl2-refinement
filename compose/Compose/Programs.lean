import KrakenRefinement.Headline990.Step1
import NativeRustcX64.Xmss

/-!
# leanVM's program definitions are the ones the side conditions were proved for

leanVM's `verify_correct` and its per-function `*_spec` theorems (lean_sig_asm at 3a2085219b) are
about leanVM's own program definitions, `NativeRustcX64.Common.<F>.code` and
`NativeRustcX64.Xmss.XmssVerify.code`, which leanVM's `ingest_x64` elaborates from
`formal/lean_sig_asm/rustc/asm/signatures-x86_64.s`. The side conditions of the headline
(`ProgIn`, `Encodable`) and of the lift (`StackDiscipline`) were proved in `KrakenRefinement` for
the vendored copies, `NativeRustcX64At3a20.*.code` (`vendor/leanxmss3a20`), placed in
`verifyHost`. This module connects the two:

* `<f>_code_eq`: leanVM's definition and the vendored one are equal (`rfl`: the kernel unfolds both
  to the same list of directives).
* `<f>_placed`: leanVM's `Placed` for each of the six programs in `verifyHost`, at the directive
  offsets where `KrakenRefinement` put them (`verify_<f>_infix`), decided by the kernel. These are
  the `Placed` hypotheses of `verify_correct` and of the `*_spec` theorems.
* `stackLV_<f>`: the lift's program condition, `stackCheck` decided by the kernel on leanVM's own
  definitions (as `stack3a20_<f>` decides it on the vendored ones, and `stack_verifyHost` on the
  host program, which is what the composed theorems use).
* `entries`: the entry labels leanVM's statements start from are, under `verifyHost`, the ELF
  symbol addresses of the six functions.
-/

open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenCompose

/-! ## leanVM's definitions are the vendored ones -/

theorem memcpy_code_eq :
    NativeRustcX64.Common.Memcpy.code = NativeRustcX64At3a20.Common.Memcpy.code := rfl
theorem memset_code_eq :
    NativeRustcX64.Common.Memset.code = NativeRustcX64At3a20.Common.Memset.code := rfl
theorem xmssVerify_code_eq :
    NativeRustcX64.Xmss.XmssVerify.code = NativeRustcX64At3a20.Xmss.XmssVerify.code := rfl
theorem keccakF_code_eq :
    NativeRustcX64.Common.KeccakF.code = NativeRustcX64At3a20.Common.KeccakF.code := rfl
theorem update_code_eq :
    NativeRustcX64.Common.Update.code = NativeRustcX64At3a20.Common.Update.code := rfl
theorem finalize_code_eq :
    NativeRustcX64.Common.Finalize.code = NativeRustcX64At3a20.Common.Finalize.code := rfl

/-- The six bodies of `verifyHost` are leanVM's definitions. -/
theorem fns_code_eq :
    fns.map (·.code) = [NativeRustcX64.Common.Memcpy.code, NativeRustcX64.Common.Memset.code,
      NativeRustcX64.Xmss.XmssVerify.code, NativeRustcX64.Common.KeccakF.code,
      NativeRustcX64.Common.Update.code, NativeRustcX64.Common.Finalize.code] := rfl

/-! ## `Placed` in `verifyHost` -/

section
attribute [local instance] verifyHost

theorem memcpy_placed : NativeRustcX64.Placed NativeRustcX64.Common.Memcpy.code 7 := by
  decide +kernel
theorem memset_placed : NativeRustcX64.Placed NativeRustcX64.Common.Memset.code 40 := by
  decide +kernel
theorem xmssVerify_placed : NativeRustcX64.Placed NativeRustcX64.Xmss.XmssVerify.code 74 := by
  decide +kernel
theorem keccakF_placed : NativeRustcX64.Placed NativeRustcX64.Common.KeccakF.code 870 := by
  decide +kernel
theorem update_placed : NativeRustcX64.Placed NativeRustcX64.Common.Update.code 1488 := by
  decide +kernel
theorem finalize_placed : NativeRustcX64.Placed NativeRustcX64.Common.Finalize.code 1597 := by
  decide +kernel

/-- The labels `verifyHost` derives are `verifyImage.labels`: `verifyHost_labels` with the instance
written as it occurs in goals, so that `rw` finds it (it does not find `verifyHost_labels`'s
`letI … inferInstance` form). -/
theorem verifyHost_labels' : @instLabelsOfHost verifyHost = verifyImage.labels := verifyHost_labels

/-- The entry labels of leanVM's statements, under `verifyHost`: the ELF symbols of memcpy,
memset, xmss_verify, keccak_f, Hasher::update and Hasher::finalize. -/
theorem entries :
    [label NativeRustcX64.Common.Memcpy.entryLabel, label NativeRustcX64.Common.Memset.entryLabel,
      label NativeRustcX64.Xmss.XmssVerify.entryLabel,
      label NativeRustcX64.Common.KeccakF.entryLabel,
      label NativeRustcX64.Common.Update.entryLabel,
      label NativeRustcX64.Common.Finalize.entryLabel] =
    [0x2014e0, 0x201540, 0x204990, 0x205b40, 0x206460, 0x206640] := by
  rw [verifyHost_labels']
  decide +kernel

/-- The entry labels are the pcs of the six start states of `Programs3a20/Start.lean`. -/
theorem entries_starts :
    [label NativeRustcX64.Common.Memcpy.entryLabel, label NativeRustcX64.Common.Memset.entryLabel,
      label NativeRustcX64.Xmss.XmssVerify.entryLabel,
      label NativeRustcX64.Common.KeccakF.entryLabel,
      label NativeRustcX64.Common.Update.entryLabel,
      label NativeRustcX64.Common.Finalize.entryLabel] = starts.map (·.pc) := by
  rw [entries]
  decide +kernel

end

/-! ## The lift's program condition on leanVM's definitions -/

theorem stackLV_memcpy : StackDiscipline NativeRustcX64.Common.Memcpy.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stackLV_memset : StackDiscipline NativeRustcX64.Common.Memset.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stackLV_xmssVerify : StackDiscipline NativeRustcX64.Xmss.XmssVerify.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stackLV_keccakF : StackDiscipline NativeRustcX64.Common.KeccakF.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stackLV_update : StackDiscipline NativeRustcX64.Common.Update.code :=
  stackDiscipline_of_check (by decide +kernel)
theorem stackLV_finalize : StackDiscipline NativeRustcX64.Common.Finalize.code :=
  stackDiscipline_of_check (by decide +kernel)

/-- `ProgIn S_xmss3a20` on leanVM's six definitions (the census of `KrakenRefinement`, through
the equalities). -/
theorem progInLV : ∀ c ∈ [NativeRustcX64.Common.Memcpy.code, NativeRustcX64.Common.Memset.code,
      NativeRustcX64.Xmss.XmssVerify.code, NativeRustcX64.Common.KeccakF.code,
      NativeRustcX64.Common.Update.code, NativeRustcX64.Common.Finalize.code],
    ProgIn S_xmss3a20 c := by
  rw [← fns_code_eq]
  intro c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  exact fns_progIn f hf

end KrakenCompose
