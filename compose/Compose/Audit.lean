import Compose.Programs
import Compose.Spec
import Compose.Callees
import Compose.Verify
import Compose.Witness
import Compose.WitnessVerify

/-!
# Axiom audit of the composed theorems

Built with the package (`Compose.lean` imports it), so `lake build` fails if any theorem below
depends on an axiom outside `[propext, Classical.choice, Quot.sound]`: `#check_std_axioms n` is an
error in that case. Each passing line logs the axioms it found. `#check_std_axioms_of_modules
Compose` does the same for every theorem of the package's modules, helper lemmas included.
-/

namespace KrakenCompose.Audit

open Lean Elab Command in
/-- Error unless every axiom of the constant is in the given list. -/
def checkAxiomsLe (n : Name) (allowed : List Name) : CommandElabM Unit := do
  let axs ← liftCoreM (collectAxioms n)
  let bad := axs.filter (!allowed.contains ·)
  unless bad.isEmpty do
    throwError "{n}: unexpected axioms {bad.toList}"
  logInfo m!"{n}: ok {axs.toList}"

open Lean Elab Command in
/-- `#check_std_axioms n`: error unless `n`'s axioms are within the standard three. -/
elab "#check_std_axioms " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  checkAxiomsLe n [``propext, ``Classical.choice, ``Quot.sound]

open Lean Elab Command in
/-- `#check_std_axioms_of_modules p`: `#check_std_axioms` for every theorem declared in an imported
module whose name has the prefix `p`, and the count. -/
elab "#check_std_axioms_of_modules " id:ident : command => do
  let env ← getEnv
  let p := id.getId
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        if p.isPrefixOf env.header.moduleNames[i.toNat]! then names := names.push n
  let sorted := names.qsort (·.toString < ·.toString)
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  for n in sorted do
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (!std.contains ·)
    unless bad.isEmpty do throwError "{n}: unexpected axioms {bad.toList}"
  logInfo m!"{sorted.size} theorems of the modules {p}.*: ok"

end KrakenCompose.Audit

open KrakenCompose

-- leanVM's theorems, as composed here.
#check_std_axioms NativeRustcX64.XmssVerifier.verify_correct
#check_std_axioms NativeRustcX64.Mem.Memcpy.memcpy_spec
#check_std_axioms NativeRustcX64.Mem.Memset.memset_spec
#check_std_axioms NativeRustcX64.keccakF_spec
#check_std_axioms NativeRustcX64.Hasher.Update.update_spec
#check_std_axioms NativeRustcX64.Hasher.Finalize.finalize_spec

-- Programs.
#check_std_axioms memcpy_code_eq
#check_std_axioms memset_code_eq
#check_std_axioms xmssVerify_code_eq
#check_std_axioms keccakF_code_eq
#check_std_axioms update_code_eq
#check_std_axioms finalize_code_eq
#check_std_axioms fns_code_eq
#check_std_axioms memcpy_placed
#check_std_axioms memset_placed
#check_std_axioms xmssVerify_placed
#check_std_axioms keccakF_placed
#check_std_axioms update_placed
#check_std_axioms finalize_placed
#check_std_axioms verifyHost_labels'
#check_std_axioms entries
#check_std_axioms entries_starts
#check_std_axioms stackLV_memcpy
#check_std_axioms stackLV_memset
#check_std_axioms stackLV_xmssVerify
#check_std_axioms stackLV_keccakF
#check_std_axioms stackLV_update
#check_std_axioms stackLV_finalize
#check_std_axioms progInLV

-- The composed theorems.
#check_std_axioms rsp_mem_of_stackOk
#check_std_axioms spec_refines
#check_std_axioms update_spec'
#check_std_axioms finalize_spec'
#check_std_axioms memcpy_refines
#check_std_axioms memset_refines
#check_std_axioms keccakF_refines
#check_std_axioms update_refines
#check_std_axioms finalize_refines
#check_std_axioms verify_refines
#check_std_axioms verify_model

-- Non-vacuity.
#check_std_axioms startMemcpy_pre
#check_std_axioms startMemset_pre
#check_std_axioms memcpy_nonvacuous
#check_std_axioms memset_nonvacuous
#check_std_axioms memcpy_reached
#check_std_axioms memset_reached
#check_std_axioms rodata_rcBytes
#check_std_axioms rcAddr_eq
#check_std_axioms got_labels
#check_std_axioms start_gotSlotsOk
#check_std_axioms startKeccakF_pre
#check_std_axioms keccakF_nonvacuous
#check_std_axioms keccakF_reached
#check_std_axioms verify_nonvacuous
#check_std_axioms verify_reached

-- Every theorem of this package, helpers included (the lines above name the stated results).
#check_std_axioms_of_modules Compose

/-! The non-vacuity theorems take a choice source with an inhabited state type; Sail's
`trivialChoiceSource` is one. -/
section Concrete
open Sail Sail.ConcurrencyInterfaceV1 Out
local instance : SailChoice := ⟨trivialChoiceSource⟩
example := memcpy_reached (⟨()⟩ : Nonempty SailChoice.src.α)
example := memset_reached (⟨()⟩ : Nonempty SailChoice.src.α)
example := keccakF_reached (⟨()⟩ : Nonempty SailChoice.src.α)
example := verify_reached (⟨()⟩ : Nonempty SailChoice.src.α)
end Concrete
