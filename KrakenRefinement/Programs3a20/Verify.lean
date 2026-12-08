import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.Six

/-!
# One host holding xmss_verify with its five callees (leanVM 3a2085219b), at the ELF layout

leanVM's `verify_correct` (`formal/lean_sig_asm/NativeRustcX64/Xmss.lean` at 3a2085219b) is
stated for every Kraken `Host` that contains xmss_verify, memcpy, memset, keccak_f,
Hasher::update and Hasher::finalize. `verifyImage` is such a host program: the six bodies at their
addresses in the ELF built by leanVM's own link recipe, with every other symbol (`_start`,
sphincs_verify, the panic stubs, the round-constant table, ...) as a label over a gap
(`SetImage.build`, `Programs/Six.lean`), and the ELF's GOT slots.

* `verify_allPos`: every instruction has ELF bytes; in particular no `.align` of this generation
  is empty at its ELF address, so issue I-2 does not arise at this head;
* `verify_encodable`, `verify_codeConsistent`: `Encodable` (default hints) at this layout, and
  no two code bytes collide;
* `verify_<p>_infix`, `verify_entry`, `verify_labels_nodup`: each body sits in the host program at
  a known offset, its entry label is at its ELF address, and no label is defined twice;
* `verifyHost_progIn`: the host program is in `S_xmss3a20`.
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs

/-- xmss_verify and its five callees in one host program at their ELF addresses. -/
def verifySet : SetImage :=
  { fns := fns, symbols := LeanXmss3a20Elf.Elf.symbols, got := LeanXmss3a20Elf.Elf.gotSlots }

/-- The host program of `verifySet`. -/
def verifyImage : Image := verifySet.toImage

theorem verify_noWrap : verifyImage.NoWrap := by decide +kernel

/-- The `Host` holding xmss_verify and its five callees at their ELF layout. -/
@[instance_reducible] def verifyHost : Host := verifyImage.host verify_noWrap

/-- Every instruction has ELF bytes, so the layout sizes are the ELF sizes. -/
theorem verify_allPos : verifyImage.allPos = true := by decide +kernel

theorem verify_check : verifyImage.check = true := by decide +kernel

theorem verify_encodable : @Encodable verifyHost Enc.enc (fun _ => {}) :=
  verifyImage.encodable verify_noWrap verify_check

/-- No two code bytes collide, for any hints. -/
theorem verify_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent verifyHost Enc.enc hints :=
  verifyImage.codeConsistent verify_noWrap hints

/-! Where each body sits in the host program, and its entry label's address. -/

theorem verify_memcpy_infix : memcpyFn.code.IsInfixAt verifyImage.prog 7 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem verify_memset_infix : memsetFn.code.IsInfixAt verifyImage.prog 40 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem verify_xmssVerify_infix : xmssVerifyFn.code.IsInfixAt verifyImage.prog 74 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem verify_keccakF_infix : keccakFFn.code.IsInfixAt verifyImage.prog 870 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem verify_update_infix : updateFn.code.IsInfixAt verifyImage.prog 1488 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem verify_finalize_infix : finalizeFn.code.IsInfixAt verifyImage.prog 1597 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

/-- No label is defined twice in the host program (Kraken resolves a label to its first
definition). -/
theorem verify_labels_nodup :
    (verifyImage.prog.filterMap fun d => match d with | .label l => some l | _ => none).Nodup := by
  decide +kernel

theorem verify_entry : ∀ f ∈ verifySet.fns, verifyImage.labels.label f.entry = .ofNat f.start := by
  decide +kernel

/-- `ProgIn` for the host program of a `SetImage` from `ProgIn` for its bodies. -/
theorem setImage_progIn (F : SetImage) {S : Instr → Prop} (h : ∀ f ∈ F.fns, ProgIn S f.code) :
    ProgIn S F.toImage.prog := by
  rw [progIn_iff_mem]
  intro i hi
  obtain ⟨f, hf, hc⟩ := F.instr_mem hi
  exact (progIn_iff_mem.mp (h f hf)) i hc

/-- The host program is in `S_xmss3a20`. -/
theorem verifyHost_progIn : ProgIn S_xmss3a20 (letI := verifyHost; Host.prog) :=
  setImage_progIn verifySet fns_progIn

end KrakenRefinement.Programs3a20
