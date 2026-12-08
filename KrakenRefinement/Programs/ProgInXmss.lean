import KrakenRefinement.Programs.Census
import KrakenRefinement.Programs.ProgInHost
import KrakenRefinement.Programs.Six
import KrakenRefinement.Programs.EncMemcpy
import KrakenRefinement.Programs.EncMemset
import KrakenRefinement.Programs.EncKeccakF
import KrakenRefinement.Programs.EncUpdate
import KrakenRefinement.Programs.EncFinalize
import KrakenRefinement.Programs.EncLayerRead
import KrakenRefinement.Sim.Xmss.Sound

/-!
# `ProgIn S_xmss` for the eight leanXMSS programs and their hosts

For each of the eight vendored programs, `ProgIn S_xmss <p>Fn.code`: every instruction is in
`S_xmss` and none is a `pop` into `rsp`. Each is `progIn_of_all xmssB_sound` applied to a
`decide +kernel` check of `allInstrs xmssB` on the concrete program; xmss_verify and wots_leaf
are included (`ProgIn` constrains the forms only; their obstacle is `Encodable`, issue I-2).

The host programs add no instruction: `ProgIn S_xmss` of each single-function host program
(`ElfFn.progIn_prog`; `Host.prog` of `<p>Host` is `<p>Fn.prog` by definition) and of the
six-body host `sixHost` (`six_progIn`).
-/

namespace KrakenRefinement.Programs

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify

/-- memcpy is in `S_xmss`. -/
theorem memcpy_progIn : ProgIn S_xmss memcpyFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- memset is in `S_xmss`. -/
theorem memset_progIn : ProgIn S_xmss memsetFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- xmss_verify is in `S_xmss`. -/
theorem xmssVerify_progIn : ProgIn S_xmss xmssVerifyFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- keccak_f is in `S_xmss`. -/
theorem keccakF_progIn : ProgIn S_xmss keccakFFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- Hasher::update is in `S_xmss`. -/
theorem update_progIn : ProgIn S_xmss updateFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- Hasher::finalize is in `S_xmss`. -/
theorem finalize_progIn : ProgIn S_xmss finalizeFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- LayerSignature::read is in `S_xmss`. -/
theorem layerRead_progIn : ProgIn S_xmss layerReadFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
/-- wots_leaf is in `S_xmss`. -/
theorem wotsLeaf_progIn : ProgIn S_xmss wotsLeafFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)

/-! ## The host programs -/

/-- The program of `memcpyHost` is in `S_xmss`. -/
theorem memcpyHost_progIn : ProgIn S_xmss (letI := memcpyHost; Host.prog) := by
  rw [show (letI := memcpyHost; Host.prog) = memcpyFn.prog from
    memcpyFn.host_prog memcpy_noWrap]
  exact memcpyFn.progIn_prog memcpy_progIn
/-- The program of `memsetHost` is in `S_xmss`. -/
theorem memsetHost_progIn : ProgIn S_xmss (letI := memsetHost; Host.prog) := by
  rw [show (letI := memsetHost; Host.prog) = memsetFn.prog from
    memsetFn.host_prog memset_noWrap]
  exact memsetFn.progIn_prog memset_progIn
/-- The program of `keccakFHost` is in `S_xmss`. -/
theorem keccakFHost_progIn : ProgIn S_xmss (letI := keccakFHost; Host.prog) := by
  rw [show (letI := keccakFHost; Host.prog) = keccakFFn.prog from
    keccakFFn.host_prog keccakF_noWrap]
  exact keccakFFn.progIn_prog keccakF_progIn
/-- The program of `updateHost` is in `S_xmss`. -/
theorem updateHost_progIn : ProgIn S_xmss (letI := updateHost; Host.prog) := by
  rw [show (letI := updateHost; Host.prog) = updateFn.prog from
    updateFn.host_prog update_noWrap]
  exact updateFn.progIn_prog update_progIn
/-- The program of `finalizeHost` is in `S_xmss`. -/
theorem finalizeHost_progIn : ProgIn S_xmss (letI := finalizeHost; Host.prog) := by
  rw [show (letI := finalizeHost; Host.prog) = finalizeFn.prog from
    finalizeFn.host_prog finalize_noWrap]
  exact finalizeFn.progIn_prog finalize_progIn
/-- The program of `layerReadHost` is in `S_xmss`. -/
theorem layerReadHost_progIn : ProgIn S_xmss (letI := layerReadHost; Host.prog) := by
  rw [show (letI := layerReadHost; Host.prog) = layerReadFn.prog from
    layerReadFn.host_prog layerRead_noWrap]
  exact layerReadFn.progIn_prog layerRead_progIn

/-- The six-body host program is in `S_xmss`. -/
theorem sixHost_progIn : ProgIn S_xmss (letI := sixHost; Host.prog) :=
  six_progIn fun f hf => by
    simp only [sixSet, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact memcpy_progIn
    · exact memset_progIn
    · exact keccakF_progIn
    · exact update_progIn
    · exact finalize_progIn
    · exact layerRead_progIn

end KrakenRefinement.Programs
