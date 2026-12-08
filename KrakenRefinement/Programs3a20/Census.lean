import KrakenRefinement.Programs3a20.Defs
import KrakenRefinement.Programs3a20.Set
import KrakenRefinement.Programs.Census
import KrakenRefinement.Programs.Defs

/-!
# Instruction census and `ProgIn` for the six programs of leanVM 3a2085219b

All by `decide +kernel` over the vendored programs (`fns`: memcpy, memset, xmss_verify,
keccak_f, Hasher::update, Hasher::finalize):

* `instrCount`: 27, 26, 771, 615, 103, 82 instructions (1624);
* `xmssCount`: `xmssB` (`S_xmss`) accepts all of them but two, both in xmss_verify;
  `movMI32Count`: those two are `MovMI32` (`movl $imm32, disp(%rsp)`), and `MovMI32` occurs
  nowhere else; `noPopToRsp`: no `pop` into `rsp`;
* `batchCount`: what each of `S_xmss`'s eight classifiers accepts per program (as
  `Programs.batchCount`); `batch_disjoint`: no instruction is accepted by two of them;
* `<p>_progIn`: `ProgIn S_xmss` for the five callees, `ProgIn S_xmss3a20` for all six
  (`xmssVerify_progIn`, `fns_progIn`);
* `callees_unchanged`: the five callees are the ae850bda programs (`Programs.*Fn.code`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Programs MovMI32

/-- The programs, in `fns` order. -/
def programs : List Program := fns.map (·.code)

theorem instrCount :
    programs.map (countInstrs fun _ => true) = [27, 26, 771, 615, 103, 82] := by
  decide +kernel

theorem xmssCount : programs.map (countInstrs xmssB) = [27, 26, 769, 615, 103, 82] := by
  decide +kernel

theorem movMI32Count : programs.map (countInstrs movMI32B) = [0, 0, 2, 0, 0, 0] := by
  decide +kernel

theorem xmss3a20Count :
    programs.map (countInstrs xmss3a20B) = [27, 26, 771, 615, 103, 82] := by
  decide +kernel

theorem noPopToRsp : programs.map (countInstrs popToRspB) = [0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Instructions each `S_xmss` classifier accepts, per program (rows in `batchBs` order). -/
theorem batchCount :
    batchBs.map (fun b => programs.map (countInstrs b)) =
      [[8, 7, 367, 200, 44, 32],
       [4, 5, 111, 213, 23, 15],
       [7, 6, 86, 65, 9, 7],
       [3, 3, 42, 111, 2, 3],
       [0, 0, 110, 25, 20, 20],
       [2, 2, 22, 0, 1, 2],
       [1, 1, 22, 0, 3, 3],
       [2, 2, 9, 1, 1, 0]] := by
  decide +kernel

theorem batch_disjoint :
    programs.map (countInstrs fun i => decide (1 < (batchBs.filter (· i)).length)) =
      [0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem memcpy_progIn : ProgIn S_xmss memcpyFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
theorem memset_progIn : ProgIn S_xmss memsetFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
theorem keccakF_progIn : ProgIn S_xmss keccakFFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
theorem update_progIn : ProgIn S_xmss updateFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)
theorem finalize_progIn : ProgIn S_xmss finalizeFn.code :=
  progIn_of_all (fun _ => xmssB_sound) (by decide +kernel)

/-- xmss_verify is in `S_xmss3a20` (not in `S_xmss`'s classifier: `xmssCount`). -/
theorem xmssVerify_progIn : ProgIn S_xmss3a20 xmssVerifyFn.code :=
  progIn_of_all (fun _ => xmss3a20B_sound) (by decide +kernel)

/-- The five callees are the same Kraken programs as at ae850bda (`Programs.*Fn.code`); only
xmss_verify changed. -/
theorem callees_unchanged :
    memcpyFn.code = Programs.memcpyFn.code ∧ memsetFn.code = Programs.memsetFn.code ∧
      keccakFFn.code = Programs.keccakFFn.code ∧ updateFn.code = Programs.updateFn.code ∧
      finalizeFn.code = Programs.finalizeFn.code := by
  decide +kernel

/-- Every program of `fns` is in `S_xmss3a20`. -/
theorem fns_progIn : ∀ f ∈ fns, ProgIn S_xmss3a20 f.code := by
  intro f hf
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact progIn_mono (fun _ => S_xmss3a20_of_xmss) memcpy_progIn
  · exact progIn_mono (fun _ => S_xmss3a20_of_xmss) memset_progIn
  · exact xmssVerify_progIn
  · exact progIn_mono (fun _ => S_xmss3a20_of_xmss) keccakF_progIn
  · exact progIn_mono (fun _ => S_xmss3a20_of_xmss) update_progIn
  · exact progIn_mono (fun _ => S_xmss3a20_of_xmss) finalize_progIn

end KrakenRefinement.Programs3a20
