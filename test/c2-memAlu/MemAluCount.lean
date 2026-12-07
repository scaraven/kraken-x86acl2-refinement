import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.MemAlu.Classify

/-!
# B3 `MemAlu`: `memAluB` on the eight leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`) counts of the instructions `memAluB` accepts
in each program, per form, and the check that none of them is already in `S_pilot ∨ S_lib7`. The
plan (`doc/evidence/stageC-plan.md`, B3) assigns 202 instructions to the batch: `XorMR64` 104,
`XorRM64` 25, `Lea64` 73. Program order as in `test/census/DecideCost.lean`: memcpy, memset,
xmss_verify, keccak_f, Hasher::update, Hasher::finalize, LayerSignature::read, wots_leaf.
The theorems compare counts, not the identity of the accepted instructions: that `memAluB`
accepts exactly the plan's 202 rests on these per-program, per-form counts together with the
cross-check against `test/census/results/raw-llvm.tsv` in `doc/evidence/c2-memAlu.md`.
Run with `run.sh` (see README.md).
-/

open KrakenRefinement.Sim.Classify KrakenRefinement.Sim.MemAlu NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

-- all of B3: 0 + 0 + 31 + 25 + 20 + 20 + 11 + 95 = 202
theorem memAlu_count :
    programs.map (countInstrs memAluB) = [0, 0, 31, 25, 20, 20, 11, 95] := by
  decide +kernel

-- XorMR64: 2 + 17 + 17 + 68 = 104
theorem xorMR64_count :
    programs.map (countInstrs xorMR64B) = [0, 0, 0, 2, 17, 17, 0, 68] := by
  decide +kernel

-- XorRM64: 2 + 23 = 25
theorem xorRM64_count :
    programs.map (countInstrs xorRM64B) = [0, 0, 2, 23, 0, 0, 0, 0] := by
  decide +kernel

-- Lea64: 29 + 3 + 3 + 11 + 27 = 73
theorem lea64_count :
    programs.map (countInstrs lea64B) = [0, 0, 29, 0, 3, 3, 11, 27] := by
  decide +kernel

-- no overlap with S_pilot ∨ S_lib7
theorem memAlu_disjoint :
    programs.map (countInstrs fun i => memAluB i && (pilotB i || lib7B i)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- S_pilot ∨ S_lib7 ∨ S_memAlu: lib7_count (DecideCost.lean) plus memAlu_count
theorem lib7_memAlu_count :
    programs.map (countInstrs fun i => pilotB i || lib7B i || memAluB i) =
      [12, 12, 134, 438, 87, 67, 158, 411] := by
  decide +kernel

#print axioms memAlu_count
#print axioms xorMR64_count
#print axioms xorRM64_count
#print axioms lea64_count
#print axioms memAlu_disjoint
#print axioms lib7_memAlu_count
