import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.NarrowMem.Classify

/-!
# B4 `NarrowMem`: `narrowMemB` on the eight leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`) counts of the instructions `narrowMemB`
accepts in each program, per form, and the check that none of them is already in
`S_pilot ∨ S_lib7`. The plan (`doc/evidence/stageC-plan.md`, B4) assigns 46 instructions to the
batch: `MovStoreW` 10 + 5, `MovMI` 11 + 1 + 6, `Movzx8to32`/`Movzx16to32` 3 + 1, `AluMI8` 2 + 4
(cmp, xor), `Lea32` 2 + 1. Program order as in `test/census/DecideCost.lean`: memcpy, memset,
xmss_verify, keccak_f, Hasher::update, Hasher::finalize, LayerSignature::read, wots_leaf.
The theorems compare counts, not the identity of the accepted instructions: that `narrowMemB`
accepts exactly the plan's 46 rests on these per-program, per-form counts together with the
cross-check against `test/census/results/raw-llvm.tsv` in `doc/evidence/c2-narrowMem.md`.
Run with `run.sh` (see README.md).
-/

open KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NarrowMem NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

-- all of B4: 2 + 2 + 12 + 0 + 1 + 2 + 0 + 27 = 46
theorem narrowMem_count :
    programs.map (countInstrs narrowMemB) = [2, 2, 12, 0, 1, 2, 0, 27] := by
  decide +kernel

-- MovStore8: 1 + 1 + 2 + 6 = 10
theorem movStore8_count :
    programs.map (countInstrs movStore8B) = [1, 1, 2, 0, 0, 0, 0, 6] := by
  decide +kernel

-- MovStore16: 2 + 3 = 5
theorem movStore16_count :
    programs.map (countInstrs movStore16B) = [0, 0, 2, 0, 0, 0, 0, 3] := by
  decide +kernel

-- MovMI64: 3 + 1 + 7 = 11
theorem movMI64_count :
    programs.map (countInstrs movMI64B) = [0, 0, 3, 0, 1, 0, 0, 7] := by
  decide +kernel

-- MovMI16: 1
theorem movMI16_count :
    programs.map (countInstrs movMI16B) = [0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

-- MovMI8: 2 + 4 = 6
theorem movMI8_count :
    programs.map (countInstrs movMI8B) = [0, 0, 2, 0, 0, 0, 0, 4] := by
  decide +kernel

-- Movzx8to32 (low-byte register 1, memory 2, ah..bh 0) and Movzx16to32 (register 0, memory 1): 4
theorem movzx_count :
    [movzx8RB, movzx16RB, movzx8MB, movzx16MB, movzx8HB].map
        (fun f => programs.map (countInstrs f)) =
      [[0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1],
       [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel

-- AluMI8: xor 2 + 2 = 4, cmp 2
theorem aluMI8_count :
    [xorMI8B, cmpMI8B].map (fun f => programs.map (countInstrs f)) =
      [[0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 2, 0, 0, 0, 0, 0]] := by
  decide +kernel

-- Lea32: 1 + 2 = 3
theorem lea32_count :
    programs.map (countInstrs lea32B) = [0, 0, 1, 0, 0, 0, 0, 2] := by
  decide +kernel

-- no overlap with S_pilot ∨ S_lib7
theorem narrowMem_disjoint :
    programs.map (countInstrs fun i => narrowMemB i && (pilotB i || lib7B i)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- S_pilot ∨ S_lib7 ∨ S_narrowMem: lib7_count (DecideCost.lean) plus narrowMem_count
theorem lib7_narrowMem_count :
    programs.map (countInstrs fun i => pilotB i || lib7B i || narrowMemB i) =
      [14, 14, 115, 413, 68, 49, 147, 343] := by
  decide +kernel

#print axioms narrowMem_count
#print axioms movStore8_count
#print axioms movStore16_count
#print axioms movMI64_count
#print axioms movMI16_count
#print axioms movMI8_count
#print axioms movzx_count
#print axioms aluMI8_count
#print axioms lea32_count
#print axioms narrowMem_disjoint
#print axioms lib7_narrowMem_count
