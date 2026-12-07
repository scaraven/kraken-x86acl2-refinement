import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify

/-!
# Cost of deciding form membership on the concrete leanXMSS programs

Kernel-checked `decide +kernel` (no `native_decide`) of statements over leanVM's elaborated
programs. Plain `decide` hits `maxRecDepth` in the elaborator's own evaluation of `countInstrs`
on keccak_f, so C3 should use `decide +kernel`. `countInstrs pilotB` evaluates the `S_pilot`
classifier on every instruction (no early exit), so its cost bounds what a full
`allInstrs S_xmssB` check costs per disjunct; `allInstrs (fun _ => true)` measures the walk plus
`popToRspB` alone. Measured with `/usr/bin/time lake env lean DecideCost.lean`
(`doc/evidence/stageC-plan.md`).
-/

open KrakenRefinement.Sim.Classify NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

-- memcpy: 27 instructions, 8 in S_pilot
theorem memcpy_count : countInstrs pilotB Common.Memcpy.code = 8 := by decide +kernel
theorem memcpy_all : allInstrs (fun _ => true) Common.Memcpy.code = true := by decide +kernel

-- keccak_f: 615 instructions (the largest program), 200 in S_pilot
theorem keccak_count : countInstrs pilotB Common.KeccakF.code = 200 := by decide +kernel
theorem keccak_all : allInstrs (fun _ => true) Common.KeccakF.code = true := by decide +kernel

-- all eight programs (counts as in test/census/results/raw-llvm.tsv)
theorem all_count : programs.map (countInstrs pilotB) = [8, 7, 56, 200, 44, 32, 110, 220] := by
  decide +kernel
theorem all_walk : programs.all (allInstrs fun _ => true) = true := by decide +kernel

-- pass 2: S_pilot ∨ S_lib2 (counts as in doc/evidence/stageC-plan.md)
theorem lib2_count :
    programs.map (countInstrs fun i => pilotB i || lib2B i) =
      [10, 10, 91, 363, 64, 45, 145, 277] := by
  decide +kernel

-- pass 3: S_pilot ∨ S_lib3 (adds XorRR32: 25)
theorem lib3_count :
    programs.map (countInstrs fun i => pilotB i || lib3B i) =
      [12, 12, 97, 363, 65, 47, 147, 287] := by
  decide +kernel

-- pass 4: S_pilot ∨ S_lib4 (adds SetccR: 1, in xmss_verify)
theorem lib4_count :
    programs.map (countInstrs fun i => pilotB i || lib4B i) =
      [12, 12, 98, 363, 65, 47, 147, 287] := by
  decide +kernel

-- pass 5: S_pilot ∨ S_lib5 (adds MovLoad32: 5, one in xmss_verify, four in wots_leaf)
theorem lib5_count :
    programs.map (countInstrs fun i => pilotB i || lib5B i) =
      [12, 12, 99, 363, 65, 47, 147, 291] := by
  decide +kernel

-- pass 5: S_pilot ∨ S_lib6 (adds MovStore32: 8, three in xmss_verify, five in wots_leaf)
theorem lib6_count :
    programs.map (countInstrs fun i => pilotB i || lib6B i) =
      [12, 12, 102, 363, 65, 47, 147, 296] := by
  decide +kernel

-- round 1: S_pilot ∨ S_lib7 (adds AndRR, OrRR, SubRR: 73; 1 in xmss_verify, 50 in keccak_f,
-- 2 in Hasher::update, 20 in wots_leaf)
theorem lib7_count :
    programs.map (countInstrs fun i => pilotB i || lib7B i) =
      [12, 12, 103, 413, 67, 47, 147, 316] := by
  decide +kernel

#print axioms keccak_count
#print axioms all_count
#print axioms lib2_count
#print axioms lib3_count
#print axioms lib4_count
#print axioms lib5_count
#print axioms lib6_count
#print axioms lib7_count
