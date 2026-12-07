import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.NopAlign.Classify

/-!
# B6 `NopAlign`: census count of `nopAlignB` on the eight leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`), as in `test/census/DecideCost.lean`.
The plan (`doc/evidence/stageC-plan.md`, B6) assigns 16 directives to `NopAlign`: every
`.nopalign` of the corpus (`nopalign 16, none`), none of them in `S_pilot` or `S_lib7`.
Build with `setup.sh` (this directory), then `timeout 1200 lake env lean Count.lean` there.
-/

open KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NopAlign NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

/-- Every `.nopalign` directive of a program (any alignment, any fill). -/
def nopalignAnyB : Instr → Bool
  | .regular _ _ (.nopalign _ _) => true
  | _ => false

/-- `nopAlignB` accepts 16 directives in total: 2, 2, 2, 1, 1, 0, 1, 7 per program. -/
theorem nopAlign_count :
    programs.map (countInstrs nopAlignB) = [2, 2, 2, 1, 1, 0, 1, 7] := by
  decide +kernel

/-- They are all the `.nopalign` directives of the corpus: no fill byte anywhere. -/
theorem nopalign_all_count :
    programs.map (countInstrs nopalignAnyB) = programs.map (countInstrs nopAlignB) := by
  decide +kernel

/-- None of them is in `S_pilot` or `S_lib7`, so the batch's 16 are new coverage. -/
theorem nopAlign_disjoint :
    programs.map (countInstrs fun i => nopAlignB i && (pilotB i || lib7B i)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Coverage of `S_pilot ∨ S_lib7 ∨ S_nopAlign` per program (`lib7_count` in `DecideCost.lean`
plus `nopAlign_count`). -/
theorem lib7_nopAlign_count :
    programs.map (countInstrs fun i => pilotB i || lib7B i || nopAlignB i) =
      [14, 14, 105, 414, 68, 47, 148, 323] := by
  decide +kernel

#print axioms nopAlign_count
#print axioms nopalign_all_count
#print axioms nopAlign_disjoint
#print axioms lib7_nopAlign_count
