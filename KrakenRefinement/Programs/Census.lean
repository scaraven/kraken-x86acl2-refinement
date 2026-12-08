import KrakenRefinement.Programs.Forms
import KrakenRefinement.Sim.Xmss.Classify

/-!
# Per-batch kernel counts over the eight vendored programs

`batchBs` lists the eight classifiers of `S_xmss` in its order: `pilotB` (`S_pilot`), `lib7B`
(`S_lib7`), and the batch classifiers `aluRegB`, `aluImmB`, `memAluB`, `narrowMemB`, `controlB`,
`nopAlignB` (B1 to B6), each proved sound for its disjunct (`Sim/Xmss/Sound.lean`). All counts
are decided by `decide +kernel` over the vendored programs (`programs`, census order memcpy,
memset, xmss_verify, keccak_f, Hasher::update, Hasher::finalize, LayerSignature::read,
wots_leaf), with no leanVM checkout:

* `batchCount`: instructions each classifier accepts, per program; `batchTotal`: their sums,
  677, 440, 213, 190, 202, 46, 35, 16, the coverage table of `doc/evidence/stageC-plan.md` §2;
* `batch_disjoint`: no instruction of the eight programs is accepted by two classifiers, so the
  table's rows partition the corpus;
* `xmssCount`: `xmssB` accepts every instruction (1819 in total, `xmss_total`).
-/

namespace KrakenRefinement.Programs

open KrakenRefinement.Sim.Classify

/-- The eight classifiers of `S_xmss`, in the order of its disjuncts. -/
def batchBs : List (Instr → Bool) :=
  [pilotB, lib7B, Sim.AluReg.Classify.aluRegB, Sim.AluImm.Classify.aluImmB, Sim.MemAlu.memAluB,
    Sim.NarrowMem.narrowMemB, Sim.Control.Classify.controlB, Sim.NopAlign.nopAlignB]

/-- `xmssB` is the disjunction of `batchBs`. -/
theorem xmssB_eq_any (i : Instr) : xmssB i = batchBs.any (· i) := by
  simp only [xmssB, batchBs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-- Instructions each classifier accepts, per program (rows in `batchBs` order, columns in
`programs` order). -/
theorem batchCount :
    batchBs.map (fun b => programs.map (countInstrs b)) =
      [[8, 7, 56, 200, 44, 32, 110, 220],
       [4, 5, 47, 213, 23, 15, 37, 96],
       [7, 6, 44, 65, 9, 7, 6, 69],
       [3, 3, 16, 111, 2, 3, 14, 38],
       [0, 0, 31, 25, 20, 20, 11, 95],
       [2, 2, 12, 0, 1, 2, 0, 27],
       [1, 1, 6, 0, 3, 3, 3, 18],
       [2, 2, 2, 1, 1, 0, 1, 7]] := by
  decide +kernel

/-- The row sums of `batchCount`: the plan's coverage table. -/
theorem batchTotal :
    batchBs.map (fun b => (programs.map (countInstrs b)).sum) =
      [677, 440, 213, 190, 202, 46, 35, 16] := by
  have h := congrArg (List.map List.sum) batchCount
  rw [List.map_map] at h
  exact h

/-- No instruction of the eight programs is accepted by two of the classifiers. -/
theorem batch_disjoint :
    programs.map (countInstrs fun i => decide (1 < (batchBs.filter (· i)).length)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- `xmssB` accepts every instruction of the eight programs (`instrCount`). -/
theorem xmssCount :
    programs.map (countInstrs xmssB) = [27, 26, 214, 615, 103, 82, 182, 570] := by
  decide +kernel

/-- `xmssB` accepts 1819 instructions in all. -/
theorem xmss_total : (programs.map (countInstrs xmssB)).sum = 1819 := by
  rw [xmssCount]; rfl

end KrakenRefinement.Programs
