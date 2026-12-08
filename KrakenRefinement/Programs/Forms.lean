import KrakenRefinement.Programs.Defs
import KrakenRefinement.Sim.Lib.ClassifySound
import KrakenRefinement.Sim.Lib.Lib7

/-!
# `ProgIn` scaffold for the eight programs

`programs`: the eight vendored programs in the census order; `instrCount`: their instruction
counts; `noPopToRsp`: none of them has a `pop` into `rsp` (decided).

`nowB`: `pilotB || lib7B`, the classifier of `S_pilot ∨ S_lib7` (`nowB_sound`);
`scripts/leanxmss-report.lean` uses it to pick out the instructions only a batch accepts.
`progIn_of_cover`: for any further classifier `b` sound for a set `S`, a program all of whose
instructions pass `nowB || b` is in `S_pilot ∨ S_lib7 ∨ S`. `nowCount`: how many instructions of
each program `nowB` accepts.

The full instruction set `S_xmss`, its classifier `xmssB` and the per-batch counts are in
`Sim/Xmss.lean`, `Programs/ProgInXmss.lean` and `Programs/Census.lean`; `ProgInXmss.lean`
uses `xmssB_sound` directly, not `progIn_of_cover`.
-/

namespace KrakenRefinement.Programs

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify

/-- The classifier of the pilot and the C1 library, `S_pilot ∨ S_lib7`. -/
def nowB (i : Instr) : Bool := pilotB i || lib7B i

/-- `nowB` is sound for `S_pilot ∨ S_lib7`. -/
theorem nowB_sound {i : Instr} (h : nowB i = true) : S_pilot i ∨ S_lib7 i := by
  unfold nowB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (pilotB_sound h)
  · exact .inr (lib7B_sound h)

/-- `ProgIn` from `nowB` and any further classifier `b` sound for `S`. -/
theorem progIn_of_cover {S : Instr → Prop} {b : Instr → Bool} (hb : ∀ i, b i = true → S i)
    {p : Program} (h : allInstrs (fun i => nowB i || b i) p = true) :
    ProgIn (fun i => S_pilot i ∨ S_lib7 i ∨ S i) p := by
  refine progIn_of_all (fun i hi => ?_) h
  rcases Bool.or_eq_true_iff.mp hi with hi | hi
  · rcases nowB_sound hi with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (hb i hi))

/-- The eight programs, in the census order. -/
def programs : List Program := [memcpyFn.code, memsetFn.code, xmssVerifyFn.code, keccakFFn.code,
  updateFn.code, finalizeFn.code, layerReadFn.code, wotsLeafFn.code]

/-- Instructions per program. -/
theorem instrCount :
    programs.map (countInstrs fun _ => true) = [27, 26, 214, 615, 103, 82, 182, 570] := by
  decide +kernel

/-- Instructions per program that `nowB` accepts (as `test/census/DecideCost.lean`
`lib7_count`). -/
theorem nowCount :
    programs.map (countInstrs nowB) = [12, 12, 103, 413, 67, 47, 147, 316] := by
  decide +kernel

/-- No program has a `pop` into `rsp`. -/
theorem noPopToRsp : programs.map (countInstrs popToRspB) = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end KrakenRefinement.Programs
