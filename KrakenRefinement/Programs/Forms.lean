import KrakenRefinement.Programs.Defs
import KrakenRefinement.Sim.Lib.ClassifySound
import KrakenRefinement.Sim.Lib.Lib7

/-!
# `ProgIn` scaffold for the eight programs

`nowB`: the union of the classifiers that are proved sound today, `pilotB || lib7B`
(`S_pilot ∨ S_lib7`). `progIn_of_cover`: for any further classifier `b` sound for a set `S`, a
program all of whose instructions pass `nowB || b` is in `S_pilot ∨ S_lib7 ∨ S`. C3 takes `b` to be
the union of the batches' classifiers (`aluRegB || aluImmB || …`, each with its `_sound` lemma)
and decides `allInstrs (fun i => nowB i || b i) p` per program by `decide +kernel`.

`nowCount`: how many instructions of each program `nowB` accepts (decided).

## Report only: what each batch still has to cover

`waitB1` … `waitB6` are NOT the batches' classifiers and are proved sound against nothing. They
transcribe the predicate shapes of `doc/evidence/stageC-plan.md` section 2 (batch tables B1 to
B6) so that the instructions still waiting can be counted per batch and per program
(`waitCount`), and so that `waiting_covered` checks that every instruction of the eight programs is
accepted by `nowB` or one of them. The batch totals reproduce the plan's coverage table
(B1 213, B2 190, B3 202, B4 46, B5 35, B6 16). C3 replaces them with the batches' own `<b>B`.
-/

namespace KrakenRefinement.Programs

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify

/-- The classifiers proved sound today. -/
def nowB (i : Instr) : Bool := pilotB i || lib7B i

theorem nowB_sound {i : Instr} (h : nowB i = true) : S_pilot i ∨ S_lib7 i := by
  unfold nowB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (pilotB_sound h)
  · exact .inr (lib7B_sound h)

/-- `ProgIn` from today's classifiers and any further sound classifier `b`. -/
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

/-- Instructions per program that today's classifiers accept (as `test/census/DecideCost.lean`
`lib7_count`). No `pop` into `rsp` occurs (`noPopToRsp`). -/
theorem nowCount :
    programs.map (countInstrs nowB) = [12, 12, 103, 413, 67, 47, 147, 316] := by
  decide +kernel

theorem noPopToRsp : programs.map (countInstrs popToRspB) = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-! ## Report only (not sound against anything): the batch tables of the plan -/

/-- REPORT ONLY. B1 `AluReg` (plan table): `test r64,r64`; `or/add/test r32,r32`; `mov r64,r64`;
`mov r32,r32`; `cmovcc r64,r64`; `imul r64,r64` without explicit destination. -/
def waitB1 : Instr → Bool
  | .regular _ .W64 (.test (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | .regular _ .W32 (.or (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | .regular _ .W32 (.add (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | .regular _ .W32 (.test (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | .regular _ .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | .regular _ .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | .regular _ .W64 (.cmovcc _ (.low _ .W64) (.reg (.low _ .W64))) => true
  | .regular _ .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- REPORT ONLY. B2 `AluImm` (plan table): `add/sub/and r64,imm`; `cmp rax,imm`;
`cmp/or r32,imm`; `test/and r8,imm`; `not r64`; `inc r64`; `inc r8`; `rol/shr/shl r,imm8` (any
width); `shr/shl r64,cl`; `shrd r64,r64,cl`. -/
def waitB2 : Instr → Bool
  | .regular _ .W64 (.add (.reg (.low _ .W64)) (.imm _)) => true
  | .regular _ .W64 (.sub (.reg (.low _ .W64)) (.imm _)) => true
  | .regular _ .W64 (.and (.reg (.low _ .W64)) (.imm _)) => true
  | .regular _ .W64 (.cmp (.reg (.low .rax .W64)) (.imm _)) => true
  | .regular _ .W32 (.cmp (.reg (.low _ .W32)) (.imm _)) => true
  | .regular _ .W32 (.or (.reg (.low _ .W32)) (.imm _)) => true
  | .regular _ .W8 (.test (.reg (.low _ .W8)) (.imm _)) => true
  | .regular _ .W8 (.and (.reg (.low _ .W8)) (.imm _)) => true
  | .regular _ .W64 (.not (.reg (.low _ .W64))) => true
  | .regular _ .W64 (.inc (.reg (.low _ .W64))) => true
  | .regular _ .W8 (.inc (.reg (.low _ .W8))) => true
  | .regular _ _ (.rol (.reg (.low _ _)) (.imm8 _)) => true
  | .regular _ _ (.shr (.reg (.low _ _)) (.imm8 _)) => true
  | .regular _ _ (.shl (.reg (.low _ _)) (.imm8 _)) => true
  | .regular _ .W64 (.shr (.reg (.low _ .W64)) .cl) => true
  | .regular _ .W64 (.shl (.reg (.low _ .W64)) .cl) => true
  | .regular _ .W64 (.shrd (.reg (.low _ .W64)) (.low _ .W64) .cl) => true
  | _ => false

/-- REPORT ONLY. B3 `MemAlu` (plan table): `xor [b+e],r64`; `xor r64,[b(+x*s)+e]`;
`lea r64,[b(+x*s)+e]`. -/
def waitB3 : Instr → Bool
  | .regular .W64 .W64 (.xor (.mem ⟨some (.reg _), none, _⟩) (.regOrMem (.reg (.low _ .W64)))) =>
    true
  | .regular .W64 .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 .W64 (.lea (.low _ .W64) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- REPORT ONLY. B4 `NarrowMem` (plan table): `mov m8/m16,r`; `mov [b+e],imm` (64/16/8 bit);
`movzx r32,·`; `cmp/xor m8,imm`; `lea r32,[b(+x*s)+e]`. -/
def waitB4 : Instr → Bool
  | .regular .W64 .W8 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W8)))) => true
  | .regular .W64 .W16 (.mov (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ .W16)))) => true
  | .regular .W64 .W64 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | .regular .W64 .W16 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | .regular .W64 .W8 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | .regular .W64 .W32 (.movzx (.reg (.low _ .W32)) _) => true
  | .regular .W64 .W8 (.cmp (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 .W8 (.xor (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 .W32 (.lea (.low _ .W32) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- REPORT ONLY. B5 `Control` (plan table): `jmp rel`; `call r64`; `call [rip+e]`. -/
def waitB5 : Instr → Bool
  | .regular _ _ (.jmp (.rel _)) => true
  | .regular _ .W64 (.call (.reg (.low _ .W64))) => true
  | .regular .W64 .W64 (.call (.mem ⟨some .rip, none, _⟩)) => true
  | _ => false

/-- REPORT ONLY. B6 `NopAlign` (plan table): `.nopalign a none`. -/
def waitB6 : Instr → Bool
  | .regular _ _ (.nopalign _ none) => true
  | _ => false

/-- REPORT ONLY. The six batch tables, B1 to B6. -/
def waitBs : List (Instr → Bool) := [waitB1, waitB2, waitB3, waitB4, waitB5, waitB6]

/-- REPORT ONLY. Instructions not accepted by `nowB` that each batch table accepts, per program
(rows B1..B6, columns in `programs` order). Row sums: 213, 190, 202, 46, 35, 16. -/
theorem waitCount :
    waitBs.map (fun b => programs.map (countInstrs fun i => !nowB i && b i)) =
      [[7, 6, 44, 65, 9, 7, 6, 69],
       [3, 3, 16, 111, 2, 3, 14, 38],
       [0, 0, 31, 25, 20, 20, 11, 95],
       [2, 2, 12, 0, 1, 2, 0, 27],
       [1, 1, 6, 0, 3, 3, 3, 18],
       [2, 2, 2, 1, 1, 0, 1, 7]] := by
  decide +kernel

/-- REPORT ONLY. Every instruction is accepted by `nowB` or by exactly one batch table, and no
batch table accepts an instruction `nowB` accepts. -/
theorem waiting_covered :
    programs.map (countInstrs fun i =>
      nowB i || waitBs.any (· i)) = [27, 26, 214, 615, 103, 82, 182, 570] ∧
    programs.map (countInstrs fun i =>
      !nowB i && decide (1 < (waitBs.filter (· i)).length)) = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    programs.map (countInstrs fun i => nowB i && waitBs.any (· i)) = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end KrakenRefinement.Programs
