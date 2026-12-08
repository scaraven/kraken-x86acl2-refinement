import KrakenRefinement.Ext.Lift.Step1
import KrakenRefinement.Lift.Check

/-!
# Deciding `StackDisciplineX` on a concrete program

`stackCheckX p` is a Boolean reading of `StackDisciplineX p` (`Ext/Lift/Step1.lean`), evaluated
by `decide +kernel`; `stackDisciplineX_of_check` is its soundness. It is `stackCheck`
(`Lift/Check.lean`) over `rspKindX`, with the indirect-`jmp` clause checked like the `sub` clause.

`stackCheckX_witness` (`doc/design/EXTEND-ABC.md` §2.3 (6)) is the program
`push rbx; mul rbx; rep movsb; pop rbx; jmp *%rax`, which `stackCheckX` accepts and `stackCheck`
rejects. The guards below it pin the rejections: a jump-table `jmp` after a non-establishing
instruction, the `add $n, %rsp; jmp *%rax` tail call, an indirect `jmp` at directive 0 or after a
label, a `keep` instruction between the establishing one and the `jmp`, and the `other` forms that
stay `other` (`mulx` and `rcl`/`rcr` into `rsp`, a non-`avxKeep` AVX operation). The accepting
guards pin each new `keep` arm and the indirect `jmp` through memory.
-/

namespace KrakenRefinement.Ext.Lift

open KrakenRefinement.Lift

/-- The obligations of `StackDisciplineX` for instruction `i` at directive `k`. -/
def instrOkX (p : Program) (k : Nat) (i : Instr) : Bool :=
  match rspKindX i with
  | .old .other => false
  | .old (.subRsp n) => decide (n.toBitVec.toNat ≤ 2 ^ 12) &&
      (match k with
       | 0 => false
       | k' + 1 => instrAt p k' establishesB)
  | .old (.addRsp _) => instrAt p (k + 1) fun i' => establishesB i' || rspKind i' == .ret
  | .old (.branch l) | .old (.jmp l) => p.any fun d => decide (d = (.label l : Directive))
  | .jmpInd =>
      match k with
      | 0 => false
      | k' + 1 => instrAt p k' establishesB
  | _ => true

/-- `StackDisciplineX`, as a Boolean. -/
def stackCheckX (p : Program) : Bool :=
  (List.range p.length).all fun k =>
    match p[k]? with
    | some (.instr i) => instrOkX p k i
    | _ => true

/-- Soundness of the checker. -/
theorem stackDisciplineX_of_check {p : Program} (h : stackCheckX p = true) :
    StackDisciplineX p := by
  intro k i hk
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  have hok : instrOkX p k i = true := by
    have := List.all_eq_true.mp h k (List.mem_range.mpr hlt)
    simpa [hk] using this
  unfold instrOkX at hok
  have nolab : ∀ {κ : RspKindX}, (∀ l, κ ≠ .old (.branch l)) → (∀ l, κ ≠ .old (.jmp l)) →
      ∀ l, (κ = .old (.branch l) ∨ κ = .old (.jmp l)) →
        ∃ j : Nat, p[j]? = some (.label l : Directive) :=
    fun h1 h2 l hl => hl.elim (fun e => absurd e (h1 l)) (fun e => absurd e (h2 l))
  generalize hκ : rspKindX i = κ at hok
  cases κ with
  | jmpInd =>
    refine ⟨nofun, nofun, nofun, nolab nofun nofun, fun _ => ?_⟩
    cases k with
    | zero => exact absurd hok (by simp)
    | succ k' =>
      obtain ⟨i', hi', he⟩ := instrAt_spec hok
      exact ⟨k', i', rfl, hi', establishes_of_B he⟩
  | old κ =>
  cases κ with
  | other => exact absurd hok (by simp)
  | subRsp n =>
    refine ⟨nofun, fun n' hn => ?_, nofun, nolab nofun nofun, nofun⟩
    cases hn
    obtain ⟨hb, hk'⟩ := Bool.and_eq_true_iff.mp hok
    refine ⟨of_decide_eq_true hb, ?_⟩
    cases k with
    | zero => exact absurd hk' (by simp)
    | succ k' =>
      obtain ⟨i', hi', he⟩ := instrAt_spec hk'
      exact ⟨k', i', rfl, hi', establishes_of_B he⟩
  | addRsp n =>
    refine ⟨nofun, nofun, fun n' hn => ?_, nolab nofun nofun, nofun⟩
    obtain ⟨i', hi', hf⟩ := instrAt_spec hok
    refine ⟨i', hi', ?_⟩
    rcases Bool.or_eq_true_iff.mp hf with h | h
    · exact Or.inl (establishes_of_B h)
    · exact Or.inr (by simpa using h)
  | branch l =>
    refine ⟨nofun, nofun, nofun, fun l' hl => ?_, nofun⟩
    rcases hl with hl | hl <;> cases hl
    exact label_of_contains hok
  | jmp l =>
    refine ⟨nofun, nofun, nofun, fun l' hl => ?_, nofun⟩
    rcases hl with hl | hl <;> cases hl
    exact label_of_contains hok
  | keep | push | pop | call | ret | access =>
    exact ⟨nofun, nofun, nofun, nolab nofun nofun, nofun⟩

/-! ## Witness and guards -/

section Guards
open Kraken

private def pushRbx : Directive := .instr (.regular .W64 .W64 (.push (.reg (.low .rbx .W64))))
private def popRbx : Directive := .instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))
private def mulRbx : Directive := .instr (.regular .W64 .W64 (.mul (.reg (.low .rbx .W64))))
private def repMovsb : Directive := .instr (.regular .W64 .W8 (.movs true))
private def jmpRax : Directive := .instr (.regular .W64 .W64 (.jmp (.reg (.low .rax .W64))))
private def retI : Directive := .instr (.regular .W64 .W64 .ret)

/-- The program of EXTEND-ABC §2.3 (6): `push %rbx; mul %rbx; rep movsb; pop %rbx; jmp *%rax`. -/
def witnessProg : Program := [pushRbx, mulRbx, repMovsb, popRbx, jmpRax]

/-- `stackCheckX` accepts the witness program, so it satisfies `StackDisciplineX`. -/
theorem stackCheckX_witness : stackCheckX witnessProg = true := by decide +kernel

/-- The old checker rejects the same program: it is outside the old discipline. -/
theorem stackCheck_witness_false : stackCheck witnessProg = false := by decide +kernel

/-- The witness program satisfies `StackDisciplineX`. -/
theorem stackDisciplineX_witness : StackDisciplineX witnessProg :=
  stackDisciplineX_of_check stackCheckX_witness

/-- The ret-shaped program of §2.3 (6): `mul %rbx; ret`. -/
theorem stackCheckX_mulRet : stackCheckX [mulRbx, retI] = true := by decide +kernel

/-- The old checker rejects `mul %rbx; ret`. -/
theorem stackCheck_mulRet_false : stackCheck [mulRbx, retI] = false := by decide +kernel

private def movRaxRbx : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.reg (.low .rbx .W64))))
private def addRsp8 : Directive :=
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))))
private def mulxRsp : Directive :=
  .instr (.regular .W64 .W64 (.mulx (.low .rsp .W64) (.low .rax .W64) (.reg (.low .rbx .W64))))
private def rclRsp : Directive :=
  .instr (.regular .W64 .W64 (.rcl (.reg (.low .rsp .W64)) .cl))
private def addps : Directive :=
  .instr (.avx .W64 .W128 (.addps (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))
private def movupsI : Directive :=
  .instr (.avx .W64 .W128 (.movups (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))
private def jmpRaxW32 : Directive := .instr (.regular .W64 .W32 (.jmp (.reg (.low .rax .W64))))

-- Jump table: the `jmp` follows a non-establishing instruction.
example : stackCheckX [movRaxRbx, jmpRax] = false := by decide +kernel
-- Tail call releasing the frame without a pop.
example : stackCheckX [pushRbx, addRsp8, jmpRax] = false := by decide +kernel
-- An indirect `jmp` first, or after a label.
example : stackCheckX [jmpRax] = false := by decide +kernel
example : stackCheckX [pushRbx, .label "x", jmpRax] = false := by decide +kernel
-- An indirect `jmp` at operand size 32 is not classified.
example : stackCheckX [pushRbx, jmpRaxW32] = false := by decide +kernel
-- Forms that stay `other`.
example : stackCheckX [mulxRsp, retI] = false := by decide +kernel
example : stackCheckX [rclRsp, retI] = false := by decide +kernel
example : stackCheckX [addps, retI] = false := by decide +kernel
example : stackCheckX [movupsI, retI] = true := by decide +kernel

private def jmpMemRax : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 0⟩)))
private def imul1Bl : Directive := .instr (.regular .W64 .W8 (.imul1 (.reg (.low .rbx .W8))))
private def mulxOk : Directive :=
  .instr (.regular .W64 .W64 (.mulx (.low .rdx .W64) (.low .rax .W64) (.reg (.low .rbx .W64))))
private def mulxLoRsp : Directive :=
  .instr (.regular .W64 .W32 (.mulx (.low .rax .W32) (.low .rsp .W32) (.reg (.low .rbx .W32))))
private def rclRbx : Directive := .instr (.regular .W64 .W64 (.rcl (.reg (.low .rbx .W64)) .cl))
private def rcrRbx : Directive := .instr (.regular .W64 .W64 (.rcr (.reg (.low .rbx .W64)) .cl))
private def rcrRsp : Directive := .instr (.regular .W64 .W64 (.rcr (.reg (.low .rsp .W64)) .cl))
private def repStosb : Directive := .instr (.regular .W64 .W8 (.stos true))
private def stosq : Directive := .instr (.regular .W64 .W64 (.stos false))
private def movsAw32 : Directive := .instr (.regular .W32 .W64 (.movs true))
private def vzu : Directive := .instr (.avx .W64 .W256 .vzeroupper)
private def subRsp8 : Directive :=
  .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 8))))

-- Each new `keep` arm, accepted before a `ret`.
example : stackCheckX [imul1Bl, retI] = true := by decide +kernel
example : stackCheckX [mulxOk, retI] = true := by decide +kernel
example : stackCheckX [rclRbx, rcrRbx, retI] = true := by decide +kernel
example : stackCheckX [repStosb, stosq, movsAw32, retI] = true := by decide +kernel
example : stackCheckX [vzu, retI] = true := by decide +kernel
-- `mulx` with `lo` into `rsp`, and `rcr` into `rsp`, stay `other`.
example : stackCheckX [mulxLoRsp, retI] = false := by decide +kernel
example : stackCheckX [rcrRsp, retI] = false := by decide +kernel
-- An indirect `jmp` through memory right after a `pop` is accepted, as is one after `jmp`.
example : stackCheckX [pushRbx, popRbx, jmpMemRax] = true := by decide +kernel
example : stackCheckX [popRbx, jmpRax, retI] = true := by decide +kernel
-- A `keep` instruction between the establishing one and the `jmp` is rejected, as are a `jmp`
-- right after an indirect `jmp` and a `sub` after one.
example : stackCheckX [popRbx, mulRbx, jmpRax] = false := by decide +kernel
example : stackCheckX [popRbx, jmpRax, jmpRax] = false := by decide +kernel
example : stackCheckX [popRbx, jmpRax, subRsp8, retI] = false := by decide +kernel
-- The classes `rspKindX` gives, one per new arm.
example : rspKindX (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 0⟩))) =
    .jmpInd := by decide +kernel
example : rspKindX (.regular .W64 .W8 (.imul1 (.reg (.low .rbx .W8)))) = .old .keep := by
  decide +kernel
example : rspKindX (.regular .W64 .W32
    (.mulx (.low .rax .W32) (.low .rsp .W32) (.reg (.low .rbx .W32)))) = .old .other := by
  decide +kernel
example : rspKindX (.regular .W64 .W8 (.stos true)) = .old .keep := by decide +kernel
example : rspKindX (.avx .W64 .W256 .vzeroupper) = .old .keep := by decide +kernel

end Guards

end KrakenRefinement.Ext.Lift
