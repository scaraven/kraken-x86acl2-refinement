import Kraken.X64.Semantics

/-!
# Boolean form classifiers (light: imports only Kraken)

One `Bool` function per form predicate of `Sim/Forms/` (the pilot) and `Sim/Lib/` (the Stage C1
library), so that membership of a concrete
program's instructions in an instruction set can be decided by kernel evaluation (`decide`),
and so that the census tool (`test/census/`) can report coverage without importing the model.
Each classifier is proved sound against its predicate in `Sim/Lib/ClassifySound.lean`.
-/

namespace KrakenRefinement.Sim.Classify

/-- `add r64, r64` (`AddRR`). -/
def addRRB : Instr → Bool
  | .regular _ .W64 (.add (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `mov r64, [b + e]` (`MovLoad`). -/
def movLoadB : Instr → Bool
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), none, _⟩))) =>
    true
  | _ => false

/-- `mov [b + e], r64` (`MovStore`). -/
def movStoreB : Instr → Bool
  | .regular .W64 .W64 (.mov (.mem ⟨some (.reg _), none, _⟩) (.regOrMem (.reg (.low _ .W64)))) =>
    true
  | _ => false

/-- `jcc cc l` (`Jcc`). -/
def jccB : Instr → Bool
  | .regular _ _ (.jcc _ _) => true
  | _ => false

/-- `call (.rel e)` (`Call`). -/
def callB : Instr → Bool
  | .regular _ _ (.call (.rel _)) => true
  | _ => false

/-- `ret` (`Ret`). -/
def retB : Instr → Bool
  | .regular _ _ .ret => true
  | _ => false

/-- `mov r64, [b + x*s + e]` (`MovLoadIdx`). -/
def movLoadIdxB : Instr → Bool
  | .regular .W64 .W64
      (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), some _, _⟩))) => true
  | _ => false

/-- `mov [b + x*s + e], r64` (`MovStoreIdx`). -/
def movStoreIdxB : Instr → Bool
  | .regular .W64 .W64
      (.mov (.mem ⟨some (.reg _), some _, _⟩) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- The Boolean mirror of `S_pilot`. -/
def pilotB (i : Instr) : Bool :=
  addRRB i || movLoadB i || movStoreB i || jccB i || callB i || retB i || movLoadIdxB i ||
    movStoreIdxB i

/-- `xor r64, r64` (`XorRR`). -/
def xorRRB : Instr → Bool
  | .regular _ .W64 (.xor (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `cmp r64, r64` (`CmpRR`). -/
def cmpRRB : Instr → Bool
  | .regular _ .W64 (.cmp (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `push r64` (`PushR`). -/
def pushRB : Instr → Bool
  | .regular _ .W64 (.push (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `mov r32, imm` (`MovRImm32`). -/
def movRImm32B : Instr → Bool
  | .regular _ .W32 (.mov (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_lib` (the Stage C1 library's representative forms). -/
def libB (i : Instr) : Bool := xorRRB i || cmpRRB i || pushRB i || movRImm32B i

/-- `PopToRsp`, decided. -/
def popToRspB : Instr → Bool
  | .regular _ _ (.pop (.reg r)) => decide (r.base = .rsp)
  | _ => false

/-- Every instruction of `p` passes `f` and is not a `pop` into `rsp`. -/
def allInstrs (f : Instr → Bool) (p : Program) : Bool :=
  p.all fun d => match d with
    | .instr i => f i && !popToRspB i
    | _ => true

/-- The number of `.instr` directives of `p` that pass `f` (for measurements). -/
def countInstrs (f : Instr → Bool) (p : Program) : Nat :=
  p.countP fun d => match d with
    | .instr i => f i
    | _ => false

/-! ## Stage C1 pass 2: the forms of `S_lib2` -/

/-- `pop r64` (`PopR`). -/
def popRB : Instr → Bool
  | .regular _ .W64 (.pop (.reg (.low _ .W64))) => true
  | _ => false

/-- `cmp r64, imm` with `r ≠ rax` (`CmpRImm`). -/
def cmpRImmB : Instr → Bool
  | .regular _ .W64 (.cmp (.reg (.low r .W64)) (.imm _)) => decide (r ≠ .rax)
  | _ => false

/-- `lea r64, [rip + e]` (`LeaRip`). -/
def leaRipB : Instr → Bool
  | .regular .W64 .W64 (.lea (.low _ .W64) ⟨some .rip, none, _⟩) => true
  | _ => false

/-- `mov r64, [rip + e]` (`MovLoadRip`). -/
def movLoadRipB : Instr → Bool
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some .rip, none, _⟩))) => true
  | _ => false

/-- `mov r64, imm` (`MovRImm64`). -/
def movRImm64B : Instr → Bool
  | .regular _ .W64 (.mov (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_lib2`. -/
def lib2B (i : Instr) : Bool :=
  libB i || popRB i || cmpRImmB i || leaRipB i || movLoadRipB i || movRImm64B i

/-! ## Stage C1 pass 3: the forms of `S_lib3` -/

/-- `xor r32, r32` (`XorRR32`). -/
def xorRR32B : Instr → Bool
  | .regular _ .W32 (.xor (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- The Boolean mirror of `S_lib3`. -/
def lib3B (i : Instr) : Bool := lib2B i || xorRR32B i

/-! ## Stage C1 pass 4: the forms of `S_lib4` -/

/-- `setcc r8` on a low-byte register (`SetccR`). -/
def setccRB : Instr → Bool
  | .regular _ .W8 (.setcc _ (.reg (.low _ .W8))) => true
  | _ => false

/-- The Boolean mirror of `S_lib4`. -/
def lib4B (i : Instr) : Bool := lib3B i || setccRB i

/-! ## Stage C1 pass 5: the forms of `S_lib5` -/

/-- `mov r32, [b + e]` (`MovLoad32`). -/
def movLoad32B : Instr → Bool
  | .regular .W64 .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.mem ⟨some (.reg _), none, _⟩))) =>
    true
  | _ => false

/-- The Boolean mirror of `S_lib5`. -/
def lib5B (i : Instr) : Bool := lib4B i || movLoad32B i

/-! ## Stage C1 pass 5: the forms of `S_lib6` -/

/-- `mov [b + e], r32` (`MovStore32`). -/
def movStore32B : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem ⟨some (.reg _), none, _⟩) (.regOrMem (.reg (.low _ .W32)))) =>
    true
  | _ => false

/-- The Boolean mirror of `S_lib6`. -/
def lib6B (i : Instr) : Bool := lib5B i || movStore32B i

/-! ## Stage C1 round 1: the forms of `S_lib7` -/

/-- `and r64, r64` (`AndRR`). -/
def andRRB : Instr → Bool
  | .regular _ .W64 (.and (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `or r64, r64` (`OrRR`). -/
def orRRB : Instr → Bool
  | .regular _ .W64 (.or (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `sub r64, r64` (`SubRR`). -/
def subRRB : Instr → Bool
  | .regular _ .W64 (.sub (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- The Boolean mirror of `S_lib7`. -/
def lib7B (i : Instr) : Bool := lib6B i || andRRB i || orRRB i || subRRB i

end KrakenRefinement.Sim.Classify
