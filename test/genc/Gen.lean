import Lean.Data.Json
import KrakenRefinement.Encoder.Hints
import KrakenRefinement.Encoder.Vex
import Kraken.X64.PrintATT
import Kraken.X64.Parser

/-!
# Gate G-enc: generated Kraken instructions, printed, assembled, compared with `Enc.encode`

`genc gen SEED N OUT` writes `OUT/cases.json`: N cases (a fixed list of directed cases, then
seeded random ones). Each case is one Kraken `Instr`, built directly as an AST (not by the
parser), with
* `att`: Kraken's AT&T printer (`Kraken.X64.ATT.instr`), `intel`: Kraken's Intel printer;
* `ref`: a reference AT&T text with the same meaning, or null: Kraken's AT&T printer applied to
  a rewritten AST (see `refInstr`), `.nops n` for `nop n`;
* `roundtrip`: whether `parse (att) = [.instr i]` (the instruction is in the parser's image);
* `features`: shapes that are known printer hazards (#290, #291, ...).

`genc check SEED N OUT` regenerates the same cases, reads the assembled bytes that `drive.py`
wrote to `OUT/res_<assembler>_<printer>.json`, and compares them with `Enc.encode` at the same
address with the same label values. It writes the classification to stdout.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement.Enc

/-! ## Deterministic PRNG (xorshift64*) -/

abbrev G := StateM UInt64

def next : G UInt64 := do
  let x ← get
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  set x
  pure (x * 0x2545F4914F6CDD1D)

def rand (n : Nat) : G Nat := do pure ((← next).toNat % max n 1)
def chance (p : Nat) : G Bool := do pure ((← rand 100) < p)
def pick {α} [Inhabited α] (xs : List α) : G α := do pure xs[← rand xs.length]!

/-! ## Operands -/

instance : Inhabited Reg64 := ⟨.rax⟩
instance : Inhabited Width := ⟨.W64⟩
instance : Inhabited (Reg .W8) := ⟨.ah⟩
instance : Inhabited CondCode := ⟨.z⟩
instance : Inhabited Instr := ⟨.regular .W64 .W64 .ret⟩
instance : Inhabited ConstExpr := ⟨.int64 0⟩

def regs64 : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def genReg : (w : Width) → G (Reg w)
  | .W8 => do if ← chance 10 then pick [.ah, .bh, .ch, .dh] else pure (.low (← pick regs64) .W8)
  | w => do pure (.low (← pick regs64) w)

def interesting : List Int :=
  [0, 1, -1, 2, 3, 5, 7, 8, 16, 31, 32, 63, 64, 100, 127, -128, 128, -129, 255, 256, -256, 4096,
   32767, -32768, 32768, 65535, 65536, 2 ^ 31 - 1, -2 ^ 31, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, -2 ^ 32,
   2 ^ 63 - 1, -2 ^ 63, 0x12345678, -0x12345678, 0x123456789abcdef, 0xfffffff0, -16]

def i64 (v : Int) : ConstExpr := .int64 (Int64.ofInt v)

def genInt : G Int := do
  match ← rand 5 with
  | 0 | 1 => pick interesting
  | 2 => pure (((← rand 256) : Int) - 128)
  | 3 => pure (((← rand (2 ^ 32)) : Int) - 2 ^ 31)
  | _ => pure (Int64.ofNat (← rand (2 ^ 64))).toInt

/-- Labels of case `n`: `b` before the instruction, `f` after it (same section). -/
def lb (n : Nat) : String := s!"c{n}_b"
def lf (n : Nat) : String := s!"c{n}_f"
def farL : String := "farL"

/-- Coefficient of labels (and `.`) in `e`: an assembler can only resolve an expression in
which it is 0 (a number) or 1 (one relocatable address plus a number). -/
def coef : ConstExpr → Int
  | .label _ | .gotSlot _ => 1
  | .before_current_instruction | .after_current_instruction => 1
  | .add a b => coef a + coef b
  | .sub a b => coef a - coef b
  | _ => 0

/-- Make the label coefficient `t` by subtracting/adding `c_b`. -/
def fixCoef (n : Nat) (t : Int) (e : ConstExpr) : ConstExpr :=
  let c := coef e
  if c > t then (List.replicate (c - t).toNat ()).foldl (fun acc _ => .sub acc (.label (lb n))) e
  else if c < t then (List.replicate (t - c).toNat ()).foldl (fun acc _ => .add acc (.label (lb n))) e
  else e

def genLeaf (n : Nat) : G ConstExpr := do
  match ← rand 7 with
  | 0 | 1 => pure (i64 (((← rand 64) : Int) - 32))
  | 2 => pure (i64 (← genInt))
  | 3 => pure (.label (lb n))
  | 4 => pure (.label (lf n))
  | 5 => pure .before_current_instruction
  | _ => pure .after_current_instruction

/-- A random `ConstExpr` tree, nested on both sides (outside the parser's image). -/
def genTree (n : Nat) : Nat → G ConstExpr
  | 0 => genLeaf n
  | d + 1 => do
    if ← chance 30 then genLeaf n else
    let a ← genTree n d
    let b ← genTree n d
    pure (if ← chance 50 then .add a b else .sub a b)

/-- A random tree whose label coefficient is one of `ts`. -/
def weirdConst (n : Nat) (ts : List Int := [0, 1]) : G ConstExpr := do
  pure (fixCoef n (← pick ts) (← genTree n 3))

/-- An immediate. -/
def genImm (n : Nat) (weird : Bool) : G ConstExpr := do
  if weird then weirdConst n else
  match ← rand 10 with
  | 0 => pure (.label farL)
  | 1 => pure (.add (.label farL) (i64 (((← rand 64) : Int) - 32)))
  | 2 => pure (.sub (.label (lf n)) (.label (lb n)))
  | _ => pure (i64 (← genInt))

/-- A displacement from a base/index register or an absolute address. -/
def genDisp (n : Nat) (weird : Bool) : G ConstExpr := do
  if weird then weirdConst n else
  match ← rand 10 with
  | 0 => pure (.label farL)
  | 1 => pure (.add (.label farL) (i64 (((← rand 64) : Int) - 32)))
  | 2 | 3 | 4 => pure (i64 (((← rand 256) : Int) - 128))
  | 5 => pure (i64 0)
  | _ => pure (i64 (← genInt))

/-- A rip-relative displacement: the parser's `label - after_current_instruction` shape, or a
number. -/
def genRipDisp (n : Nat) (weird : Bool) : G ConstExpr := do
  if weird then weirdConst n [0, 0, 0, -1] else
  match ← rand 6 with
  | 0 => pure (.sub (.label farL) .after_current_instruction)
  | 1 => pure (.sub (.label (lf n)) .after_current_instruction)
  | 2 => pure (.sub (.label (lb n)) .after_current_instruction)
  | 3 => pure (.sub (.add (.label farL) (i64 (((← rand 64) : Int) - 32))) .after_current_instruction)
  | 4 => pure (.sub (.gotSlot "ext") .after_current_instruction)
  | _ => pure (i64 (((← rand 512) : Int) - 256))

def genScale : G Width := pick [.W8, .W16, .W32, .W64]

def genMem (n : Nat) (weird : Bool) : G AddrExpr := do
  match ← rand 10 with
  | 0 | 1 => pure ⟨some .rip, none, ← genRipDisp n weird⟩
  | 2 => pure ⟨none, none, ← genDisp n weird⟩
  | 3 => pure ⟨none, some ⟨← pick regs64, ← genScale⟩, ← genDisp n weird⟩
  | 4 | 5 | 6 => pure ⟨some (.reg (← pick regs64)), some ⟨← pick regs64, ← genScale⟩, ← genDisp n weird⟩
  | _ => pure ⟨some (.reg (← pick regs64)), none, ← genDisp n weird⟩

def genRM (n : Nat) (weird : Bool) (w : Width) : G (RegOrMem w) := do
  if ← chance 55 then pure (.reg (← genReg w)) else pure (.mem (← genMem n weird))

def genOperand (n : Nat) (weird : Bool) (w : Width) : G (Operand w) := do
  match ← rand 3 with
  | 0 => pure (.reg (← genReg w))
  | 1 => pure (.mem (← genMem n weird))
  | _ => pure (.imm (← genImm n weird))

def genCount (n : Nat) (weird : Bool) : G ShiftCountExpr := do
  if ← chance 25 then pure .cl else
  if weird then pure (.imm8 (← weirdConst n)) else
  pure (.imm8 (i64 (← pick [1, 1, 1, 0, 2, 3, 4, 7, 8, 13, 31, 32, 63, 64, 255, -1, 256])))

def genTarget (n : Nat) (weird : Bool) : G RelRegOrMem := do
  match ← rand 6 with
  | 0 => pure (.reg (.low (← pick regs64) .W64))
  | 1 => pure (.mem (← genMem n weird))
  | _ =>
    if weird then pure (.rel (← weirdConst n [0, -1])) else
    pure (.rel (.sub (.label (← pick [lb n, lf n, farL])) .after_current_instruction))

def ccs : List CondCode := [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

def widths : List Width := [.W8, .W16, .W32, .W64, .W64, .W32]

/-- A random operation of width `w` (some forms invalid on purpose: both sides must reject). -/
def genOp (n : Nat) (weird : Bool) (w : Width) : G (Operation w) := do
  let rm := genRM n weird w
  let op := genOperand n weird w
  let reg := genReg w
  let cnt := genCount n weird
  match ← rand 42 with
  | 0 | 1 | 2 => pure (.mov (← rm) (← op))
  | 3 => do
    let w' ← pick [.W8, .W16, .W32]
    pure (@Operation.movsx w w' (← rm) (← genRM n weird w'))
  | 4 => do
    let w' ← pick [.W8, .W16, .W32]
    pure (@Operation.movzx w w' (← rm) (← genRM n weird w'))
  | 5 => pure (.push (← op))
  | 6 => pure (.pop (← rm))
  | 7 => pure (.setcc (← pick ccs) (← rm))
  | 8 => pure (.cmovcc (← pick ccs) (← reg) (← rm))
  | 9 => pure (.movs (← chance 50))
  | 10 => pure (.stos (← chance 50))
  | 11 => pure (.lea (← reg) (← genMem n weird))
  | 12 | 13 => pure (.add (← rm) (← op))
  | 14 => pure (.adc (← rm) (← op))
  | 15 => pure (.adcx (← reg) (← rm))
  | 16 => pure (.adox (← reg) (← rm))
  | 17 => pure (.inc (← rm))
  | 18 => pure (.dec (← rm))
  | 19 => pure (.neg (← rm))
  | 20 | 21 => pure (.sub (← rm) (← op))
  | 22 => pure (.sbb (← rm) (← op))
  | 23 | 24 => pure (.cmp (← rm) (← op))
  | 25 => pure (.mul (← rm))
  | 26 => pure (.imul1 (← rm))
  | 27 => pure (.imul none (.reg (← reg)) (← op))
  | 28 => pure (.imul (some (.reg (← reg))) (← rm) (.imm (← genImm n weird)))
  | 29 | 30 => pure (.test (← rm) (← op))
  | 31 | 32 => pure (.and (← rm) (← op))
  | 33 => pure (.not (← rm))
  | 34 => pure (.or (← rm) (← op))
  | 35 | 36 => pure (.xor (← rm) (← op))
  | 37 => do
    let d ← rm
    let c ← cnt
    match ← rand 7 with
    | 0 => pure (.shl d c) | 1 => pure (.shr d c) | 2 => pure (.sar d c) | 3 => pure (.rol d c)
    | 4 => pure (.ror d c) | 5 => pure (.rcl d c) | _ => pure (.rcr d c)
  | 38 => pure (.shld (← rm) (← reg) (← cnt))
  | 39 => pure (.shrd (← rm) (← reg) (← cnt))
  | 40 => pure (.bswap (← reg))
  | 41 => do
    let e ← if weird then weirdConst n else pure (i64 (← pick [0, 1, 7, 31, 63, 200, 255]))
    let r1 ← reg
    let r2 ← reg
    let off : BitOffset w := if ← chance 50 then .reg r1 else .imm e
    pure (if ← chance 50 then .bt r2 off else .bts r2 off)
  | _ => pure (.not (← rm))

/-- Width-less operations; the parser gives them width 64. -/
def genCtl (n : Nat) (weird : Bool) : G (Operation .W64) := do
  match ← rand 9 with
  | 0 => pure (if ← chance 50 then .cld else .std)
  | 1 | 2 => pure (.jcc (← pick ccs) (← pick [lb n, lf n, farL]))
  | 3 => pure (.jmp (← genTarget n weird))
  | 4 => pure (.call (← genTarget n weird))
  | 5 => pure .ret
  | 6 => pure (.nop (← pick [1, 2, 3, 5, 8, 9, 10, 11, 12, 15, 21, 33, 40, 0]))
  | _ => pure (.nopalign (← pick [2, 4, 8, 16, 16, 32, 64, 3])
      (← pick [none, none, some 0x90, some 0, some 0xcc, some 300]))

/-- A random instruction for case `n`. -/
def genInstr (n : Nat) : G Instr := do
  let weird ← chance 30
  let aw ← if ← chance 8 then pure Width.W32 else pure Width.W64
  if ← chance 20 then return .regular aw .W64 (← genCtl n weird)
  let w ← pick widths
  pure (.regular aw w (← genOp n weird w))

/-! ## Directed cases: the known printer hazards, once each -/

def directed (n : Nat) : List Instr :=
  let a := Instr.regular .W64
  let rax : Reg .W64 := .rax
  [ -- #290: `after_current_instruction` printed as `.`
    a .W64 (.mov (.reg rax) (.imm .after_current_instruction)),
    a .W64 (.lea rax ⟨some (.reg .rbx), none, .sub .after_current_instruction (.label (lb n))⟩),
    a .W64 (.add (.reg rax) (.imm (.sub (.label (lf n)) .after_current_instruction))),
    -- `before_current_instruction` is `.`: printed correctly
    a .W64 (.mov (.reg rax) (.imm (.sub (.label (lf n)) .before_current_instruction))),
    -- #291: nested right operand without parentheses
    a .W64 (.mov (.reg rax) (.imm (.sub (i64 10) (.sub (i64 3) (i64 1))))),
    a .W64 (.mov (.reg rax) (.imm (.sub (.label (lf n)) (.add (.label (lb n)) (i64 4))))),
    a .W64 (.mov (.reg rax) (.mem ⟨some (.reg .rsp), none, .sub (i64 64) (.sub (i64 16) (i64 8))⟩)),
    -- §5.5: AT&T `nop n`
    a .W64 (.nop 5), a .W64 (.nop 1), a .W64 (.nop 13),
    -- rip with `int - after` (outside the parser's image)
    a .W64 (.mov (.reg rax) (.mem ⟨some .rip, none, .sub (i64 0x1000) .after_current_instruction⟩)),
    -- rip with a bare label (outside the parser's image)
    a .W64 (.mov (.reg rax) (.mem ⟨some .rip, none, .label (lf n)⟩)),
    -- relative branch to a bare number (outside the parser's image)
    a .W64 (.jmp (.rel (i64 5))),
    -- GOT slot outside the `@GOTPCREL` shape
    a .W64 (.mov (.reg rax) (.imm (.gotSlot "ext"))),
    -- parser-image controls
    a .W64 (.call (.mem ⟨some .rip, none, .sub (.gotSlot "ext") .after_current_instruction⟩)),
    a .W64 (.mov (.reg rax) (.mem ⟨some .rip, none, .sub (.label farL) .after_current_instruction⟩)),
    a .W64 (.nopalign 16 none), a .W64 (.nopalign 16 (some 0x90)), a .W64 (.nopalign 16 (some 0)),
    a .W32 (.and (.reg .eax) (.imm (i64 0xfffffff0))),
    a .W64 (.mov (.reg rax) (.imm (i64 0x123456789abcdef))) ]

/-! ## The reference printing -/

/-- Signed leaves of `e`. -/
def terms : ConstExpr → Bool → List (Bool × ConstExpr)
  | .add x y, s => terms x s ++ terms y s
  | .sub x y, s => terms x s ++ terms y (!s)
  | e, s => [(s, e)]

def isFar : ConstExpr → Bool
  | .label l => l == farL
  | _ => false

def isNum : ConstExpr → Bool
  | .int64 _ => true
  | _ => false

/-- Interleave positive and negative terms: `p₁ - q₁ + p₂ - q₂ ...`, then the rest. -/
def interleave : List ConstExpr → List ConstExpr → List (Bool × ConstExpr)
  | p :: ps, q :: qs => (true, p) :: (false, q) :: interleave ps qs
  | ps, qs => ps.map ((true, ·)) ++ qs.map ((false, ·))

/-- A left-nested chain with the same value (Int64 arithmetic is a commutative ring), which
the AT&T printer prints correctly without parentheses. Terms are ordered so that every prefix
is something an assembler can evaluate: numbers first, then same-section labels paired as
differences, then the far label. -/
def chain (e : ConstExpr) : ConstExpr :=
  let ts := terms e true
  let nums := ts.filter (isNum ·.2)
  let pos := (ts.filter fun (s, x) => s && !isNum x && !isFar x).map (·.2)
  let neg := (ts.filter fun (s, x) => !s && !isNum x && !isFar x).map (·.2)
  let far := ts.filter fun (_, x) => isFar x
  match nums ++ interleave pos neg ++ far with
  | [] => .int64 0
  | (s, x) :: rest =>
    rest.foldl (fun acc (s, y) => if s then .add acc y else .sub acc y)
      (if s then x else .sub (.int64 0) x)

/-- `before`/`after` as the case's start/end labels. -/
def subst (n : Nat) : ConstExpr → ConstExpr
  | .before_current_instruction => .label s!"c{n}_s"
  | .after_current_instruction => .label s!"c{n}_e"
  | .add x y => .add (subst n x) (subst n y)
  | .sub x y => .sub (subst n x) (subst n y)
  | e => e

/-- Whether a constant mentions a GOT slot. Defined here because upstream Kraken (unlike the
fork's `ConstExpr.hasSlot`) has no such function; same clauses as the fork's. -/
def hasSlot : ConstExpr → Bool
  | .gotSlot _ => true
  | .add a b | .sub a b => hasSlot a || hasSlot b
  | .label _ | .int64 _ | .before_current_instruction | .after_current_instruction => false

/-- Reference form of a constant: `none` if it holds a GOT slot (no assembler spelling). -/
def refC (n : Nat) (e : ConstExpr) : Option ConstExpr :=
  if hasSlot e then none else some (chain (subst n e))

/-- An immediate or displacement must be a number or one relocatable address. -/
def refV (n : Nat) (e : ConstExpr) : Option ConstExpr :=
  if coef e != 0 && coef e != 1 then none else refC n e

def refAddr (n : Nat) (a : AddrExpr) : Option AddrExpr :=
  match a.base, a.disp with
  | some .rip, .sub (.gotSlot l) .after_current_instruction =>
    if a.idx.isNone then some a else none
  | some .rip, .int64 _ => some a
  | some .rip, .sub x .after_current_instruction =>
    if hasSlot x || coef x != 1 || subst n x != x then refRip n a else
    some { a with disp := .sub (chain x) .after_current_instruction }
  | some .rip, _ => refRip n a
  | _, d => do some { a with disp := ← refV n d }
where
  refRip (n : Nat) (a : AddrExpr) : Option AddrExpr := do
    let d := a.disp
    -- Kraken's address is `after + d`. `X(%rip)` means address X when X is relocatable, so
    -- print X = `c_e + d`; that needs `d` to be a number (label coefficient 0). Otherwise the
    -- address is absolute or not an address, and AT&T has no rip-relative spelling for it.
    if coef d != 0 || hasSlot d then none
    some { a with disp := .sub (chain (.add (.label s!"c{n}_e") (subst n d))) .after_current_instruction }

def refRM {w} (n : Nat) : RegOrMem w → Option (RegOrMem w)
  | .reg r => some (.reg r)
  | .mem a => (refAddr n a).map .mem

def refOp {w} (n : Nat) : Operand w → Option (Operand w)
  | .regOrMem x => (refRM n x).map .regOrMem
  | .imm e => (refV n e).map .imm

def refCnt (n : Nat) : ShiftCountExpr → Option ShiftCountExpr
  | .cl => some .cl
  | .imm8 e => (refV n e).map .imm8

def refTarget (n : Nat) : RelRegOrMem → Option RelRegOrMem
  | .rel (.sub x .after_current_instruction) =>
    if !(hasSlot x) && subst n x == x && (coef x == 0 || coef x == 1) then
      some (.rel (.sub (chain x) .after_current_instruction))
    else refRel n (.sub x .after_current_instruction)
  | .rel e => refRel n e
  | .reg r => some (.reg r)
  | .mem a => (refAddr n a).map .mem
where
  /-- target = after + e: `c_e + e - after` prints as `c_e+e` (absolute or relocatable). -/
  refRel (n : Nat) (e : ConstExpr) : Option RelRegOrMem :=
    if (coef e != 0 && coef e != -1) || hasSlot e then none else
    some (.rel (.sub (chain (.add (.label s!"c{n}_e") (subst n e))) .after_current_instruction))

/-- The same operation, with every constant rewritten so that Kraken's AT&T printer prints it
with its Kraken meaning. -/
def refOperation {w} (n : Nat) : Operation w → Option (Operation w)
  | .mov d x => return .mov (← refRM n d) (← refOp n x)
  | .movsx d x => return .movsx (← refRM n d) (← refRM n x)
  | .movzx d x => return .movzx (← refRM n d) (← refRM n x)
  | .push x => return .push (← refOp n x)
  | .pop d => return .pop (← refRM n d)
  | .setcc c d => return .setcc c (← refRM n d)
  | .cmovcc c d x => return .cmovcc c d (← refRM n x)
  | .lea d a => return .lea d (← refAddr n a)
  | .add d x => return .add (← refRM n d) (← refOp n x)
  | .adc d x => return .adc (← refRM n d) (← refOp n x)
  | .adcx d x => return .adcx d (← refRM n x)
  | .adox d x => return .adox d (← refRM n x)
  | .inc d => return .inc (← refRM n d)
  | .dec d => return .dec (← refRM n d)
  | .neg d => return .neg (← refRM n d)
  | .sub d x => return .sub (← refRM n d) (← refOp n x)
  | .sbb d x => return .sbb (← refRM n d) (← refOp n x)
  | .cmp d x => return .cmp (← refRM n d) (← refOp n x)
  | .mul d => return .mul (← refRM n d)
  | .imul1 d => return .imul1 (← refRM n d)
  | .imul d a b => do
    let d' ← match d with | some x => (refRM n x).map some | none => some none
    return .imul d' (← refRM n a) (← refOp n b)
  | .test d x => return .test (← refRM n d) (← refOp n x)
  | .and d x => return .and (← refRM n d) (← refOp n x)
  | .not d => return .not (← refRM n d)
  | .or d x => return .or (← refRM n d) (← refOp n x)
  | .xor d x => return .xor (← refRM n d) (← refOp n x)
  | .shl d c => return .shl (← refRM n d) (← refCnt n c)
  | .shr d c => return .shr (← refRM n d) (← refCnt n c)
  | .sar d c => return .sar (← refRM n d) (← refCnt n c)
  | .rol d c => return .rol (← refRM n d) (← refCnt n c)
  | .ror d c => return .ror (← refRM n d) (← refCnt n c)
  | .rcl d c => return .rcl (← refRM n d) (← refCnt n c)
  | .rcr d c => return .rcr (← refRM n d) (← refCnt n c)
  | .shld d x c => return .shld (← refRM n d) x (← refCnt n c)
  | .shrd d x c => return .shrd (← refRM n d) x (← refCnt n c)
  | .bt b (.imm e) => return .bt b (.imm (← refV n e))
  | .bts b (.imm e) => return .bts b (.imm (← refV n e))
  | .jmp t => return .jmp (← refTarget n t)
  | .call t => return .call (← refTarget n t)
  | op => some op

def refText (n : Nat) : Instr → Option String
  | .regular _ _ (.nop k) => some s!".nops {k}"
  | .regular aw w op => (refOperation n op).map fun op' => Kraken.X64.ATT.instr (.regular aw w op')
  | .avx .. => none

/-! ## Features (known hazards) -/

def hasAfter : ConstExpr → Bool
  | .after_current_instruction => true
  | .add x y | .sub x y => hasAfter x || hasAfter y
  | _ => false

def nestedRight : ConstExpr → Bool
  | .add x y | .sub x y =>
    nestedRight x || nestedRight y || (match y with | .add .. | .sub .. => true | _ => false)
  | _ => false

/-- The constants of an instruction, each tagged with where it occurs. -/
def addrConsts (a : AddrExpr) : List (String × ConstExpr) :=
  match a.base with
  | some .rip => [("rip", a.disp)]
  | _ => [("disp", a.disp)]

def rmConsts {w} : RegOrMem w → List (String × ConstExpr)
  | .reg _ => []
  | .mem a => addrConsts a

def opConsts {w} : Operand w → List (String × ConstExpr)
  | .regOrMem x => rmConsts x
  | .imm e => [("imm", e)]

def cntConsts : ShiftCountExpr → List (String × ConstExpr)
  | .cl => []
  | .imm8 e => [("imm", e)]

def consts : Instr → List (String × ConstExpr)
  | .regular _ _ op => match op with
    | .mov d x | .add d x | .adc d x | .sub d x | .sbb d x | .cmp d x | .test d x | .and d x
    | .or d x | .xor d x => rmConsts d ++ opConsts x
    | .movsx d x | .movzx d x => rmConsts d ++ rmConsts x
    | .push x => opConsts x
    | .pop d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d | .setcc _ d => rmConsts d
    | .cmovcc _ _ x | .adcx _ x | .adox _ x => rmConsts x
    | .lea _ a => addrConsts a
    | .imul d a b => (d.map rmConsts).getD [] ++ rmConsts a ++ opConsts b
    | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c
    | .shld d _ c | .shrd d _ c => rmConsts d ++ cntConsts c
    | .bt _ (.imm e) | .bts _ (.imm e) => [("imm", e)]
    | .jmp (.rel e) | .call (.rel e) => [("rel", e)]
    | .jmp (.mem a) | .call (.mem a) => addrConsts a
    | _ => []
  | .avx .. => []

/-- `after_current_instruction` where the printer prints it as `.` (everywhere except the
parser's `x - after` shape of rip displacements and branch offsets). -/
def badAfter (k : String) (e : ConstExpr) : Bool :=
  match k, e with
  | "rip", .sub x .after_current_instruction | "rel", .sub x .after_current_instruction => hasAfter x
  | _, _ => hasAfter e

/-- Address size 32 on an instruction with a memory operand or a string operation. -/
def aw32 : Instr → Bool
  | .regular .W32 w op => match op with
    | .movs _ | .stos _ => true
    | _ => (consts (.regular .W64 w op)).any fun (k, _) => k == "disp" || k == "rip"
  | _ => false

/-- A numeric immediate outside what the operation's field can hold (signed or unsigned). -/
def oversize : Instr → Bool
  | .regular _ w op =>
    let bits := match w with | .W8 => 8 | .W16 => 16 | _ => 32
    (consts (.regular .W64 w op)).any fun (k, e) => k == "imm" && match e with
      | .int64 v => !(-2 ^ (bits - 1) ≤ v.toInt && v.toInt < 2 ^ bits) &&
          !(match op with | .mov (.reg _) _ => w == .W64 | _ => false)
      | _ => false
  | _ => false

def features (i : Instr) : List String :=
  let cs := consts i
  (if cs.any (fun (k, e) => badAfter k e) then ["after(#290)"] else []) ++
  (if cs.any (fun (_, e) => nestedRight e) then ["nested(#291)"] else []) ++
  (if cs.any (fun (k, e) => k == "rip" && match e with
      | .sub (.gotSlot _) .after_current_instruction => false
      | .sub x .after_current_instruction => !(hasSlot x) && (match x with | .int64 _ => true | _ => false)
      | .int64 _ => false
      | _ => true) then ["rip-noncanonical"] else []) ++
  (if cs.any (fun (k, e) => k == "rel" && match e with
      | .sub _ .after_current_instruction => false
      | _ => true) then ["rel-noncanonical"] else []) ++
  (if cs.any (fun (k, e) => hasSlot e && !(k == "rip" && match e with
      | .sub (.gotSlot _) .after_current_instruction => true | _ => false))
    then ["slot-noncanonical"] else []) ++
  (match i with | .regular _ _ (.nop k) => if k != 1 then ["nop-n(§5.5)"] else [] | _ => []) ++
  (if aw32 i then ["aw32"] else []) ++
  (if oversize i then ["imm-oversize"] else []) ++
  (if cs.any (fun (k, e) => k == "disp" && match e with
      | .int64 v => !(-2 ^ 31 ≤ v.toInt && v.toInt < 2 ^ 31)
      | _ => false) then ["disp-oversize"] else []) ++
  (match i with
   | .regular _ w (.setcc _ _) => if w != .W8 then ["setcc-width"] else []
   | .regular _ w (@Operation.movsx _ w' _ _) | .regular _ w (@Operation.movzx _ w' _ _) =>
     if w'.bits < w.bits && w'.bits < 32 then [] else ["movx-width"]
   | .regular _ w (.push _) => if w == .W8 || w == .W32 then ["push-width"] else []
   | .regular _ _ (.nopalign _ (some p)) => if p ≥ 256 then ["pad>255"] else []
   | _ => [])

/-! ## Cases -/

structure Case where
  id : Nat
  k : Nat
  instr : Instr

def genCases (seed n : Nat) : List Case :=
  let d := directed 0
  let nd := d.length
  let (cs, _) := (do
    let mut out : Array Case := #[]
    for j in [0:n] do
      let k ← rand 16
      if j < nd then out := out.push ⟨j, k, (directed j)[j]!⟩
      else out := out.push ⟨j, k, ← genInstr j⟩
    pure out : G (Array Case)).run (UInt64.ofNat seed ||| 1)
  cs.toList

/-! ## Row set `addr32` (stage E5, the `S_addr32` forms)

`genc gen addr32 N OUT` / `genc check addr32 N OUT` (and `drive.py WORK addr32 N`) use this fixed
list instead of the seeded cases, and no data cases; `N` is ignored. One row per (form, base
register, displacement class, index): the 18 `S_addr32` forms at address size 32 (the 67
prefix), every base register (rsp, rbp, r12 and r13 included), displacements 0, 8-bit, 32-bit
and one at or above 2^31 (taken modulo 2^32), without an index and with an index register
(rsp skipped) and scale that rotate independently of the index toggle, so that every scale
(1, 2, 4, 8) and every operand register occurs in indexed rows. Then the register-only `…AW`
forms at address size 32 (`movzx r32, r8/ah..bh/r16`, no 67 prefix): every destination and
source register. The seeded sets (numeric `SEED`) are unchanged. -/

def addr32Forms (r : Reg64) (a : AddrExpr) : List Instr :=
  let i := Instr.regular .W32
  [ i .W64 (.lea (.low r .W64) a), i .W32 (.lea (.low r .W32) a),
    i .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem a))),
    i .W32 (.mov (.reg (.low r .W32)) (.regOrMem (.mem a))),
    i .W64 (.mov (.mem a) (.regOrMem (.reg (.low r .W64)))),
    i .W32 (.mov (.mem a) (.regOrMem (.reg (.low r .W32)))),
    i .W16 (.mov (.mem a) (.regOrMem (.reg (.low r .W16)))),
    i .W8 (.mov (.mem a) (.regOrMem (.reg (.low r .W8)))),
    i .W64 (.mov (.mem a) (.imm (i64 (-2)))), i .W32 (.mov (.mem a) (.imm (i64 0x11223344))),
    i .W16 (.mov (.mem a) (.imm (i64 0x1234))), i .W8 (.mov (.mem a) (.imm (i64 0x5a))),
    i .W32 (.movzx (.reg (.low r .W32)) (.mem a : RegOrMem .W8)),
    i .W32 (.movzx (.reg (.low r .W32)) (.mem a : RegOrMem .W16)),
    i .W8 (.xor (.mem a) (.imm (i64 0x0f))), i .W8 (.cmp (.mem a) (.imm (i64 (-1)))),
    i .W64 (.xor (.reg (.low r .W64)) (.regOrMem (.mem a))),
    i .W64 (.xor (.mem a) (.regOrMem (.reg (.low r .W64)))) ]

def addr32Rows : List Instr := Id.run do
  let disps : List Int := [0, -8, 0x12345678, 0xfffffff0]
  let idxs := regs64.filter (· != .rsp)
  let mut out : Array Instr := #[]
  let mut j := 0
  for b in regs64 do
    for d in disps do
      for withIdx in [false, true] do
        -- `q` counts (base, displacement) pairs, so the selectors below do not follow the parity
        -- of `withIdx` (`j % 2`); scale and operand register cycle through all values.
        let q := j / 2
        let ix := if withIdx then
            some ⟨idxs[(q + j) % idxs.length]!, [Width.W8, .W16, .W32, .W64][q % 4]!⟩
          else none
        let r := regs64[(q * 5 + j * 3 + 3) % regs64.length]!
        out := out ++ (addr32Forms r ⟨some (.reg b), ix, i64 d⟩).toArray
        j := j + 1
  for d in regs64 do
    for r in regs64 do
      out := out.push (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W8) : RegOrMem .W8)))
      out := out.push (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W16) : RegOrMem .W16)))
    for h in [Reg.ah, .ch, .dh, .bh] do
      out := out.push (.regular .W32 .W32 (.movzx (.reg (.low d .W32)) (.reg h : RegOrMem .W8)))
  pure out.toList

def addr32Cases : List Case :=
  (addr32Rows.zip (List.range addr32Rows.length)).map fun (i, j) => ⟨j, j % 16, i⟩

/-! ## Row set `string` (stage E6, the `S_string` forms)

`genc gen string N OUT` / `genc check string N OUT` (and `drive.py WORK string N`): the 32
`S_string` forms, `movs` and `stos` with and without `rep`, at widths 8-64 and address sizes 64
and 32. `N` is ignored. -/

def stringRows : List Instr := Id.run do
  let mut out : Array Instr := #[]
  for aw in [Width.W64, .W32] do
    for rep in [true, false] do
      for w in [Width.W8, .W16, .W32, .W64] do
        out := out.push (.regular aw w (.movs rep))
        out := out.push (.regular aw w (.stos rep))
  pure out.toList

def stringCases : List Case :=
  (stringRows.zip (List.range stringRows.length)).map fun (i, j) => ⟨j, j % 16, i⟩

/-- The instruction cases of a run: the row set `addr32` or `string`, or the seeded set `SEED`. -/
def casesOf (set : String) (n : Nat) : List Case :=
  if set == "addr32" then addr32Cases else if set == "string" then stringCases
  else genCases set.toNat! n

def intelText (i : Instr) : String := toString i

/-! ## Data directives (`.word n e`)

The same printer function (`ATT.const`) prints data words, so #290 and #291 can occur there too.
Kraken gives a data word no bytes of its own (`Directive.interp` only skips it); its meaning
here is the little-endian value of `e` over `[addr, addr + n)`, modulo `2^(8n)`, which is what
an assembler emits for a resolvable expression. No encoder is involved. Data cases get the ids
`N, N+1, ...` after the `N` instruction cases and their own PRNG stream, so the instruction
cases of a seed do not change. -/

/-- A data case: the directive `.word n e`. -/
structure DCase where
  id : Nat
  k : Nat
  n : Nat
  e : ConstExpr

/-- Directed data cases, for the data case with id `id`. -/
def directedData (id : Nat) : List (Nat × ConstExpr) :=
  [ -- #290: `after` printed as `.`, which in a data directive is the start of the word
    (8, .sub (.label (lf id)) .after_current_instruction),
    (4, .sub (.label (lb id)) .after_current_instruction),
    (8, .after_current_instruction),
    -- `before` is `.`: printed correctly
    (8, .sub (.label (lf id)) .before_current_instruction),
    -- #291: nested right operand
    (8, .sub (i64 10) (.sub (i64 3) (i64 1))),
    (4, .sub (.label (lf id)) (.add (.label (lb id)) (i64 4))),
    -- parser-image controls
    (8, .label farL), (8, .add (.label farL) (i64 (-8))), (4, .sub (.label (lf id)) (.label (lb id))),
    (1, i64 (-1)), (2, i64 0x1234), (8, i64 (-2 ^ 63)),
    -- a value that does not fit its width (Kraken keeps the low bytes)
    (2, i64 300000),
    -- a GOT slot: no assembler spelling
    (8, .gotSlot "ext"),
    -- widths without a GNU directive (`.3byte`, `.16byte`)
    (3, i64 5), (16, i64 5) ]

/-- A random data word for the data case with id `id`. -/
def genWord (id : Nat) : G (Nat × ConstExpr) := do
  let n ← pick [1, 2, 4, 8, 8, 8, 4]
  let e ← match ← rand 10 with
    | 0 | 1 => pure (i64 (← genInt))
    | 2 => pure (.label farL)
    | 3 => pure (.add (.label farL) (i64 (((← rand 64) : Int) - 32)))
    | 4 => pure (.sub (.label (lf id)) (.label (lb id)))
    | 5 => pure (.sub (.label (lf id)) .after_current_instruction)
    | _ => weirdConst id
  pure (n, e)

/-- The data cases of a run with `n` instruction cases: `n / 5` of them, ids from `n`. -/
def genDataCases (seed n : Nat) : List DCase :=
  let nd := (directedData 0).length
  let (cs, _) := (do
    let mut out : Array DCase := #[]
    for j in [0:n / 5] do
      let id := n + j
      let k ← rand 16
      let (w, e) ← if j < nd then pure (directedData id)[j]! else genWord id
      out := out.push ⟨id, k, w, e⟩
    pure out : G (Array DCase)).run (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 0x5DEECE66D) ||| 1)
  cs.toList

def dataCasesOf (set : String) (n : Nat) : List DCase :=
  if set == "addr32" || set == "string" then [] else genDataCases set.toNat! n

def DCase.dir (c : DCase) : Directive := .word c.n c.e

/-- Reference text: Kraken's AT&T printer on the rewritten constant (as for instructions). -/
def refData (c : DCase) : Option String :=
  if c.n != 1 && c.n != 2 && c.n != 4 && c.n != 8 then none else
  (refV c.id c.e).map fun e => Kraken.X64.ATT.directive (.word c.n e)

/-- Tags computed from the AST (`value-oversize` is added by `check`, from the label values). -/
def dataFeatures (c : DCase) : List String :=
  (if hasAfter c.e then ["after(#290)"] else []) ++
  (if nestedRight c.e then ["nested(#291)"] else []) ++
  (if hasSlot c.e then ["slot"] else []) ++
  (if c.n != 1 && c.n != 2 && c.n != 4 && c.n != 8 then ["width"] else [])

/-! ## Comparison -/

/-- Result of one assembly of one case. -/
structure Asm where
  ok : Bool
  msg : String
  s : Nat
  bytes : List UInt8
  warn : String

structure Variant where
  name : String
  style : NopStyle
  syms : Std.HashMap String Nat
  got : Nat
  res : Std.HashMap Nat Asm

def loadVariant (dir name : String) (style : NopStyle) : IO Variant := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/res_{name}.json"))
  let syms ← IO.ofExcept (j.getObjVal? "syms" >>= Json.getObj?)
  let mut m : Std.HashMap String Nat := {}
  for (k, v) in syms.toList do m := m.insert k (← IO.ofExcept v.getNat?)
  let got ← IO.ofExcept (j.getObjValAs? Nat "got")
  let cases ← IO.ofExcept (j.getObjValAs? (Array Json) "cases")
  let mut res : Std.HashMap Nat Asm := {}
  for c in cases do
    let id ← IO.ofExcept (c.getObjValAs? Nat "id")
    let ok ← IO.ofExcept (c.getObjValAs? Bool "ok")
    let msg := (c.getObjValAs? String "msg").toOption.getD ""
    let warn := (c.getObjValAs? String "warn").toOption.getD ""
    let s := (c.getObjValAs? Nat "s").toOption.getD 0
    let bytes ← IO.ofExcept (parseHex ((c.getObjValAs? String "bytes").toOption.getD ""))
    res := res.insert id ⟨ok, msg, s, bytes, warn⟩
  pure ⟨name, style, m, got, res⟩

def labelsOf (v : Variant) : Labels :=
  ⟨fun l => Int64.ofNat (v.syms.getD l 0), fun _ => Int64.ofNat v.got⟩

/-- Does `enc` reproduce the assembler's bytes for case `c`? `some (hint name)` if so. -/
def encMatch (v : Variant) (c : Case) (a : Asm) : Option String :=
  let L := labelsOf v
  (hintsToTry v.style).findSome? fun h =>
    if encode L (Int64.ofNat a.s) a.bytes.length h c.instr == some a.bytes then some (hintName h)
    else none

def encDefault (v : Variant) (c : Case) (a : Asm) : Option (List UInt8) :=
  encodeAt (labelsOf v) (Int64.ofNat a.s) { nops := v.style } c.instr

/-! ## Main -/

def caseJson (c : Case) (rt : Option Bool) : Json :=
  Json.mkObj [("id", c.id), ("k", c.k), ("att", Kraken.X64.ATT.instr c.instr),
    ("intel", intelText c.instr),
    ("ref", match refText c.id c.instr with | some t => Json.str t | none => Json.null),
    ("roundtrip", match rt with | some b => Json.bool b | none => Json.null),
    ("features", Json.arr ((features c.instr).toArray.map Json.str))]

def roundtrip (i : Instr) : IO (Option Bool) := do
  try
    let p ← Kraken.X64.Parser.parse (Kraken.X64.ATT.instr i)
    pure (some (p == [.instr i]))
  catch _ => pure (some false)

def dataJson (c : DCase) (rt : Bool) : Json :=
  Json.mkObj [("id", c.id), ("k", c.k), ("att", Kraken.X64.ATT.directive c.dir),
    ("intel", toString c.dir),
    ("ref", match refData c with | some t => Json.str t | none => Json.null),
    ("roundtrip", Json.bool rt), ("data", true),
    ("features", Json.arr ((dataFeatures c).toArray.map Json.str))]

def roundtripData (c : DCase) : IO Bool := do
  try pure ((← Kraken.X64.Parser.parse (Kraken.X64.ATT.directive c.dir)) == [c.dir])
  catch _ => pure false

def gen (seed : String) (n : Nat) (out : String) : IO Unit := do
  let cs := casesOf seed n
  let mut arr : Array Json := #[]
  for c in cs do arr := arr.push (caseJson c (← roundtrip c.instr))
  for c in dataCasesOf seed n do arr := arr.push (dataJson c (← roundtripData c))
  IO.FS.writeFile s!"{out}/cases.json" (Json.arr arr).compress

/-- Label values for a case the assembler rejected (so it has no symbols): its section at a
64-aligned address `B`, `c_b = B`, instruction at `B + 0x80 + k`, `c_f = B + 0x100`. -/
def fakeLabels (v : Variant) (id k : Nat) : Labels × Nat :=
  let B := 0x10000000
  (⟨fun l => Int64.ofNat (if l == lb id then B else if l == lf id then B + 0x100
      else v.syms.getD l 0), fun _ => Int64.ofNat v.got⟩, B + 0x80 + k)

/-- Classification of one (assembler, printer) result against the encoder. -/
def classify (v : Variant) (ref : Option Variant) (c : Case) : String × String := Id.run do
  let some a := v.res[c.id]? | return ("missing", "")
  let (L, addr) := if a.ok then (labelsOf v, a.s) else fakeLabels v c.id c.k
  let encAny := (hintsToTry v.style).any fun h => (encodeAt L (Int64.ofNat addr) h c.instr).isSome
  if a.ok then
    match encMatch v c a with
    | some h => (if h == "default" then "agree" else "agree(hint)", h)
    | none =>
      let refAgrees := match ref with
        | some r => match r.res[c.id]? with
          | some ra => ra.ok && (encMatch r c ra).isSome
          | none => false
        | none => false
      let detail := s!"asm [{hex a.bytes}] enc [{((encDefault v c a).map hex).getD "none"}]"
      if refAgrees then ("printer", detail)
      else if !encAny then ("enc-none,asm-accepts", detail)
      else ("disagree", detail)
  else
    if !encAny then ("both-reject", a.msg)
    else
      let refAgrees := match ref with
        | some r => match r.res[c.id]? with
          | some ra => ra.ok && (encMatch r c ra).isSome
          | none => false
        | none => false
      if refAgrees then ("printer(rejected)", a.msg) else ("asm-rejects", a.msg)

/-- The bytes of `.word n e` at `addr`: the value of `e` over `[addr, addr + n)`, little-endian,
modulo `2^(8n)`. -/
def wordValue (L : Labels) (addr : Nat) (c : DCase) : Int :=
  let a := Int64.ofNat addr
  (@ConstExpr.interp! L c.e ⟨a, a + Int64.ofNat c.n⟩).toInt

def wordBytes (L : Labels) (addr : Nat) (c : DCase) : List UInt8 :=
  leBytes (wordValue L addr c) c.n

/-- Classification of one (assembler, printer) result for a data case; `true` in the second
component iff the value does not fit `n` bytes (signed or unsigned). -/
def classifyData (v : Variant) (ref : Option Variant) (c : DCase) : String × String × Bool :=
  Id.run do
  let some a := v.res[c.id]? | return ("missing", "", false)
  let (L, addr) := if a.ok then (labelsOf v, a.s) else fakeLabels v c.id c.k
  let big := c.n < 8 && !inSU (8 * c.n) (wordValue L addr c)
  let refAgrees := match ref with
    | some r => match r.res[c.id]? with
      | some ra => ra.ok && ra.bytes == wordBytes (labelsOf r) ra.s c
      | none => false
    | none => false
  if a.ok then
    if a.bytes == wordBytes L addr c then return ("agree", "", big)
    let detail := s!"asm [{hex a.bytes}] expected [{hex (wordBytes L addr c)}]"
    return (if refAgrees then "printer" else "disagree", detail, big)
  else
    return (if refAgrees then "printer(rejected)" else "asm-rejects", a.msg, big)

def checkData (seed : String) (n : Nat) (rts : Array Json)
    (vs : List (Variant × Option Variant)) : IO (Array String) := do
  let mut rows : Array String := #[]
  let ds := dataCasesOf seed n
  let rtOf (id : Nat) : Bool :=
    (rts[id]?.bind fun j => (j.getObjValAs? Bool "roundtrip").toOption) == some true
  for (v, ref) in vs do
    let mut hist : Std.HashMap String Nat := {}
    let mut ex : Std.HashMap String (Array String) := {}
    let mut rtTotal := 0; let mut rtAgree := 0
    let mut rtHist : Std.HashMap String Nat := {}
    for c in ds do
      let (cat, detail, big) := classifyData v ref c
      let feats := dataFeatures c ++ (if big then ["value-oversize"] else [])
      let key := if cat == "agree" then cat else s!"{cat} [{", ".intercalate feats}]"
      hist := hist.insert key (hist.getD key 0 + 1)
      if cat != "agree" then rows := rows.push s!"data {v.name}\t{c.id}\t{key}\t{detail}"
      if rtOf c.id then
        rtTotal := rtTotal + 1
        if cat == "agree" then rtAgree := rtAgree + 1
        else rtHist := rtHist.insert key (rtHist.getD key 0 + 1)
      let line := s!"  #{c.id} att `{Kraken.X64.ATT.directive c.dir}` intel `{toString c.dir}` \
        ref `{(refData c).getD "-"}`: {detail}"
      let arr := ex.getD key #[]
      if arr.size < 6 then ex := ex.insert key (arr.push line)
    IO.println s!"== data {v.name}: {ds.length} data cases"
    for (k, cnt) in hist.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"{k}: {cnt}"
    IO.println s!"parser-image data cases (parse (att d) = [d]): {rtTotal}, agree: {rtAgree}"
    for (k, cnt) in rtHist.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"  parser-image, not agreeing: {k}: {cnt}"
    for (k, arr) in ex.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      if k != "agree" then
        IO.println s!"-- {k}"
        for l in arr do IO.println l
  return rows

def check (seed : String) (n : Nat) (dir : String) : IO Unit := do
  let cs := casesOf seed n
  let rts ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/cases.json"))).getArr?)
  let rtOf (id : Nat) : Option Bool := (rts[id]?.bind fun j => (j.getObjValAs? Bool "roundtrip").toOption)
  let gRef ← loadVariant dir "gnu_ref" .gnu
  let lRef ← loadVariant dir "llvm_ref" .llvm
  let vs : List (Variant × Option Variant) :=
    [(gRef, none), (lRef, none),
     (← loadVariant dir "gnu_att" .gnu, some gRef), (← loadVariant dir "llvm_att" .llvm, some lRef),
     (← loadVariant dir "gnu_intel" .gnu, some gRef), (← loadVariant dir "llvm_intel" .llvm, some lRef)]
  let mut rows : Array String := #[]
  for (v, ref) in vs do
    let mut hist : Std.HashMap String Nat := {}
    let mut ex : Std.HashMap String (Array String) := {}
    let mut rtTotal := 0; let mut rtAgree := 0
    let mut rtHist : Std.HashMap String Nat := {}
    for c in cs do
      let (cat, detail) := classify v ref c
      let feats := features c.instr
      let key := if cat == "printer" || cat == "printer(rejected)" || cat == "disagree" ||
          cat == "asm-rejects" || cat == "enc-none,asm-accepts"
        then s!"{cat} [{", ".intercalate feats}]" else cat
      hist := hist.insert key (hist.getD key 0 + 1)
      if cat != "agree" && cat != "agree(hint)" && cat != "both-reject" then
        rows := rows.push s!"{v.name}\t{c.id}\t{key}\t{detail}"
      if rtOf c.id == some true then
        rtTotal := rtTotal + 1
        if cat == "agree" || cat == "agree(hint)" || cat == "both-reject" then rtAgree := rtAgree + 1
        else rtHist := rtHist.insert key (rtHist.getD key 0 + 1)
      let line := s!"  #{c.id} att `{Kraken.X64.ATT.instr c.instr}` intel `{intelText c.instr}` ref `{(refText c.id c.instr).getD "-"}`: {detail}"
      let arr := ex.getD key #[]
      if arr.size < 6 then ex := ex.insert key (arr.push line)
    IO.println s!"== {v.name}: {cs.length} cases"
    for (k, cnt) in hist.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"{k}: {cnt}"
    IO.println s!"parser-image cases (parse (att i) = [i]): {rtTotal}, agree or both reject: {rtAgree}"
    for (k, cnt) in rtHist.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"  parser-image, not agreeing: {k}: {cnt}"
    for (k, arr) in ex.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      if k != "agree" && k != "agree(hint)" && k != "both-reject" then
        IO.println s!"-- {k}"
        for l in arr do IO.println l
  let drows ← checkData seed n rts vs
  -- One row per case that neither agrees nor is rejected by both sides.
  IO.FS.writeFile s!"{dir}/classes.tsv" ("\n".intercalate (rows ++ drows).toList ++ "\n")


/-! ## Mode `x`: legacy SSE, VEX and `mulx` under the extended encoder `encodeX` (stage E9)

`genc genx SEED N OUT` / `genc checkx SEED N OUT` do what `gen`/`check` do, for cases built by
`genCasesX` (directed cases, then seeded random ones) and against `encodeX`
(`Encoder/Vex.lean`), with the hints `hintsToTryX` (every scalar hint, with and without
`vex3`). The scalar stream of `gen` is not touched, so the committed seed-1/seed-2 results stay
reproducible. There are no data cases in this mode.
-/

instance : Inhabited RegMm := ⟨.mm0⟩

def mmsLow : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
   .mm14, .mm15]

/-- A vector register number: 0-15, and 16-31 in 4% of cases (EVEX only: no SSE/VEX form). -/
def genMm : G RegMm := do
  if ← chance 4 then pick [.mm16, .mm17, .mm23, .mm31] else pick mmsLow

def genXmm : G (AvxReg .W128) := do pure (.xmm (← genMm))
def genYmm : G (AvxReg .W256) := do pure (.ymm (← genMm))

/-- Register or memory (55% register), at width `w`. -/
def genAvxRM {w} (n : Nat) (reg : G (AvxReg w)) : G (AvxRegOrMem w) := do
  if ← chance 55 then pure (.avx (← reg)) else pure (.mem (← genMem n false))

/-- A move: register ← register/memory, or memory ← register. -/
def genAvxMove {w} (n : Nat) (reg : G (AvxReg w)) : G (AvxRegOrMem w × AvxRegOrMem w) := do
  match ← rand 3 with
  | 0 => pure (.avx (← reg), .avx (← reg))
  | 1 => pure (.avx (← reg), .mem (← genMem n false))
  | _ => pure (.mem (← genMem n false), .avx (← reg))

def genPshufImm : G ConstExpr := do pick [i64 0, i64 0x1b, i64 0xe4, i64 0x4e, i64 255, i64 (← rand 256)]

/-- A random SSE/VEX/`mulx` instruction for case `n`. -/
def genInstrX (n : Nat) : G Instr := do
  let aw ← if ← chance 8 then pure Width.W32 else pure Width.W64
  let x := Instr.avx aw .W128
  let y := Instr.avx aw .W256
  match ← rand 14 with
  | 0 => let (d, s) ← genAvxMove n genXmm; pure (x (.movups d s))
  | 1 => let (d, s) ← genAvxMove n genXmm; pure (x (.movaps d s))
  | 2 => let (d, s) ← genAvxMove n genXmm; pure (x (.movdqu d s))
  | 3 => let (d, s) ← genAvxMove n genXmm; pure (x (.movdqa d s))
  | 4 => pure (x (.paddd (.avx (← genXmm)) (← genAvxRM n genXmm)))
  | 5 => pure (x (.pshufd (.avx (← genXmm)) (← genAvxRM n genXmm) (← genPshufImm)))
  | 6 => let (d, s) ← genAvxMove n genXmm; pure (x (.vmovups d s))
  | 7 => let (d, s) ← genAvxMove n genYmm; pure (y (.vmovups d s))
  | 8 => let (d, s) ← genAvxMove n genXmm; pure (x (.vmovdqu d s))
  | 9 => let (d, s) ← genAvxMove n genYmm; pure (y (.vmovdqu d s))
  | 10 => pure (x (.vpaddd (.avx (← genXmm)) (.avx (← genXmm)) (← genAvxRM n genXmm)))
  | 11 => pure (y (.vpaddd (.avx (← genYmm)) (.avx (← genYmm)) (← genAvxRM n genYmm)))
  | 12 => pure (x .vzeroupper)
  | _ =>
    if ← chance 50 then
      pure (.regular aw .W64 (.mulx (← genReg .W64) (← genReg .W64) (← genRM n false .W64)))
    else
      pure (.regular aw .W32 (.mulx (← genReg .W32) (← genReg .W32) (← genRM n false .W32)))

/-- Directed cases: each form with low and high registers (VEX.R/X/B, so `c5` vs `c4`), SIB,
rip, disp8/disp32, address size 32, and the forms both sides must reject. -/
def directedX : List Instr :=
  let x := Instr.avx .W64 .W128
  let y := Instr.avx .W64 .W256
  let x0 : AvxReg .W128 := .xmm .mm0
  let x9 : AvxReg .W128 := .xmm .mm9
  let y3 : AvxReg .W256 := .ymm .mm3
  let y12 : AvxReg .W256 := .ymm .mm12
  let mR8 : AddrExpr := ⟨some (.reg .r8), none, i64 0x40⟩
  let mSib : AddrExpr := ⟨some (.reg .rax), some ⟨.r11, .W32⟩, i64 (-0x1000)⟩
  let mRip : AddrExpr := ⟨some .rip, none, .sub (.label farL) .after_current_instruction⟩
  let mRsp : AddrExpr := ⟨some (.reg .rsp), none, i64 8⟩
  let mRbp : AddrExpr := ⟨some (.reg .rbp), none, i64 0⟩
  [ x (.movups (.avx x0) (.avx x9)), x (.movups (.avx x9) (.mem mR8)), x (.movups (.mem mSib) (.avx x0)),
    x (.movaps (.avx x9) (.avx x0)), x (.movaps (.avx x0) (.mem mRip)), x (.movaps (.mem mRsp) (.avx x9)),
    x (.movdqu (.avx x9) (.avx x9)), x (.movdqu (.avx x0) (.mem mRbp)), x (.movdqu (.mem mR8) (.avx x9)),
    x (.movdqa (.avx x0) (.avx x0)), x (.movdqa (.avx x9) (.mem mSib)), x (.movdqa (.mem mRip) (.avx x0)),
    x (.paddd (.avx x9) (.avx x0)), x (.paddd (.avx x0) (.mem mR8)),
    x (.pshufd (.avx x0) (.avx x9) (i64 0x1b)), x (.pshufd (.avx x9) (.mem mRip) (i64 0xff)),
    x (.vmovups (.avx x0) (.avx x9)), x (.vmovups (.avx x9) (.mem mSib)), x (.vmovups (.mem mR8) (.avx x0)),
    y (.vmovups (.avx y3) (.avx y12)), y (.vmovups (.avx y12) (.mem mRip)), y (.vmovups (.mem mRsp) (.avx y3)),
    x (.vmovdqu (.avx x9) (.avx x0)), x (.vmovdqu (.avx x0) (.mem mR8)), x (.vmovdqu (.mem mRbp) (.avx x9)),
    y (.vmovdqu (.avx y3) (.avx y3)), y (.vmovdqu (.avx y12) (.mem mSib)), y (.vmovdqu (.mem mR8) (.avx y12)),
    x (.vpaddd (.avx x0) (.avx x9) (.avx x0)), x (.vpaddd (.avx x9) (.avx x0) (.mem mR8)),
    y (.vpaddd (.avx y12) (.avx y3) (.avx y12)), y (.vpaddd (.avx y3) (.avx y12) (.mem mRip)),
    x .vzeroupper,
    .regular .W64 .W64 (.mulx (.low .rdx .W64) (.low .rax .W64) (.reg (.low .rcx .W64))),
    .regular .W64 .W64 (.mulx (.low .r9 .W64) (.low .r12 .W64) (.mem mSib)),
    .regular .W64 .W32 (.mulx (.low .rbx .W32) (.low .r8 .W32) (.reg (.low .r15 .W32))),
    .regular .W64 .W32 (.mulx (.low .rsi .W32) (.low .rdi .W32) (.mem mRip)),
    -- address size 32
    .avx .W32 .W128 (.movdqu (.avx x0) (.mem ⟨some (.reg .rdi), none, i64 4⟩)),
    .avx .W32 .W256 (.vmovdqu (.mem ⟨some (.reg .r9), some ⟨.rcx, .W64⟩, i64 0⟩) (.avx y3)),
    -- both must reject: legacy SSE at ymm, memory-memory, a memory first source of vpaddd
    y (.movups (.avx y3) (.avx y12)), x (.movdqu (.mem mR8) (.mem mSib)),
    x (.vpaddd (.avx x0) (.mem mR8) (.avx x9)) ]

def genCasesX (seed n : Nat) : List Case :=
  let d := directedX
  let (cs, _) := (do
    let mut out : Array Case := #[]
    for j in [0:n] do
      let k ← rand 16
      if h : j < d.length then out := out.push ⟨j, k, d[j]⟩
      else out := out.push ⟨j, k, ← genInstrX j⟩
    pure out : G (Array Case)).run ((UInt64.ofNat seed * 0x9E3779B97F4A7C15) ||| 1)
  cs.toList

/-- The reference text: constants rewritten as in `refText`. -/
def refAvxRM {w} (n : Nat) : AvxRegOrMem w → Option (AvxRegOrMem w)
  | .avx r => some (.avx r)
  | .mem a => (refAddr n a).map .mem

def refTextX (n : Nat) : Instr → Option String
  | .avx aw w op =>
    let op' : Option (AvxOperation w) := match op with
      | .movups d s => return .movups (← refAvxRM n d) (← refAvxRM n s)
      | .movaps d s => return .movaps (← refAvxRM n d) (← refAvxRM n s)
      | .movdqu d s => return .movdqu (← refAvxRM n d) (← refAvxRM n s)
      | .movdqa d s => return .movdqa (← refAvxRM n d) (← refAvxRM n s)
      | .paddd d s => return .paddd (← refAvxRM n d) (← refAvxRM n s)
      | .pshufd d s i => return .pshufd (← refAvxRM n d) (← refAvxRM n s) (← refV n i)
      | .vmovups d s => return .vmovups (← refAvxRM n d) (← refAvxRM n s)
      | .vmovdqu d s => return .vmovdqu (← refAvxRM n d) (← refAvxRM n s)
      | .vpaddd d a b => return .vpaddd (← refAvxRM n d) (← refAvxRM n a) (← refAvxRM n b)
      | o => some o
    op'.map fun o => Kraken.X64.ATT.instr (.avx aw w o)
  | .regular aw w (.mulx hi lo s) =>
    (refRM n s).map fun s' => Kraken.X64.ATT.instr (.regular aw w (.mulx hi lo s'))
  | i => refText n i

/-- Hints of mode `x`: every scalar hint, first with the two-byte VEX prefix allowed, then with
`vex3`. -/
def hintsToTryX (style : NopStyle) : List HintX :=
  (hintsToTry style).flatMap fun h => [(h, {}), (h, { vex3 := true })]

def hintNameX (h : HintX) : String :=
  let b := hintName h.1
  if h.2.vex3 then (if b == "default" then "vex3" else b ++ ",vex3") else b

def encMatchX (v : Variant) (c : Case) (a : Asm) : Option String :=
  let L := labelsOf v
  (hintsToTryX v.style).findSome? fun h =>
    if encodeX L (Int64.ofNat a.s) a.bytes.length h c.instr == some a.bytes then some (hintNameX h)
    else none

def classifyX (v : Variant) (ref : Option Variant) (c : Case) : String × String := Id.run do
  let some a := v.res[c.id]? | return ("missing", "")
  let (L, addr) := if a.ok then (labelsOf v, a.s) else fakeLabels v c.id c.k
  let encAny := (hintsToTryX v.style).any fun h => (encodeAtX L (Int64.ofNat addr) h c.instr).isSome
  let refAgrees := match ref with
    | some r => match r.res[c.id]? with
      | some ra => ra.ok && (encMatchX r c ra).isSome
      | none => false
    | none => false
  if a.ok then
    match encMatchX v c a with
    | some h => (if h == "default" then "agree" else "agree(hint)", h)
    | none =>
      let enc := encodeAtX L (Int64.ofNat a.s) ({ nops := v.style }, {}) c.instr
      let detail := s!"asm [{hex a.bytes}] enc [{(enc.map hex).getD "none"}]"
      if refAgrees then ("printer", detail)
      else if !encAny then ("enc-none,asm-accepts", detail)
      else ("disagree", detail)
  else
    if !encAny then ("both-reject", a.msg)
    else if refAgrees then ("printer(rejected)", a.msg) else ("asm-rejects", a.msg)

/-- Feature tags of a mode-`x` case: those of a scalar stand-in with the same memory operands
(`lea` per address) and immediates, so that `aw32`, `rip-noncanonical`, `disp-oversize`, ... are
computed by the same rules as in `features`. -/
def featuresX (i : Instr) : List String :=
  let addrs {w} : AvxRegOrMem w → List AddrExpr | .avx _ => [] | .mem a => [a]
  let (aw, as, imms) : Width × List AddrExpr × List ConstExpr := match i with
    | .avx aw _ op => match op with
      | .movups d s | .movaps d s | .movdqu d s | .movdqa d s | .paddd d s
      | .vmovups d s | .vmovdqu d s => (aw, addrs d ++ addrs s, [])
      | .pshufd d s e => (aw, addrs d ++ addrs s, [e])
      | .vpaddd d a b => (aw, addrs d ++ addrs a ++ addrs b, [])
      | _ => (aw, [], [])
    | .regular aw _ (.mulx _ _ (.mem a)) => (aw, [a], [])
    | .regular aw _ _ => (aw, [], [])
  let fs := as.flatMap (fun a => features (.regular aw .W64 (.lea (.low .rax .W64) a))) ++
    imms.flatMap (fun e => features (.regular .W64 .W8 (.shl (.reg (.low .rax .W8)) (.imm8 e))))
  fs.foldl (fun acc f => if acc.contains f then acc else acc ++ [f]) []

def caseJsonX (c : Case) (rt : Option Bool) : Json :=
  Json.mkObj [("id", c.id), ("k", c.k), ("att", Kraken.X64.ATT.instr c.instr),
    ("intel", intelText c.instr),
    ("ref", match refTextX c.id c.instr with | some t => Json.str t | none => Json.null),
    ("roundtrip", match rt with | some b => Json.bool b | none => Json.null),
    ("features", Json.arr ((featuresX c.instr).toArray.map Json.str))]

def genx (seed n : Nat) (out : String) : IO Unit := do
  let mut arr : Array Json := #[]
  for c in genCasesX seed n do arr := arr.push (caseJsonX c (← roundtrip c.instr))
  IO.FS.writeFile s!"{out}/cases.json" (Json.arr arr).compress

/-- Short form of an instruction for the per-form table: its mnemonic and operand kinds. -/
def formOf (i : Instr) : String :=
  let att := Kraken.X64.ATT.instr i
  let mn := (att.splitOn " ").head!
  let kinds := match i with
    | .avx _ w op =>
      let k {w'} : AvxRegOrMem w' → String | .avx _ => "r" | .mem _ => "m"
      let wn := match w with | .W128 => "x" | .W256 => "y" | .W512 => "z"
      match op with
      | .movups d s | .movaps d s | .movdqu d s | .movdqa d s | .paddd d s | .pshufd d s _
      | .vmovups d s | .vmovdqu d s => s!"{wn} {k d},{k s}"
      | .vpaddd d a b => s!"{wn} {k d},{k a},{k b}"
      | _ => wn
    | .regular _ w (.mulx _ _ s) =>
      s!"{w.bits} {match s with | .reg _ => "r" | .mem _ => "m"}"
    | _ => ""
  s!"{mn} {kinds}"

def checkx (seed n : Nat) (dir : String) : IO Unit := do
  let cs := genCasesX seed n
  let gRef ← loadVariant dir "gnu_ref" .gnu
  let lRef ← loadVariant dir "llvm_ref" .llvm
  let vs : List (Variant × Option Variant) :=
    [(gRef, none), (lRef, none),
     (← loadVariant dir "gnu_att" .gnu, some gRef), (← loadVariant dir "llvm_att" .llvm, some lRef),
     (← loadVariant dir "gnu_intel" .gnu, some gRef), (← loadVariant dir "llvm_intel" .llvm, some lRef)]
  let mut rows : Array String := #[]
  for (v, ref) in vs do
    let mut hist : Std.HashMap String Nat := {}
    let mut forms : Std.HashMap String (Nat × Nat) := {}
    let mut ex : Std.HashMap String (Array String) := {}
    for c in cs do
      let (cat, detail) := classifyX v ref c
      let key := if cat == "agree" || cat == "agree(hint)" || cat == "both-reject" then cat
        else s!"{cat} [{", ".intercalate (featuresX c.instr)}]"
      hist := hist.insert key (hist.getD key 0 + 1)
      let f := formOf c.instr
      let (t, ag) := forms.getD f (0, 0)
      forms := forms.insert f (t + 1, ag + (if cat == "agree" || cat == "agree(hint)" then 1 else 0))
      if cat != "agree" && cat != "agree(hint)" && cat != "both-reject" then
        rows := rows.push s!"{v.name}\t{c.id}\t{key}\t{detail}"
      let line := s!"  #{c.id} att `{Kraken.X64.ATT.instr c.instr}` intel `{intelText c.instr}` ref `{(refTextX c.id c.instr).getD "-"}`: {detail}"
      let arr := ex.getD key #[]
      if arr.size < 6 then ex := ex.insert key (arr.push line)
    IO.println s!"== {v.name}: {cs.length} cases"
    for (k, cnt) in hist.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"{k}: {cnt}"
    IO.println "per form (cases, agree):"
    for (f, (t, ag)) in forms.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"  {f}: {t} {ag}"
    for (k, arr) in ex.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      if k != "agree" && k != "agree(hint)" then
        IO.println s!"-- {k}"
        for l in arr do IO.println l
  IO.FS.writeFile s!"{dir}/classes.tsv" ("\n".intercalate rows.toList ++ "\n")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", seed, n, out] => gen seed n.toNat! out; return 0
  | ["check", seed, n, dir] => check seed n.toNat! dir; return 0
  | ["genx", seed, n, out] => genx seed.toNat! n.toNat! out; return 0
  | ["checkx", seed, n, dir] => checkx seed.toNat! n.toNat! dir; return 0
  | _ => IO.eprintln "usage: genc gen|check SET N DIR | genx|checkx SEED N DIR"; return 2
