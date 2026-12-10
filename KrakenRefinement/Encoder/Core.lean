import Kraken.X64.Semantics
import KrakenRefinement.Encoder.Nops

/-!
# A concrete x86-64 encoder for Kraken instructions (DESIGN §4.3)

`encode L addr size h i` gives the machine code of Kraken instruction `i` placed at `addr`, with
label and GOT-slot values from `L`, or `none` if this encoder does not cover the form or an
operand does not fit. It is computable (`#eval`) and imports only Kraken, so the test drivers in
`test/encoder-vs-elf/` and `test/genc/` can run it without the x86isa model.

How it works:
* An instruction encodes to a list of *candidate forms*, in order of preference. A form is a
  list of `Piece`s: literal bytes, and little-endian numeric fields whose value is a Kraken
  `ConstExpr`. The length of a form does not depend on any value.
* Field values are computed with Kraken's own `ConstExpr.interp!`, over the range
  `[addr, addr + len)` where `len` is the form's length, so `after_current_instruction` means
  the same as in Kraken's semantics. A field also carries the range its value must lie in.
* The first form whose fields all fit is the encoding. Finally its length is compared with
  `size`, the layout's size: `size` is checked, never used to choose a form.
* `Hint` restricts the candidates: 8- vs 32-bit displacement, immediate and branch offset, the
  `01 /r` vs `03 /r` direction for register-register operands, the accumulator short forms, the
  order of the `rep` and `66` prefixes, and the NOP sequence. `Hint` defaults (`{}`) choose the
  shortest form that fits, which is what LLVM MC does for values it knows when it assembles.
  Operands that are relocations or other forward references are assembled in the long form,
  which the test chooses by hint.

Scope: 64-bit mode, address size 64 (and 32 with the `67` prefix, where a displacement counts
modulo `2^32`), general-purpose instructions. AVX/SSE instructions and the VEX-encoded
general-purpose operations (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`) return `none`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Enc

/-! ## Hints -/

/-- Size choice for a displacement, immediate or branch offset. -/
inductive Choice
  /-- The shortest form whose value fits. -/
  | auto
  /-- The 8-bit form (or, for a shift count of 1, the form without an immediate). -/
  | short
  /-- The 32-bit form (`movabs` for a 64-bit `mov` of an immediate to a register). -/
  | long
  deriving Repr, DecidableEq, Inhabited

/-- Selects among equivalent encodings. Every field has a default, so `{}` is a hint. -/
structure Hint where
  disp : Choice := .auto
  imm : Choice := .auto
  rel : Choice := .auto
  /-- Register-register operands use the `r, r/m` opcode (`03 /r`, `8b /r`, ...) instead of
  the `r/m, r` opcode (`01 /r`, `89 /r`, ...). -/
  swap : Bool := false
  /-- Do not use the accumulator short forms (`04`/`05`-style ALU, `a8`/`a9` test). -/
  noAcc : Bool := false
  /-- Put `rep` (`f3`) before the operand-size prefix `66` (LLVM MC's order; GNU as puts it
  after). -/
  repFirst : Bool := false
  nops : NopStyle := .llvm
  deriving Repr, DecidableEq, Inhabited

/-! ## Pieces and their resolution -/

/-- Part of an encoding: a literal byte, or an `n`-byte little-endian field holding the value of
`e`, which must satisfy `ok`. A 0-byte field is a pure check (`ok` on the value). -/
inductive Piece
  | lit (b : UInt8)
  | num (e : ConstExpr) (n : Nat) (ok : Int → Bool)

def Piece.len : Piece → Nat
  | .lit _ => 1
  | .num _ n _ => n

/-- Little-endian bytes of `v` modulo `2^(8n)`. -/
def leBytes (v : Int) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat ((v % 2 ^ (8 * n)).toNat / 2 ^ (8 * i) % 256)

/-- Literal bytes. -/
def lits (bs : List UInt8) : List Piece := bs.map .lit

/-- Value ranges. -/
def inS (bits : Nat) (v : Int) : Bool := -2 ^ (bits - 1) ≤ v && v < 2 ^ (bits - 1)
def inSU (bits : Nat) (v : Int) : Bool := -2 ^ (bits - 1) ≤ v && v < 2 ^ bits

/-- Resolve a form placed at `addr`: compute every field over `[addr, addr + len)`. -/
def resolve (L : Labels) (addr : Int64) (ps : List Piece) : Option (List UInt8) :=
  let len := (ps.map Piece.len).sum
  let p : Std.Rco Int64 := ⟨addr, addr + Int64.ofNat len⟩
  (ps.mapM fun (pc : Piece) => match pc with
    | .lit b => some [b]
    | .num e n ok =>
      let v := (@ConstExpr.interp! L e p).toInt
      if ok v then some (leBytes v n) else none).map List.flatten

/-- The first candidate form that resolves. -/
def firstFit (L : Labels) (addr : Int64) : List (List Piece) → Option (List UInt8)
  | [] => none
  | ps :: rest => (resolve L addr ps).or (firstFit L addr rest)

/-! ## Registers -/

/-- Hardware number of a 64-bit register. -/
def regNum : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14
  | .r15 => 15

/-- Condition-code number (the low nibble of `0f 8x`, `0f 9x`, `0f 4x`, `7x`). -/
def ccNum : CondCode → Nat
  | .o => 0 | .no => 1 | .c => 2 | .nc => 3 | .z => 4 | .nz => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

/-- A register as it appears in a ModRM `reg` field, an opcode, or a ModRM `rm` field. -/
structure RegCode where
  num : Nat
  /-- Needs a REX prefix (`spl`, `bpl`, `sil`, `dil`). -/
  needRex : Bool := false
  /-- Forbids a REX prefix (`ah`, `ch`, `dh`, `bh`). -/
  noRex : Bool := false

def regCode {w} : Reg w → RegCode
  | .low r .W8 => { num := regNum r, needRex := decide (4 ≤ regNum r ∧ regNum r < 8) }
  | .low r _ => { num := regNum r }
  | .ah => { num := 4, noRex := true }
  | .ch => { num := 5, noRex := true }
  | .dh => { num := 6, noRex := true }
  | .bh => { num := 7, noRex := true }

/-- An opcode extension `/digit` in the ModRM `reg` field. -/
def digit (d : Nat) : RegCode := { num := d }

/-- Is `r` the accumulator (`al`, `ax`, `eax`, `rax`)? -/
def isAcc {w} : Reg w → Bool
  | .low .rax _ => true
  | _ => false

/-! ## ModRM operands -/

/-- An encoded ModRM `rm` operand: REX.X/REX.B bits, REX constraints, the address-size prefix,
and candidate ModRM/SIB/displacement encodings as functions of the 3-bit `reg` field. -/
structure Mod where
  x : Bool := false
  b : Bool := false
  needRex : Bool := false
  noRex : Bool := false
  addrPre : List UInt8 := []
  body : Nat → List (List Piece)

def modrm (md reg rm : Nat) : UInt8 := UInt8.ofNat (md * 64 + (reg % 8) * 8 + rm % 8)

def scaleBits : Width → Nat
  | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

/-- The displacement that matters at address size `aw`. At address size 32 the address is
computed modulo `2^32` (Kraken's `AddrExpr.interp`, like the hardware), so only the
displacement modulo `2^32` matters; it is taken as a signed 32-bit number. -/
def dispVal (aw : Width) (v : Int) : Int :=
  if aw = .W32 then
    let u := v % 2 ^ 32
    if u < 2 ^ 31 then u else u - 2 ^ 32
  else v

/-- A displacement field of `bits` bits for the value `v` at address size `aw`. -/
def dispFits (aw : Width) (bits : Nat) (v : Int) : Bool := inS bits (dispVal aw v)

/-- Displacement candidates `(mod, field)` for a base register; `zeroOk` iff `mod = 00` is
available (base not `rbp`/`r13`). -/
def dispCands (aw : Width) (h : Choice) (zeroOk : Bool) (e : ConstExpr) :
    List (Nat × List Piece) :=
  let d0 := (0, [Piece.num e 0 (dispVal aw · == 0)])
  let d8 := (1, [Piece.num e 1 (dispFits aw 8)])
  let d32 := (2, [Piece.num e 4 (dispFits aw 32)])
  match h with
  | .auto => (if zeroOk then [d0] else []) ++ [d8, d32]
  | .short => [d8]
  | .long => [d32]

def regMod {w} (r : Reg w) : Mod :=
  let c := regCode r
  { b := decide (8 ≤ c.num), needRex := c.needRex, noRex := c.noRex,
    body := fun reg => [[.lit (modrm 3 reg c.num)]] }

/-- A memory operand. Address size 64, or 32 with the `67` prefix; `rip` only at size 64;
`rsp` cannot be an index. -/
def memMod (aw : Width) (h : Choice) (a : AddrExpr) : Option Mod := do
  let addrPre ← match aw with
    | .W64 => some []
    | .W32 => some [0x67]
    | _ => none
  let idx ← match a.idx with
    | none => some none
    | some ⟨r, s⟩ => if r = .rsp then none else some (some (regNum r, scaleBits s))
  let x := match idx with | some (i, _) => decide (8 ≤ i) | none => false
  match a.base with
  | some .rip =>
    if idx.isSome || aw != .W64 then none else
    some { addrPre, body := fun reg => [.lit (modrm 0 reg 5) :: [.num a.disp 4 (inS 32)]] }
  | none =>
    let sib := match idx with
      | some (i, s) => UInt8.ofNat (s * 64 + (i % 8) * 8 + 5)
      | none => UInt8.ofNat (4 * 8 + 5)
    some { x, addrPre,
           body := fun reg => [[.lit (modrm 0 reg 4), .lit sib, .num a.disp 4 (dispFits aw 32)]] }
  | some (.reg b) =>
    let bn := regNum b
    let needSib := idx.isSome || bn % 8 == 4
    let sib : List Piece := if needSib then
        match idx with
        | some (i, s) => [.lit (UInt8.ofNat (s * 64 + (i % 8) * 8 + bn % 8))]
        | none => [.lit (UInt8.ofNat (4 * 8 + bn % 8))]
      else []
    let rm := if needSib then 4 else bn % 8
    some { x, b := decide (8 ≤ bn), addrPre,
           body := fun reg => (dispCands aw h (bn % 8 != 5) a.disp).map fun (md, d) =>
             .lit (modrm md reg rm) :: sib ++ d }

def rmMod {w} (aw : Width) (h : Hint) : RegOrMem w → Option Mod
  | .reg r => some (regMod r)
  | .mem a => memMod aw h.disp a

/-! ## Assembling a form -/

/-- REX byte for W/R/X/B, if one is needed. -/
def rex (w r x b need forbid : Bool) : Option (List UInt8) :=
  if w || r || x || b || need then
    if forbid then none
    else some [UInt8.ofNat (0x40 + (if w then 8 else 0) + (if r then 4 else 0) +
      (if x then 2 else 0) + (if b then 1 else 0))]
  else some []

/-- Candidate forms of `pre REX opc ModRM [SIB] [disp] tail`, with `reg` in the ModRM `reg`
field and `m` as the `rm` operand. `pre` are legacy and mandatory prefixes (after `67`). -/
def withModRM (pre : List UInt8) (w : Bool) (reg : RegCode) (m : Mod) (opc : List UInt8)
    (tails : List (List Piece)) : Option (List (List Piece)) := do
  let rx ← rex w (decide (8 ≤ reg.num)) m.x m.b (reg.needRex || m.needRex)
    (reg.noRex || m.noRex)
  let head := lits (m.addrPre ++ pre ++ rx ++ opc)
  some ((m.body reg.num).flatMap fun body => tails.map fun t => head ++ body ++ t)

/-- Candidate forms of `pre REX esc (opc + reg) tail` (register in the opcode byte). -/
def withOpReg (pre : List UInt8) (w : Bool) (r : RegCode) (opc : Nat)
    (tails : List (List Piece)) (esc : List UInt8 := []) : Option (List (List Piece)) := do
  let rx ← rex w false false (decide (8 ≤ r.num)) r.needRex r.noRex
  let head := lits (pre ++ rx ++ esc ++ [UInt8.ofNat (opc + r.num % 8)])
  some (tails.map (head ++ ·))

/-- Operand-size prefix and REX.W for an operation of width `w` (the default operand size is 32). -/
def opsz : Width → List UInt8 × Bool
  | .W16 => ([0x66], false)
  | .W64 => ([], true)
  | _ => ([], false)

/-- Opcode for byte (`b`) or full width. -/
def byteOr (w : Width) (b full : Nat) : List UInt8 :=
  [UInt8.ofNat (if w = .W8 then b else full)]

/-- Immediate fields of width `w` (16/32 bits; 64-bit operations use a sign-extended imm32). -/
def immFull (w : Width) (e : ConstExpr) : Piece :=
  match w with
  | .W8 => .num e 1 (inSU 8)
  | .W16 => .num e 2 (inSU 16)
  | .W32 => .num e 4 (inSU 32)
  | .W64 => .num e 4 (inS 32)

/-- A sign-extended imm8 for an operation of width `w`: the value, truncated to `w`, must be the
sign extension of its low byte. -/
def immS8 (w : Width) (e : ConstExpr) : Piece :=
  .num e 1 fun v => inS 8 v || (w != .W64 && 2 ^ w.bits - 128 ≤ v && v < 2 ^ w.bits)

/-- imm8 (shift counts, bit offsets, `imul`/`push` imm8 is `immS8`). -/
def imm8 (e : ConstExpr) : Piece := .num e 1 (inSU 8)

/-- Choose the sign-extended-imm8 and full-immediate forms by hint. -/
def immChoice (h : Choice) (short full : Option (List (List Piece))) :
    Option (List (List Piece)) :=
  match h with
  | .auto => some ((short.getD []) ++ (full.getD []))
  | .short => short
  | .long => full

/-! ## Instructions -/

/-- The ALU group (`add or adc sbb and sub xor cmp`): base opcode and `/digit`. -/
def aluOp (d : Nat) {w} (aw : Width) (h : Hint) (dst : RegOrMem w) (src : Operand w) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  let base := d * 8
  match dst, src with
  | .reg a, .regOrMem (.reg b) =>
    if h.swap then withModRM pre W (regCode a) (regMod b) (byteOr w (base + 2) (base + 3)) [[]]
    else withModRM pre W (regCode b) (regMod a) (byteOr w base (base + 1)) [[]]
  | .mem m, .regOrMem (.reg b) =>
    withModRM pre W (regCode b) (← memMod aw h.disp m) (byteOr w base (base + 1)) [[]]
  | .reg a, .regOrMem (.mem m) =>
    withModRM pre W (regCode a) (← memMod aw h.disp m) (byteOr w (base + 2) (base + 3)) [[]]
  | .mem _, .regOrMem (.mem _) => none
  | _, .imm e =>
    let m ← rmMod aw h dst
    let acc : List (List Piece) := match dst with
      | .reg a => if isAcc a && !h.noAcc then
          (match lits (pre ++ (if W then [0x48] else []) ++ byteOr w (base + 4) (base + 5)) with
           | hd => [hd ++ [immFull w e]])
        else []
      | .mem _ => []
    if w = .W8 then
      -- imm8 is the only immediate form of an 8-bit operation, under every hint.
      let gen ← withModRM pre W (digit d) m [0x80] [[immFull w e]]
      some (acc ++ gen)
    else
      let short ← withModRM pre W (digit d) m [0x83] [[immS8 w e]]
      let long ← withModRM pre W (digit d) m [0x81] [[immFull w e]]
      immChoice h.imm (some short) (some (acc ++ long))

/-- `test a, b` (`84`/`85`, `f6 /0`/`f7 /0`, `a8`/`a9`). -/
def testOp {w} (aw : Width) (h : Hint) (a : RegOrMem w) (b : Operand w) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  let op := byteOr w 0x84 0x85
  match a, b with
  | .reg x, .regOrMem (.reg y) =>
    if h.swap then withModRM pre W (regCode x) (regMod y) op [[]]
    else withModRM pre W (regCode y) (regMod x) op [[]]
  | .mem m, .regOrMem (.reg y) => withModRM pre W (regCode y) (← memMod aw h.disp m) op [[]]
  | .reg x, .regOrMem (.mem m) => withModRM pre W (regCode x) (← memMod aw h.disp m) op [[]]
  | .mem _, .regOrMem (.mem _) => none
  | _, .imm e =>
    let acc : List (List Piece) := match a with
      | .reg x => if isAcc x && !h.noAcc then
          [lits (pre ++ (if W then [0x48] else []) ++ byteOr w 0xa8 0xa9) ++ [immFull w e]]
        else []
      | .mem _ => []
    let gen ← withModRM pre W (digit 0) (← rmMod aw h a) (byteOr w 0xf6 0xf7) [[immFull w e]]
    some (acc ++ gen)

/-- `mov`. -/
def movOp {w} (aw : Width) (h : Hint) (d : RegOrMem w) (x : Operand w) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  match d, x with
  | .reg a, .regOrMem (.reg b) =>
    if h.swap then withModRM pre W (regCode a) (regMod b) (byteOr w 0x8a 0x8b) [[]]
    else withModRM pre W (regCode b) (regMod a) (byteOr w 0x88 0x89) [[]]
  | .mem m, .regOrMem (.reg b) =>
    withModRM pre W (regCode b) (← memMod aw h.disp m) (byteOr w 0x88 0x89) [[]]
  | .reg a, .regOrMem (.mem m) =>
    withModRM pre W (regCode a) (← memMod aw h.disp m) (byteOr w 0x8a 0x8b) [[]]
  | .mem _, .regOrMem (.mem _) => none
  | .reg a, .imm e =>
    match w with
    | .W64 =>
      let c7 ← withModRM pre W (digit 0) (regMod a) [0xc7] [[immFull w e]]
      let abs ← withOpReg pre true (regCode a) 0xb8 [[.num e 8 (fun _ => true)]]
      immChoice h.imm (some c7) (some abs)
    | .W8 => withOpReg pre W (regCode a) 0xb0 [[immFull w e]]
    | _ => withOpReg pre W (regCode a) 0xb8 [[immFull w e]]
  | .mem m, .imm e =>
    withModRM pre W (digit 0) (← memMod aw h.disp m) (byteOr w 0xc6 0xc7) [[immFull w e]]

/-- Shift/rotate group 2: `/digit` with count 1, `cl` or imm8. -/
def shiftOp (d : Nat) {w} (aw : Width) (h : Hint) (dst : RegOrMem w) (c : ShiftCountExpr) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  let m ← rmMod aw h dst
  match c with
  | .cl => withModRM pre W (digit d) m (byteOr w 0xd2 0xd3) [[]]
  | .imm8 e =>
    let one ← withModRM pre W (digit d) m (byteOr w 0xd0 0xd1) [[.num e 0 (· == 1)]]
    let ib ← withModRM pre W (digit d) m (byteOr w 0xc0 0xc1) [[imm8 e]]
    immChoice h.imm (some one) (some ib)

/-- `shld`/`shrd` (`0f a4`/`0f a5`, `0f ac`/`0f ad`). -/
def shxdOp (opImm : UInt8) {w} (aw : Width) (h : Hint) (dst : RegOrMem w) (src : Reg w)
    (c : ShiftCountExpr) : Option (List (List Piece)) := do
  if w = .W8 then none
  let (pre, W) := opsz w
  let m ← rmMod aw h dst
  match c with
  | .cl => withModRM pre W (regCode src) m [0x0f, opImm + 1] [[]]
  | .imm8 e => withModRM pre W (regCode src) m [0x0f, opImm] [[imm8 e]]

/-- Unary group 3 / group 4-5 operations on `r/m`. -/
def unaryOp (op8 op : UInt8) (d : Nat) {w} (aw : Width) (h : Hint) (x : RegOrMem w) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  withModRM pre W (digit d) (← rmMod aw h x) [if w = .W8 then op8 else op] [[]]

/-- Branch-offset field `e` (relative to the end of the instruction). -/
def relCands (h : Choice) (short long : List UInt8) (e : ConstExpr) : List (List Piece) :=
  let s := lits short ++ [.num e 1 (inS 8)]
  let l := lits long ++ [.num e 4 (inS 32)]
  match h with
  | .auto => [s, l]
  | .short => [s]
  | .long => [l]

/-- `movzx`/`movsx` (`0f b6`/`0f b7`, `0f be`/`0f bf`, `63`). -/
def movxOp (sign : Bool) {w w'} (aw : Width) (h : Hint) (d : RegOrMem w) (x : RegOrMem w') :
    Option (List (List Piece)) := do
  let .reg a := d | none
  let (pre, W) := opsz w
  let opc ← match w', w with
    | .W8, .W16 | .W8, .W32 | .W8, .W64 => some [0x0f, if sign then 0xbe else 0xb6]
    | .W16, .W32 | .W16, .W64 => some [0x0f, if sign then 0xbf else 0xb7]
    | .W32, .W64 => if sign then some [0x63] else none
    | _, _ => none
  withModRM pre W (regCode a) (← rmMod aw h x) opc [[]]

/-- `imul` with two or three operands (`0f af`, `6b`, `69`). -/
def imulOp {w} (aw : Width) (h : Hint) (d : Option (RegOrMem w)) (a : RegOrMem w)
    (b : Operand w) : Option (List (List Piece)) := do
  if w = .W8 then none
  let (pre, W) := opsz w
  match d, b with
  | none, .regOrMem src =>
    let .reg r := a | none
    withModRM pre W (regCode r) (← rmMod aw h src) [0x0f, 0xaf] [[]]
  | none, .imm e =>
    let .reg r := a | none
    let short ← withModRM pre W (regCode r) (regMod r) [0x6b] [[immS8 w e]]
    let long ← withModRM pre W (regCode r) (regMod r) [0x69] [[immFull w e]]
    immChoice h.imm (some short) (some long)
  | some (.reg r), .imm e =>
    let m ← rmMod aw h a
    let short ← withModRM pre W (regCode r) m [0x6b] [[immS8 w e]]
    let long ← withModRM pre W (regCode r) m [0x69] [[immFull w e]]
    immChoice h.imm (some short) (some long)
  | _, _ => none

/-- `bt`/`bts` (`0f a3`/`0f ab`, `0f ba /4`/`0f ba /5`). -/
def btOp (opReg : UInt8) (d : Nat) {w} (base : Reg w) (off : BitOffset w) :
    Option (List (List Piece)) := do
  if w = .W8 then none
  let (pre, W) := opsz w
  match off with
  | .reg r => withModRM pre W (regCode r) (regMod base) [0x0f, opReg] [[]]
  | .imm e => withModRM pre W (digit d) (regMod base) [0x0f, 0xba] [[imm8 e]]

/-- `btc` with a register destination (`0f bb`, `0f ba /7`); memory destinations and memory
sources are not covered. -/
def btcOp {w} (d : Dst w) (x : Operand w) : Option (List (List Piece)) :=
  match d, x with
  | .reg b, .regOrMem (.reg r) => btOp 0xbb 7 b (.reg r)
  | .reg b, .imm e => btOp 0xbb 7 b (.imm e)
  | _, _ => none

/-- `btc` at any destination (stage T4): a memory destination with a register bit offset
(`0f bb /r`, bit-string addressing) or an immediate one (`0f ba /7 ib`); a register destination
is `btcOp`. A memory source has no encoding (x86 has no `btc r, m`). -/
def btcAnyOp {w} (aw : Width) (h : Hint) (d : Dst w) (x : Operand w) :
    Option (List (List Piece)) := do
  match d, x with
  | .mem m, .regOrMem (.reg r) =>
    if w = .W8 then none
    let (pre, W) := opsz w
    withModRM pre W (regCode r) (← memMod aw h.disp m) [0x0f, 0xbb] [[]]
  | .mem m, .imm e =>
    if w = .W8 then none
    let (pre, W) := opsz w
    withModRM pre W (digit 7) (← memMod aw h.disp m) [0x0f, 0xba] [[imm8 e]]
  | _, _ => btcOp d x
/-- `tzcnt`/`lzcnt`/`popcnt` (`f3 0f bc`/`f3 0f bd`/`f3 0f b8`) and `bsr` (`0f bd`), `r, r/m` at
16, 32 or 64 bits: the operand-size prefix `66` comes before the mandatory `f3` (GNU as and
LLVM MC order). -/
def bitCountOp (mand : List UInt8) (opc : UInt8) {w} (aw : Width) (h : Hint) (d : Reg w)
    (x : RegOrMem w) : Option (List (List Piece)) := do
  if w = .W8 then none
  let (pre, W) := opsz w
  withModRM (pre ++ mand) W (regCode d) (← rmMod aw h x) [0x0f, opc] [[]]

/-- `xchg` with a register operand: `86`/`87 /r` (the register `src` in ModRM.reg and `dst` as
`rm`; under `swap`, for two registers, the other way round, as LLVM MC writes it), and at 16, 32
and 64 bits the accumulator form `90+r` (`66`/`REX.W` as usual) when one operand is the
accumulator, unless `noAcc`. `xchg %eax, %eax` never takes `90`, which is `nop` and would not
clear the upper half of `rax`; `xchg %rax, %rax` is `90` without `REX.W`, as the assemblers write
it. -/
def xchgOp {w} (aw : Width) (h : Hint) (d : RegOrMem w) (s : Reg w) :
    Option (List (List Piece)) := do
  let (pre, W) := opsz w
  let acc : Option (Reg w) := match d with
    | .reg a => if w = .W8 || h.noAcc || (w = .W32 && isAcc a && isAcc s) then none
      else if isAcc a then some s else if isAcc s then some a else none
    | .mem _ => none
  match acc, d with
  | some r, _ => if W && isAcc r then some [lits [0x90]] else withOpReg pre W (regCode r) 0x90 [[]]
  | none, .reg a =>
    if h.swap then withModRM pre W (regCode a) (regMod s) (byteOr w 0x86 0x87) [[]]
    else withModRM pre W (regCode s) (regMod a) (byteOr w 0x86 0x87) [[]]
  | none, .mem m => withModRM pre W (regCode s) (← memMod aw h.disp m) (byteOr w 0x86 0x87) [[]]

/-- `push` (`50+r`, `ff /6`, `6a`, `68`); only 16- and 64-bit operand sizes exist. -/
def pushOp {w} (aw : Width) (h : Hint) (x : Operand w) : Option (List (List Piece)) := do
  let pre ← match w with | .W64 => some [] | .W16 => some [0x66] | _ => none
  match x with
  | .regOrMem (.reg r) => withOpReg pre false (regCode r) 0x50 [[]]
  | .regOrMem (.mem m) => withModRM pre false (digit 6) (← memMod aw h.disp m) [0xff] [[]]
  | .imm e =>
    let short := [lits (pre ++ [0x6a]) ++ [immS8 w e]]
    let long := [lits (pre ++ [0x68]) ++ [if w = .W16 then immFull .W16 e else .num e 4 (inS 32)]]
    immChoice h.imm (some short) (some long)

/-- `pop` (`58+r`, `8f /0`). -/
def popOp {w} (aw : Width) (h : Hint) (d : RegOrMem w) : Option (List (List Piece)) := do
  let pre ← match w with | .W64 => some [] | .W16 => some [0x66] | _ => none
  match d with
  | .reg r => withOpReg pre false (regCode r) 0x58 [[]]
  | .mem m => withModRM pre false (digit 0) (← memMod aw h.disp m) [0x8f] [[]]

/-- Indirect or relative `jmp`/`call`: `ff /d` on `r/m`, or `rel`. -/
def branchOp (d : Nat) (rel : List (List Piece)) (aw : Width) (h : Hint) :
    RelRegOrMem → Option (List (List Piece))
  | .rel _ => some rel
  | .reg r => withModRM [] false (digit d) (regMod r) [0xff] [[]]
  | .mem m => do withModRM [] false (digit d) (← memMod aw h.disp m) [0xff] [[]]

/-- String instructions: `a4`/`a5` (movs), `aa`/`ab` (stos), with `f3` for `rep`. -/
def stringOp (op8 : Nat) (w aw : Width) (h : Hint) (rep : Bool) : Option (List (List Piece)) := do
  let apre ← match aw with | .W64 => some [] | .W32 => some [0x67] | _ => none
  let (pre, W) := opsz w
  let rx ← rex W false false false false false
  let f3 : List UInt8 := if rep then [0xf3] else []
  let legacy := if h.repFirst then f3 ++ pre else pre ++ f3
  some [lits (apre ++ legacy ++ rx ++ byteOr w op8 (op8 + 1))]

/-- Candidate forms of a general-purpose operation, or `none` if it is not covered. -/
def operationForms {w} (aw : Width) (h : Hint) : Operation w → Option (List (List Piece))
  | .mov d x => movOp aw h d x
  | .movsx d x => movxOp true aw h d x
  | .movzx d x => movxOp false aw h d x
  | .push x => pushOp aw h x
  | .pop d => popOp aw h d
  | .setcc cc d => do
    if w ≠ .W8 then none
    withModRM [] false (digit 0) (← rmMod aw h d) [0x0f, UInt8.ofNat (0x90 + ccNum cc)] [[]]
  | .cmovcc cc d x => do
    if w = .W8 then none
    let (pre, W) := opsz w
    withModRM pre W (regCode d) (← rmMod aw h x) [0x0f, UInt8.ofNat (0x40 + ccNum cc)] [[]]
  | .movs rep => stringOp 0xa4 w aw h rep
  | .stos rep => stringOp 0xaa w aw h rep
  | .lea d a => do
    if w = .W8 then none
    let (pre, W) := opsz w
    withModRM pre W (regCode d) (← memMod aw h.disp a) [0x8d] [[]]
  | .add d x => aluOp 0 aw h d x
  | .or d x => aluOp 1 aw h d x
  | .adc d x => aluOp 2 aw h d x
  | .sbb d x => aluOp 3 aw h d x
  | .and d x => aluOp 4 aw h d x
  | .sub d x => aluOp 5 aw h d x
  | .xor d x => aluOp 6 aw h d x
  | .cmp d x => aluOp 7 aw h d x
  | .adcx d x => do
    if w = .W8 || w = .W16 then none
    let (_, W) := opsz w
    withModRM [0x66] W (regCode d) (← rmMod aw h x) [0x0f, 0x38, 0xf6] [[]]
  | .adox d x => do
    if w = .W8 || w = .W16 then none
    let (_, W) := opsz w
    withModRM [0xf3] W (regCode d) (← rmMod aw h x) [0x0f, 0x38, 0xf6] [[]]
  | .inc x => unaryOp 0xfe 0xff 0 aw h x
  | .dec x => unaryOp 0xfe 0xff 1 aw h x
  | .not x => unaryOp 0xf6 0xf7 2 aw h x
  | .neg x => unaryOp 0xf6 0xf7 3 aw h x
  | .mul x => unaryOp 0xf6 0xf7 4 aw h x
  | .imul1 x => unaryOp 0xf6 0xf7 5 aw h x
  | .mulx _ _ _ => none
  | .imul d a b => imulOp aw h d a b
  | .test a b => testOp aw h a b
  | .rol d c => shiftOp 0 aw h d c
  | .ror d c => shiftOp 1 aw h d c
  | .rcl d c => shiftOp 2 aw h d c
  | .rcr d c => shiftOp 3 aw h d c
  | .shl d c => shiftOp 4 aw h d c
  | .shr d c => shiftOp 5 aw h d c
  | .sar d c => shiftOp 7 aw h d c
  | .shld d x c => shxdOp 0xa4 aw h d x c
  | .shrd d x c => shxdOp 0xac aw h d x c
  | .bswap d => do
    if w = .W8 || w = .W16 then none
    withOpReg [] (opsz w).2 (regCode d) 0xc8 [[]] (esc := [0x0f])
  | .bt b o => btOp 0xa3 4 b o
  | .bts b o => btOp 0xab 5 b o
  | .btc d x => btcAnyOp aw h d x
  | .cld => some [lits [0xfc]]
  | .std => some [lits [0xfd]]
  | .jcc cc l =>
    some (relCands h.rel [UInt8.ofNat (0x70 + ccNum cc)] [0x0f, UInt8.ofNat (0x80 + ccNum cc)]
      (.sub (.label l) .after_current_instruction))
  | .jmp t =>
    let rel := match t with | .rel e => relCands h.rel [0xeb] [0xe9] e | _ => []
    branchOp 4 rel aw h t
  | .call t =>
    let rel := match t with | .rel e => [lits [0xe8] ++ [.num e 4 (inS 32)]] | _ => []
    branchOp 2 rel aw h t
  | .ret => some [lits [0xc3]]
  | .nop _ | .nopalign _ _ => none
  -- Operations upstream Kraken added after the fork. The bit counts and `xchg` are encoded here
  -- (stage S1), `btc` above (stage S3); `rorx`/`shlx`/`shrx`/`sarx` are VEX (`Encoder/Vex.lean`).
  | .tzcnt d x => bitCountOp [0xf3] 0xbc aw h d x
  | .lzcnt d x => bitCountOp [0xf3] 0xbd aw h d x
  | .popcnt d x => bitCountOp [0xf3] 0xb8 aw h d x
  | .bsr d x => bitCountOp [] 0xbd aw h d x
  | .xchg d x => xchgOp aw h d x
  | .rorx _ _ _ | .shlx _ _ _ | .shrx _ _ _ | .sarx _ _ _ => none

/-- Bytes of an alignment directive at `addr`: `(-addr) mod a` bytes of padding. With no fill
byte, or fill `0x90` under the GNU style, the padding is NOPs; otherwise it is the fill byte
repeated (LLVM MC treats an explicit `0x90` as data). `a` must be a power of two. -/
def alignBytes (s : NopStyle) (addr : Int64) (a : Nat) (pad : Option Nat) : Option (List UInt8) :=
  if a = 0 || a &&& (a - 1) != 0 then none else
  let n := (a - addr.toBitVec.toNat % a) % a
  match pad, s with
  | none, _ => some (nops s n)
  | some 0x90, .gnu => some (nops s n)
  | some p, _ => if p < 256 then some (List.replicate n (UInt8.ofNat p)) else none

/-- Machine code of `i` at `addr`, before the size check. -/
def encodeAt (L : Labels) (addr : Int64) (h : Hint) : Instr → Option (List UInt8)
  | .regular _ _ (.nop n) => some (nops h.nops n)
  | .regular _ _ (.nopalign a pad) => alignBytes h.nops addr a pad
  | .regular aw _ op => operationForms aw h op >>= firstFit L addr
  | .avx _ _ _ => none

/-- The encoder: `encodeAt`, then the length must equal the layout size `size`. -/
def encode (L : Labels) (addr : Int64) (size : Nat) (h : Hint) (i : Instr) : Option (List UInt8) :=
  match encodeAt L addr h i with
  | some bs => if bs.length = size then some bs else none
  | none => none

end KrakenRefinement.Enc
