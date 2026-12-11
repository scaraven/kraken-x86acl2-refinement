import KrakenRefinement.Encoder.Vex
import Kraken.X64.PrintATT

/-!
# Sweep K: every instruction shape of Kraken's x64 syntax, Kraken executed, bytes for the CPU

`shapes` enumerates the shapes of Kraken's `Operation`/`AvxOperation` syntax: constructor ×
operand width × operand kinds × address size (64, 32) × vector register bank (0-15 or 16-31).
For each shape this program draws `SK_PER` cases (default 40; shapes marked `hot` get
`SK_HOT` × as many, default 5), and for each case:

* builds a start state: 16 general registers (edge values and random; `rsp` inside the data
  region), the six status flags and DF, zmm0-31 from a seed (`zmmState`, the generator of
  `sweep_hw.c`), and the data bytes from a memory seed (`regionBytes`: 8 KiB at `DATA` =
  0x10000000 and 8 KiB at `W4G` = 0xfffff000, around 2^32), plus up to one 8-byte poke (the
  target slot of `jmp`/`call [m]` and `ret`);
* places the instruction so that it ends at `CODE_END` (0x10005000, or 0x110005000 for the
  `rip`-relative address-size-32 cases with the code above 4 GiB), so Kraken's
  `p = [CODE_END - len, CODE_END)` and every rip-relative value depend on `CODE_END` only;
* takes the bytes from the verified encoder `Enc.encodeAtX` (random hint), or, when it returns
  `none`, the AT&T text of Kraken's printer (`ATT:` column; `assemble.py` assembles it with GNU
  as and cross-checks LLVM MC);
* runs Kraken's `Instr.interp` twice, with every `undefined` choice all-zeros and all-ones; the
  second result is printed only if an `undefined` was reached (`=` otherwise), and the checker
  masks whatever differs between the two.

Output (one line per case, tab separated):
  name shape cls bytes codesel rflags zseed mseed gprs pokes kraken0 kraken1
with `kraken` = `ok|rip|flags|gprs|zmm changes|mem changes` in `sweep_hw.c`'s format, or
`fault|reason`.

`SK_CENSUS=1` prints `SK_PER` representative lines per shape instead: name, family, width,
kinds, address size, bank, the byte source of the case (`enc` and the bytes, or `att` and the
text), Kraken's outcome on it, and the case index. `SK_FILTER` keeps shapes whose name contains one of its
comma-separated words; `SK_SHARD`/`SK_NSHARD` split the shapes. Run from the repository root:

  SK_PER=40 timeout 3600 lake env lean test/hw/sweep-k/SweepEmit.lean > WORK/cases.tsv
-/

open Kraken (Labels)
open KrakenRefinement

namespace SK

/-! ## The generator (the same as `sweep_hw.c`) -/

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def fspecial : Array UInt32 := #[
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
  0x7fc12345, 0xffd00001, 0x7f800001, 0xff812345, 0x7fbfffff, 0x00000001, 0x80000001, 0x007fffff,
  0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x33800000, 0x3f800001, 0x4b000001, 0xcb7fffff]

abbrev R := StateM UInt64

def nxtR : R UInt64 := modifyGet fun s => let s := s + 0x9e3779b97f4a7c15; (mix s, s)

def lane32 (sel : UInt64) : R UInt32 := do
  let r ← nxtR
  if sel ≥ 8 && (r &&& 3) != 0 then return fspecial[((r >>> 8) % 24).toNat]!
  return (r >>> 16).toUInt32

def zmmState : R (Array (BitVec 512)) := do
  let mut out := #[]
  for _ in [0:32] do
    let sel := (← nxtR) % 12
    let mut v : Nat := 0
    for j in [0:16] do
      let w ← lane32 sel
      let w : UInt32 := if sel == 0 then 0 else if sel == 1 then 0xffffffff
        else if sel == 2 then w ||| 0x80808080 else if sel == 3 then w &&& 0x0f0f0f0f else w
      v := v + w.toNat * 2 ^ (32 * j)
    out := out.push (BitVec.ofNat 512 v)
  return out

def DATA : Nat := 0x10000000
def DLEN : Nat := 0x2000
def W4G : Nat := 0xfffff000
def WLEN : Nat := 0x2000

def regionBytes : R ByteArray := do
  let sel := (← nxtR) % 12
  let mut b := ByteArray.empty
  for _ in [0:(DLEN + WLEN) / 4] do
    let v ← lane32 sel
    b := ((b.push v.toUInt8).push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8).push
      (v >>> 24).toUInt8
  return b

def byteAddr (j : Nat) : Nat := if j < DLEN then DATA + j else W4G + (j - DLEN)

/-! ## Registers -/

def gprOf (k : Nat) : Reg64 :=
  #[Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15].getD k .rax

def setGpr (r : Reg64s) (k : Nat) (v : UInt64) : Reg64s := r.set64 (gprOf k) (BitVec.ofNat 64 v.toNat)
def getGpr (r : Reg64s) (k : Nat) : UInt64 := (r.get64 (gprOf k)).toNat.toUInt64

def mmOf (k : Nat) : RegMm :=
  #[RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
    .mm27, .mm28, .mm29, .mm30, .mm31].getD k .mm0

/-! ## Case generation state -/

structure St where
  rng : UInt64
  regs : Reg64s := {}
  /-- register writes applied after every other choice (memory operands' base and index) -/
  late : List (Nat × UInt64) := []
  cls : String := "in"
  codeHi : Bool := false
  fix : String := ""
  tgt : Int64 := 0
  pokes : List (Nat × UInt64) := []
  flagsDF : Bool := false

abbrev G := StateM St

def nxt : G UInt64 := modifyGet fun s =>
  let r := s.rng + 0x9e3779b97f4a7c15; (mix r, { s with rng := r })
def rnd (n : Nat) : G Nat := do
  let x ← nxt
  return if n == 0 then 0 else x.toNat % n
def coin (k : Nat) : G Bool := do return (← rnd k) == 0
def pick {α} [Inhabited α] (xs : Array α) : G α := do return xs[← rnd xs.size]!
def setReg (k : Nat) (v : UInt64) : G Unit := modify fun s => { s with regs := setGpr s.regs k v }
def setLate (k : Nat) (v : UInt64) : G Unit := modify fun s => { s with late := s.late ++ [(k, v)] }
def setCls (c : String) : G Unit := modify fun s => { s with cls := c }

def edge64 : Array UInt64 := #[0, 1, 2, 0xffffffffffffffff, 0x8000000000000000,
  0x7fffffffffffffff, 0x80000000, 0x7fffffff, 0xffffffff, 0x100000000, 0x8000, 0x7fff, 0xffff,
  0x80, 0x7f, 0xff, 0xffffffff80000000, 0xffffffffffff8000, 0xffffffffffffff80, 0x3f, 0x40,
  0x1f, 0x20, 0x10, 0x11, 0x41, 0x8, 0x9, 0x21, 0xfffffffffffffffe, 0x00000000ffffff80]

def genVal : G UInt64 := do
  match ← rnd 6 with
  | 0 | 1 => pick edge64
  | 2 => return (← nxt) % 300
  | 3 => return (← nxt) &&& 0xffffffff
  | _ => nxt

def genRegs : G Unit := do
  for k in [0:16] do setReg k (← genVal)
  let sp := DATA + 0x100 + (← rnd 0x1e00)
  let sp := if ← coin 2 then sp / 8 * 8 else sp
  setReg 4 sp.toUInt64

def anyReg : (w : Width) → G (Reg w)
  | .W8 => do
    let hi ← coin 5
    let i ← rnd 16
    if hi then return (#[Reg.ah, .ch, .dh, .bh]).getD (i % 4) .ah else return .low (gprOf i) .W8
  | w => do return .low (gprOf (← rnd 16)) w

/-- Immediates: edge values and random values in the signed range of `min bits 32`. -/
def genImm (w : Width) : G Int64 := do
  let b := min w.bits 32
  let lo : Int := - 2 ^ (b - 1)
  let span := 2 ^ b
  match ← rnd 3 with
  | 0 =>
    let xs : Array Int := #[0, 1, -1, 2, -2, 0x7f, -0x80, 0x7fff, -0x8000, 0x7fffffff, -0x80000000,
      0x40, 0x3f, 0x1f, 0x20, 0x10, 0x55, -0x56]
    let v ← pick xs
    return Int64.ofInt (if v < lo || v ≥ lo + span then lo + ((v - lo) % span) else v)
  | 1 => return Int64.ofInt (lo + (← rnd span.toNat))
  | _ => return Int64.ofInt ((← rnd 256) - 128)

def genCount (w : Width) : G Int64 := do
  if ← coin 2 then
    return Int64.ofNat (← pick #[0, 1, 2, w.bits - 1, w.bits, w.bits + 1, 2 * w.bits - 1, 31, 32,
      33, 63, 64, 65, 127, 128, 255, 7, 8, 9, 15, 16, 17])
  else return Int64.ofInt ((← rnd 256) - (if ← coin 4 then 128 else 0))

def mkAvx (w : AvxWidth) (m : RegMm) : AvxReg w :=
  match w with | .W128 => .xmm m | .W256 => .ymm m | .W512 => .zmm m

/-! ## Memory operands -/

def CODE_LO_END : Nat := 0x10005000
def CODE_HI_END : Nat := 0x110005000

def toU64 (x : Int) : UInt64 := (BitVec.ofInt 64 x).toNat.toUInt64
def s32 (x : Int) : Int := (BitVec.ofInt 32 x).toInt

/-- A memory operand at address size `aw` for an access of `size` bytes that the SDM requires
aligned to `align` (1 = none). The class: `in` (inside the data region, aligned), `mis`
(misaligned, for `align > 1`), `end` (straddles the end of `DATA` into the unmapped guard page),
`w4g` (address size 32 only: inside the region below 2^32, whose addresses have bit 31 set, or
straddling 2^32). The base and index registers are set last (`late`). -/
def genMem (aw : Width) (size align : Nat) (ripOk : Bool := true) : G AddrExpr := do
  let isA32 := aw == .W32
  let c ← rnd 20
  let cls :=
    if c < 2 && align > 1 then "mis"
    else if c < 4 && size ≥ 2 then "end"
    else if c < 7 && isA32 then "w4g"
    else "in"
  let r1 ← rnd 0x100000
  let r2 ← rnd 0x100000
  let straddle ← coin 2
  let target : Nat := match cls with
    | "mis" => DATA + (r1 % ((DLEN - 2 * align) / align)) * align + 1 + r2 % (align - 1)
    | "end" => DATA + DLEN - size + 1 + r2 % (size - 1)
    | "w4g" =>
      if size ≥ 2 && straddle then 0x100000000 - 1 - r2 % (size - 1)
      else W4G + (r1 % ((0x1000 - size) / align + 1)) * align
    | _ => DATA + (r1 % ((DLEN - size) / align + 1)) * align
  setCls cls
  let mode0 ← rnd 8
  -- an absolute address at address size 64 is a sign-extended disp32: below 2^31 only
  let mode := if mode0 == 6 && !isA32 && target ≥ 0x80000000 then 2
    else if mode0 == 4 && !ripOk then 1 else mode0
  let b ← rnd 16
  let x0 ← rnd 16
  let x := if x0 == 4 || x0 == b then (if b == 1 then 2 else 1) else x0
  let si ← rnd 4
  let (sw, s) := (#[(Width.W8, 1), (.W16, 2), (.W32, 4), (.W64, 8)]).getD si (.W8, 1)
  let d8 : Int := ((← rnd 256) : Int) - 128
  let big ← coin 4
  let dbig ← rnd 0x100000000
  let dsmall ← rnd 0x200000
  let d32 : Int := if big then (dbig : Int) - 0x80000000 else (dsmall : Int) - 0x100000
  let neg ← coin 3
  let xv : Int := ((← rnd 0x10000) : Int) - (if neg then 0x10000 else 0)
  let nog ← coin 4
  let gw ← nxt
  let garbage : UInt64 := if isA32 && !nog then gw &&& 0xffffffff00000000 else 0
  let regVal (v : Int) : UInt64 :=
    if isA32 then (toU64 v &&& 0xffffffff) ||| garbage else toU64 v
  let disp (d : Int) : ConstExpr := .int64 (Int64.ofInt (if isA32 then s32 d else d))
  match mode with
  | 0 => setLate b (regVal (target - d8)); return ⟨some (.reg (gprOf b)), none, disp d8⟩
  | 1 => setLate b (regVal (target - d32)); return ⟨some (.reg (gprOf b)), none, disp d32⟩
  | 2 => setLate b (regVal target); return ⟨some (.reg (gprOf b)), none, .int64 0⟩
  | 3 =>
    setLate x (regVal xv); setLate b (regVal (target - d8 - xv * s))
    return ⟨some (.reg (gprOf b)), some ⟨gprOf x, sw⟩, disp d8⟩
  | 4 =>
    if isA32 then
      let hi ← coin 2
      modify fun st => { st with codeHi := hi, fix := "rip32" }
      return ⟨some .rip, none, disp (target - (CODE_LO_END : Int))⟩
    else return ⟨some .rip, none, .int64 (Int64.ofInt (target - CODE_LO_END))⟩
  | 5 =>
    setLate x (regVal xv)
    return ⟨none, some ⟨gprOf x, sw⟩, disp (target - xv * s)⟩
  | 6 =>
    if isA32 then modify fun st => { st with fix := "abs32" }
    return ⟨none, none, disp target⟩
  | _ =>
    setLate x (regVal xv); setLate b (regVal (target - d32 - xv * s))
    return ⟨some (.reg (gprOf b)), some ⟨gprOf x, sw⟩, disp d32⟩

/-! ## Shapes -/

structure Shape where
  name : String
  fam : String
  w : String
  kinds : String
  aw : String := "-"
  bank : String := "-"
  hot : Bool := false
  gen : G Instr

def ws : List Width := [.W8, .W16, .W32, .W64]
def wn (w : Width) : String := s!"W{w.bits}"
def awn (aw : Width) : String := if aw == .W64 then "a64" else "a32"
def aws : List Width := [.W64, .W32]

def rm (w : Width) (aw : Width) (k : Char) : G (RegOrMem w) := do
  if k == 'm' then return .mem (← genMem aw w.bytes 1) else return .reg (← anyReg w)

def opnd (w : Width) (aw : Width) (k : Char) : G (Operand w) := do
  if k == 'i' then return .imm (.int64 (← genImm w)) else return .regOrMem (← rm w aw k)

def gprShape (fam : String) (w : Width) (kinds : String) (aw : Option Width) (gen : Width → G Instr)
    (hot := false) : Shape :=
  let a := aw.getD .W64
  { name := s!"{fam}.{wn w}.{kinds}" ++ (if aw.isSome then s!".{awn a}" else ""),
    fam, w := wn w, kinds, aw := if aw.isSome then awn a else "-", hot, gen := gen a }

/-- The shapes over the operand kinds `kss` (one character per operand: `r` register, `m`
memory, `i` immediate, `c` the count in `cl`), with both address sizes when a kind is `m`. -/
def overKinds (fam : String) (kss : List String) (mk : (w : Width) → Width → String → G (Operation w))
    (widths : List Width := ws) (hot := false) : List Shape :=
  widths.flatMap fun w => kss.flatMap fun ks =>
    if ks.contains 'm' then aws.map fun aw =>
      gprShape fam w ks (some aw) (fun a => return .regular a w (← mk w a ks)) hot
    else [gprShape fam w ks none (fun a => return .regular a w (← mk w a ks)) hot]

def k (ks : String) (i : Nat) : Char := ks.toList.getD i 'r'

instance : Inhabited CondCode := ⟨.o⟩

def condCodes : Array CondCode := #[.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge,
  .le, .g]

def setCl (w : Width) : G Unit := do
  if ← coin 3 then pure () else
  let c ← genCount w
  modify fun st =>
    let v := getGpr st.regs 1
    { st with regs := setGpr st.regs 1 ((v &&& ~~~0xff) ||| (c.toUInt64 &&& 0xff)) }

def count (w : Width) (kc : Char) : G ShiftCountExpr := do
  if kc == 'c' then setCl w; return .cl
  else return .imm8 (.int64 (← genCount w))

def gprShapes : List Shape :=
  let alu (fam : String) (f : {w : Width} → Dst w → Operand w → Operation w) :=
    overKinds fam ["rr", "rm", "ri", "mr", "mi"] fun w a ks => do
      return f (← rm w a (k ks 0)) (← opnd w a (k ks 1))
  let unary (fam : String) (f : {w : Width} → RegOrMem w → Operation w) :=
    overKinds fam ["r", "m"] fun w a ks => do return f (← rm w a (k ks 0))
  let shift (fam : String) (f : {w : Width} → Dst w → ShiftCountExpr → Operation w) :=
    overKinds fam ["rc", "ri", "mc", "mi"] fun w a ks => do
      let d ← rm w a (k ks 0); return f d (← count w (k ks 1))
  let bitc (fam : String) (f : {w : Width} → Reg w → RegOrMem w → Operation w) :=
    overKinds fam ["rr", "rm"] fun w a ks => do return f (← anyReg w) (← rm w a (k ks 1))
  let shx (fam : String) (f : {w : Width} → Reg w → RegOrMem w → Reg w → Operation w) :=
    overKinds fam ["rr", "rm"] fun w a ks => do
      let d ← anyReg w; let s ← rm w a (k ks 1); return f d s (← anyReg w)
  alu "mov" .mov ++ alu "add" .add ++ alu "adc" .adc ++ alu "sub" .sub ++ alu "sbb" .sbb ++
  alu "and" .and ++ alu "or" .or ++ alu "xor" .xor ++
  overKinds "cmp" ["rr", "rm", "ri", "mr", "mi"] (fun w a ks => do
    return .cmp (← rm w a (k ks 0)) (← opnd w a (k ks 1))) ++
  overKinds "test" ["rr", "rm", "ri", "mr", "mi"] (fun w a ks => do
    return .test (← rm w a (k ks 0)) (← opnd w a (k ks 1))) ++
  unary "inc" .inc ++ unary "dec" .dec ++ unary "neg" .neg ++ unary "not" .not ++
  unary "mul" .mul ++ unary "imul1" .imul1 ++
  -- movsx/movzx: destination width w, source width w' (both in the name)
  (ws.flatMap fun w' =>
    overKinds s!"movsx{w'.bits}" ["rr", "rm", "mr"] (fun w a ks => do
      return .movsx (← rm w a (k ks 0)) (← rm w' a (k ks 1))) ++
    overKinds s!"movzx{w'.bits}" ["rr", "rm", "mr"] (fun w a ks => do
      return .movzx (← rm w a (k ks 0)) (← rm w' a (k ks 1)))) ++
  overKinds "push" ["r", "m", "i"] (fun w a ks => do return .push (← opnd w a (k ks 0))) ++
  overKinds "pop" ["r", "m"] (fun w a ks => do return .pop (← rm w a (k ks 0))) ++
  overKinds "setcc" ["r", "m"] (fun w a ks => do
    return .setcc (← pick condCodes) (← rm w a (k ks 0))) ++
  overKinds "cmovcc" ["rr", "rm"] (fun w a ks => do
    return .cmovcc (← pick condCodes) (← anyReg w) (← rm w a (k ks 1))) ++
  overKinds "lea" ["rm"] (fun w a _ => do return .lea (← anyReg w) (← genMem a 1 1)) ++
  overKinds "adcx" ["rr", "rm"] (fun w a ks => do return .adcx (← anyReg w) (← rm w a (k ks 1))) ++
  overKinds "adox" ["rr", "rm"] (fun w a ks => do return .adox (← anyReg w) (← rm w a (k ks 1))) ++
  overKinds "mulx" ["rrr", "rrm"] (fun w a ks => do
    let hi ← anyReg w; let lo ← anyReg w; return .mulx hi lo (← rm w a (k ks 2))) ++
  overKinds "imul" ["rr", "rm", "ri", "rri", "rmi", "mr", "mi", "rrr"] (fun w a ks => do
    match ks with
    | "rr" | "rm" | "ri" | "mr" | "mi" =>
      return .imul none (← rm w a (k ks 0)) (← opnd w a (k ks 1))
    | _ => return .imul (some (.reg (← anyReg w))) (← rm w a (k ks 1)) (← opnd w a (k ks 2))) ++
  shift "shl" .shl ++ shift "shr" .shr ++ shift "sar" .sar ++ shift "rol" .rol ++
  shift "ror" .ror ++ shift "rcl" .rcl ++ shift "rcr" .rcr ++
  overKinds "shld" ["rc", "ri", "mc", "mi"] (fun w a ks => do
    let d ← rm w a (k ks 0); let s ← anyReg w; return .shld d s (← count w (k ks 1))) ++
  overKinds "shrd" ["rc", "ri", "mc", "mi"] (fun w a ks => do
    let d ← rm w a (k ks 0); let s ← anyReg w; return .shrd d s (← count w (k ks 1))) ++
  overKinds "bswap" ["r"] (fun w _ _ => do return .bswap (← anyReg w)) ++
  bitc "tzcnt" .tzcnt ++ bitc "lzcnt" .lzcnt ++ bitc "bsr" .bsr ++ bitc "popcnt" .popcnt ++
  overKinds "btc" ["rr", "ri", "mr", "mi", "rm"] (fun w a ks => do
    match ks with
    | "mr" =>
      -- the offset register: a signed bit offset that keeps the word inside the region
      let o ← anyReg w
      let m ← genMem a w.bytes 1
      let off : Int := ((← rnd 2048) : Int) - 1024
      modify fun st => { st with regs := st.regs.set o (BitVec.ofInt w.bits off) }
      return .btc (.mem m) (.reg o)
    | _ => return .btc (← rm w a (k ks 0)) (← opnd w a (k ks 1))) ++
  overKinds "xchg" ["rr", "mr"] (fun w a ks => do return .xchg (← rm w a (k ks 0)) (← anyReg w)) ++
  overKinds "rorx" ["rr", "rm"] (fun w a ks => do
    return .rorx (← anyReg w) (← rm w a (k ks 1)) (.int64 (← genCount w))) ++
  shx "shlx" .shlx ++ shx "shrx" .shrx ++ shx "sarx" .sarx ++
  overKinds "bt" ["rr", "ri"] (fun w _ ks => do
    let b ← anyReg w
    let c ← genCount w
    let o ← anyReg w
    return .bt b (if k ks 1 == 'i' then .imm (.int64 c) else .reg o)) ++
  overKinds "bts" ["rr", "ri"] (fun w _ ks => do
    let b ← anyReg w
    let c ← genCount w
    let o ← anyReg w
    return .bts b (if k ks 1 == 'i' then .imm (.int64 c) else .reg o)) ++
  overKinds "cld" ["-"] (fun _ _ _ => return .cld) ++
  overKinds "std" ["-"] (fun _ _ _ => return .std) ++
  overKinds "jcc" ["l"] (fun _ _ _ => do
    let t ← pick #[DATA + 0x800, 0x20000000, DATA + 0x1ffc]
    modify fun st => { st with tgt := Int64.ofNat t }
    return .jcc (← pick condCodes) "T") ++
  -- jmp/call: the target is non-executable data or unmapped, so the CPU stops on the fetch there
  overKinds "jmp" ["l", "r", "m"] (fun _ a ks => do return .jmp (← branchTgt a ks)) ++
  overKinds "call" ["l", "r", "m"] (fun _ a ks => do return .call (← branchTgt a ks)) ++
  overKinds "ret" ["-"] (fun _ _ _ => do
    let t ← pick #[DATA + 0x800, 0x20000000, DATA + 0x1ffc, 0x7ffffffff000]
    modify fun st => { st with pokes := [((getGpr st.regs 4).toNat, t.toUInt64)] }
    return .ret) ++
  ((List.range 15).map fun n => gprShape "nop" .W64 s!"n{n+1}" none (fun a =>
    return .regular a .W64 (.nop (n + 1)))) ++
  overKinds "movs" ["s", "rep"] (fun w a ks => do strings w a; return .movs (ks == "rep"))
    (hot := true) ++
  overKinds "stos" ["s", "rep"] (fun w a ks => do strings w a; return .stos (ks == "rep"))
    (hot := true)
where
  branchTgt (a : Width) (ks : String) : G RelRegOrMem := do
    let t ← pick #[DATA + 0x800, 0x20000000, DATA + 0x1ffc, 0x7ffffffff000]
    match ks with
    | "l" =>
      -- a target rel32 reaches (the encoder has no other form; the printer prints a bare
      -- number, which GNU as reads as an absolute address, so no printer-path bytes)
      let t := if t ≥ 0x80000000 then DATA + 0x800 else t
      return .rel (.int64 (Int64.ofInt ((t : Int) - CODE_LO_END)))
    | "r" =>
      let r ← rnd 16
      modify fun st => { st with late := st.late ++ [(r, t.toUInt64)] }
      return .reg (.low (gprOf r) .W64)
    | _ =>
      let m ← genMem a 8 1
      -- the slot is written after the operand's registers are known (`pokeSlot`)
      modify fun st => { st with fix := st.fix ++ s!";slot{t}" }
      return .mem m
  /-- String operations: count and pointers near the data region, DF either way. -/
  strings (w : Width) (a : Width) : G Unit := do
    modify fun st => { st with flagsDF := true }
    let n ← pick #[0, 1, 2, 3, 7, 17, 64]
    let bc ← coin 2
    let bw ← nxt
    let bump : UInt64 := if a == .W32 && bc then bw &&& 0xffffffff00000000 else 0
    let ptr : G UInt64 := do
      let wrap ← coin 4
      let r ← rnd 8
      let q ← rnd (DLEN - 0x400)
      if a == .W32 && wrap then return (0x100000000 - 8 * (1 + r)).toUInt64 ||| bump
      return (DATA + 0x200 + q).toUInt64 ||| bump
    setReg 1 (n.toUInt64 ||| bump)
    setReg 6 (← ptr)
    setReg 7 (← ptr)
    -- rcx = 0 at address size 32 is Kraken's `undefined` case; any upper half
    let _ := w

/-! AVX shapes -/

def avxRm (w : AvxWidth) (aw : Width) (kc : Char) (align : Nat) (reg : G Nat) :
    G (AvxRegOrMem w) := do
  if kc == 'm' then return .mem (← genMem aw w.bytes align)
  else return .avx (mkAvx w (mmOf (← reg)))

def avxShapes : List Shape :=
  let widths : List AvxWidth := [.W128, .W256, .W512]
  let banks : List String := ["lo", "hi"]
  -- `reg` draws the first register: 0-15 in bank `lo`, 16-31 in bank `hi`; `oth` the others:
  -- 0-15 in bank `lo`, 0-31 in bank `hi`
  let mk (fam : String) (kss : List String)
      (f : (w : AvxWidth) → String → G Nat → G Nat → Width → G (AvxOperation w))
      (hot := false) : List Shape :=
    widths.flatMap fun w => banks.flatMap fun bank => kss.flatMap fun ks =>
      let one (aw : Option Width) : Shape :=
        let a := aw.getD .W64
        { name := s!"{fam}.W{w.bits}.{ks}" ++ (if aw.isSome then s!".{awn a}" else "") ++ s!".{bank}",
          fam, w := s!"W{w.bits}", kinds := ks, aw := if aw.isSome then awn a else "-", bank, hot,
          gen := do
            let reg : G Nat := if bank == "lo" then rnd 16 else do return 16 + (← rnd 16)
            let oth : G Nat := if bank == "lo" then rnd 16 else rnd 32
            return .avx a w (← f w ks reg oth a) }
      if ks.contains 'm' then aws.map (fun aw => one (some aw)) else [one none]
  let mv (fam : String) (ctor : {w : AvxWidth} → AvxDst w → AvxRegOrMem w → AvxOperation w)
      (al : AvxWidth → Nat) (hot := true) :=
    mk fam ["rr", "rm", "mr"] (fun w ks reg oth a => do
      match ks with
      | "rm" => let d ← reg; return ctor (.avx (mkAvx w (mmOf d))) (← avxRm w a 'm' (al w) oth)
      | "mr" => let s ← reg; return ctor (← avxRm w a 'm' (al w) oth) (.avx (mkAvx w (mmOf s)))
      | _ => let d ← reg; let s ← oth; return ctor (.avx (mkAvx w (mmOf d))) (.avx (mkAvx w (mmOf s))))
      hot
  let two (fam : String) (ctor : {w : AvxWidth} → AvxDst w → AvxRegOrMem w → AvxOperation w)
      (al : AvxWidth → Nat) (hot := true) :=
    mk fam ["rr", "rm"] (fun w ks reg oth a => do
      let d ← reg
      let s ← avxRm w a (k ks 1) (al w) oth
      return ctor (.avx (mkAvx w (mmOf d))) s) hot
  let twoI (fam : String) (ctor : {w : AvxWidth} → AvxDst w → AvxRegOrMem w → ConstExpr → AvxOperation w)
      (al : AvxWidth → Nat) (hot := true) :=
    mk fam ["rri", "rmi"] (fun w ks reg oth a => do
      let d ← reg
      let s ← avxRm w a (k ks 1) (al w) oth
      return ctor (.avx (mkAvx w (mmOf d))) s (.int64 (Int64.ofNat (← rnd 256)))) hot
  let a16 : AvxWidth → Nat := fun _ => 16
  let aW : AvxWidth → Nat := fun w => w.bytes
  let a1 : AvxWidth → Nat := fun _ => 1
  mv "movups" .movups a1 ++ mv "vmovups" .vmovups a1 ++ mv "movaps" .movaps aW ++
  mv "vmovaps" .vmovaps aW ++ mv "vmovdqa" .vmovdqa aW ++ mv "movdqu" .movdqu a1 ++
  mv "movdqa" .movdqa aW ++ mv "vmovdqu" .vmovdqu a1 ++ mv "vmovdqu32" .vmovdqu32 a1 ++
  mv "vmovdqa32" .vmovdqa32 aW ++
  two "subps" .subps a16 ++ two "addps" .addps a16 ++ two "paddd" .paddd a16 ++
  two "pshufb" .pshufb a16 ++ two "sha256rnds2" .sha256rnds2 a16 ++
  two "sha256msg1" .sha256msg1 a16 ++ two "sha256msg2" .sha256msg2 a16 ++
  twoI "pshufd" .pshufd a16 ++ twoI "palignr" .palignr a16 ++ twoI "pblendw" .pblendw a16 ++
  twoI "vprord" .vprord a1 ++ twoI "vpsrld" .vpsrld a1 ++
  mk "vpaddd" ["rrr", "rrm"] (fun w ks reg oth a => do
    let d ← reg; let s1 ← oth
    let s2 ← avxRm w a (k ks 2) 1 oth
    return .vpaddd (.avx (mkAvx w (mmOf d))) (.avx (mkAvx w (mmOf s1))) s2) true ++
  mk "vpternlogd" ["rrri", "rrmi"] (fun w ks reg oth a => do
    let d ← reg; let s1 ← oth
    let s2 ← avxRm w a (k ks 2) 1 oth
    return .vpternlogd (.avx (mkAvx w (mmOf d))) (.avx (mkAvx w (mmOf s1))) s2
      (.int64 (Int64.ofNat (← rnd 256)))) true ++
  ([Width.W8, .W16, .W32, .W64].flatMap fun n =>
    mk s!"vmovIn{n.bits}" ["rr", "rm"] (fun w ks reg _ a => do
      let d ← reg
      let s : RegOrMem n ← if k ks 1 == 'm' then pure (.mem (← genMem a n.bytes 1))
        else pure (.reg (← anyReg n))
      return .vmovIn n (mkAvx w (mmOf d)) s) true ++
    mk s!"vmovOut{n.bits}" ["rr", "mr"] (fun w ks reg _ a => do
      let s ← reg
      let d : RegOrMem n ← if k ks 0 == 'm' then pure (.mem (← genMem a n.bytes 1))
        else pure (.reg (← anyReg n))
      return .vmovOut n d (mkAvx w (mmOf s))) true) ++
  mk "vmovq" ["rr"] (fun w _ reg oth _ => do
    let d ← reg; let s ← oth
    return .vmovq (mkAvx w (mmOf d)) (mkAvx w (mmOf s))) true ++
  (widths.map fun aw => vz aw)
where
  vz (aw : AvxWidth) : Shape :=
    { name := s!"vzeroupper.W{aw.bits}", fam := "vzeroupper", w := s!"W{aw.bits}", kinds := "-", hot := true, gen := (return .avx .W64 aw .vzeroupper : G Instr) }

def shapes : List Shape := gprShapes ++ avxShapes

/-! ## Running Kraken -/

inductive KOut | ok (d : MachineData) (pc : Int64) | fault (s : String)
instance : Inhabited KOut := ⟨.fault ""⟩

partial def drive (h : UInt64) : Effects → KOut × Bool
  | .done s => (.ok s.data s.pc, false)
  | .require_read_access _ k => drive h (k ())
  | .require_write_access _ k => drive h (k ())
  | .require_exec_access _ k => drive h (k ())
  | .unimplemented m => (.fault s!"unimplemented:{m}", false)
  | .gp_unaligned a w => (.fault s!"gp_unaligned:{a.toNat}:{w}", false)
  | .nonmem_load _ a _ _ => (.fault s!"nonmem_load:{a.toNat}", false)
  | .nonmem_store _ a _ _ => (.fault s!"nonmem_store:{a.toNat}", false)
  | @Effects.undefined _ t cont => ((drive h (cont (t.from_hash h))).1, true)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def hexN (v : Nat) (digits : Nat) : String :=
  let s := hex v
  String.ofList (List.replicate (digits - s.length) '0') ++ s
def hexBytes (bs : List UInt8) : String := String.join (bs.map fun b => hexN b.toNat 2)

def flagsOf (st : StatusFlags) (df : Bool) : Nat :=
  (if st.cf then 1 else 0) + (if st.pf then 4 else 0) + (if st.af then 0x10 else 0) +
  (if st.zf then 0x40 else 0) + (if st.sf then 0x80 else 0) + (if df then 0x400 else 0) +
  (if st.of then 0x800 else 0)

def gprsStr (r : Reg64s) : String := ",".intercalate ((List.range 16).map fun k => hex (getGpr r k).toNat)

def render (z0 : Array (BitVec 512)) (m0 : ByteArray) : KOut → String
  | .fault s => s!"fault|{s}"
  | .ok d pc =>
    let zs := (List.range 32).filterMap fun k =>
      let v := d.zmms.get512 (mmOf k)
      if v == z0[k]! then none else some s!"{k}={hexN v.toNat 128}"
    let ms := (List.range (DLEN + WLEN)).filterMap fun j =>
      let a := byteAddr j
      let b := (d.dmem[BitVec.ofNat 64 a]?).getD 0
      if b == m0.get! j then none else some s!"{hex a}={hexN b.toNat 2}"
    let zs := if zs.isEmpty then "-" else ",".intercalate zs
    let ms := if ms.isEmpty then "-" else ",".intercalate ms
    s!"ok|{hex pc.toBitVec.toNat}|{hex (flagsOf d.status d.df)}|{gprsStr d.regs}|{zs}|{ms}"

/-! ## Cases -/

def withPokes (m : DataMem) (pokes : List (Nat × UInt64)) : DataMem :=
  pokes.foldl (fun m (a, v) => (List.range 8).foldl (fun m j =>
    m.insert (BitVec.ofNat 64 (a + j)) (v >>> (8 * j).toUInt64).toUInt8) m) m

def pokeStr (pokes : List (Nat × UInt64)) : String :=
  if pokes.isEmpty then "-" else ",".intercalate (pokes.map fun (a, v) => s!"{hex a}={hex v.toNat}")

/-- The AT&T text of Kraken's printer, with the two address-size-32 fixes GNU as needs: `%eip`
for a `rip` base and `addr32` for an absolute address. -/
def attText (i : Instr) (fix : String) : String :=
  let t := Kraken.X64.ATT.instr i
  let t := if (fix.splitOn "rip32").length > 1 then t.replace "(%rip)" "(%eip)" else t
  if (fix.splitOn "abs32").length > 1 then "addr32 " ++ t else t

@[instance_reducible] def labelsFor (tgt : Int64) : Labels := ⟨fun l => if l == "T" then some tgt else some 0, fun _ => some 0⟩

def encodeEnd (L : Labels) (codeEnd : Nat) (h : Enc.HintX) (i : Instr) : Option (List UInt8) := do
  let bs ← Enc.encodeAtX L (Int64.ofNat (codeEnd - 16)) h i
  let bs2 ← Enc.encodeAtX L (Int64.ofNat (codeEnd - bs.length)) h i
  if bs2.length == bs.length then some bs2 else
  let bs3 ← Enc.encodeAtX L (Int64.ofNat (codeEnd - bs2.length)) h i
  if bs3.length == bs2.length then some bs3 else none

structure Mems where
  cache : Std.HashMap UInt64 (ByteArray × DataMem) := {}

def memFor (ref : IO.Ref Mems) (seed : UInt64) : IO (ByteArray × DataMem) := do
  if let some v := (← ref.get).cache[seed]? then return v
  let bs := (regionBytes.run seed).1
  let m : DataMem := (List.range (DLEN + WLEN)).foldl (fun m j =>
    m.insert (BitVec.ofNat 64 (byteAddr j)) (bs.get! j)) ∅
  ref.modify fun c => { cache := c.cache.insert seed (bs, m) }
  return (bs, m)

def genHint : G Enc.HintX := do
  let ch ← pick #[Enc.Choice.auto, .auto, .short, .long]
  return ({ disp := ch, imm := (← pick #[Enc.Choice.auto, .auto, .long]),
            swap := ← coin 3, noAcc := ← coin 3, repFirst := ← coin 2 },
          { vex3 := ← coin 4 })

/-- One case of shape `sh` from generator seed `seed`. -/
def runCase (ref : IO.Ref Mems) (sh : Shape) (idx : Nat) (seed : UInt64) (census : Bool) :
    IO Unit := do
  let gen : G (Instr × Enc.HintX × UInt64 × UInt64 × Nat) := do
    genRegs
    let i ← sh.gen
    let h ← genHint
    let zs ← nxt
    let ms := 0x5eed0000 + (← rnd 48).toUInt64
    let df ← coin 2
    let mut fl : Nat := 0
    for (bit, _) in [(1, 0), (4, 0), (0x10, 0), (0x40, 0), (0x80, 0), (0x800, 0)] do
      if ← coin 2 then fl := fl + bit
    let st ← get
    let c4 ← coin 4
    return (i, h, zs, ms, fl + (if df && (st.flagsDF || c4) then 0x400 else 0))
  let ((ins, h, zs, ms, fl), st) := gen.run { rng := seed }
  let regs := st.late.foldl (fun r (k, v) => setGpr r k v) st.regs
  -- the `jmp`/`call [m]` slot: its address is known once the registers are
  let (fix, pokes) := match (st.fix.splitOn ";slot").drop 1 |>.head? with
    | some tStr =>
      let t := tStr.toNat!
      let slot : Option Nat := match ins with
        | .regular aw _ (.jmp (.mem a)) | .regular aw _ (.call (.mem a)) =>
          letI : Labels := labelsFor 0
          letI : AddressSize := ⟨aw⟩
          let codeEnd := if st.codeHi then CODE_HI_END else CODE_LO_END
          some ((a.interp regs ⟨Int64.ofNat (codeEnd - 1), Int64.ofNat codeEnd⟩).zeroExtend 64).toNat
        | _ => none
      ((st.fix.splitOn ";slot").head!, match slot with
        | some s => if s + 8 ≤ DATA + DLEN && s ≥ DATA || (s ≥ W4G && s + 8 ≤ W4G + WLEN) then
            [(s, t.toUInt64)] else []
        | none => [])
    | none => (st.fix, st.pokes)
  let codeEnd := if st.codeHi then CODE_HI_END else CODE_LO_END
  let L := labelsFor st.tgt
  let bytes := (encodeEnd L codeEnd h ins).or (encodeEnd L codeEnd default ins)
  let isRel := match ins with
    | .regular _ _ (.jmp (.rel _)) | .regular _ _ (.call (.rel _)) | .regular _ _ (.jcc ..) => true
    | _ => false
  let bcol := match bytes with
    | some bs => hexBytes bs
    | none => if isRel then "NOBYTES" else "ATT:" ++ attText ins fix
  let len := match bytes with | some bs => bs.length | none => 1
  let (m0b, m0) ← memFor ref ms
  let z0 := (zmmState.run zs).1
  let mut zr : RegZmms := {}
  for j in [0:32] do zr := zr.set512 (mmOf j) z0[j]!
  let status : StatusFlags := ⟨fl &&& 1 != 0, fl &&& 4 != 0, fl &&& 0x10 != 0, fl &&& 0x40 != 0,
    fl &&& 0x80 != 0, fl &&& 0x800 != 0⟩
  let dfv : Bool := fl &&& 0x400 != 0
  let d : MachineData := { regs := regs, zmms := zr, status := status, df := dfv, dmem := withPokes m0 pokes }
  -- the pokes are part of the start image the checker compares against
  let m0b := pokes.foldl (fun b (a, v) => (List.range 8).foldl (fun b j =>
    let addr := a + j
    let idx := if addr ≥ W4G then addr - W4G + DLEN else addr - DATA
    b.set! idx (v >>> (8 * j).toUInt64).toUInt8) b) m0b
  let p : Std.Rco Int64 := ⟨Int64.ofNat (codeEnd - len), Int64.ofNat codeEnd⟩
  let run (hh : UInt64) : KOut × Bool :=
    letI : Labels := L
    drive hh (ins.interp d p (fun d' => Effects.done ⟨d', Int64.ofNat codeEnd⟩)
      (fun pc d' => Effects.done ⟨d', pc⟩))
  let (k0, u0) := run 0
  let r0 := render z0 m0b k0
  if census then
    let src := match bytes with | some bs => s!"enc\t{hexBytes bs}" | none => s!"att\t{attText ins fix}"
    let kst := match k0 with | .ok .. => (if u0 then "steps-undef" else "steps") | .fault s => s
    IO.println s!"{sh.name}\t{sh.fam}\t{sh.w}\t{sh.kinds}\t{sh.aw}\t{sh.bank}\t{src}\t{kst}\t{idx}"
    return
  let r1 := if u0 then render z0 m0b (run 0xffffffffffffffff).1 else "="
  IO.println s!"{sh.name}#{idx}\t{sh.name}\t{st.cls}\t{bcol}\t{if st.codeHi then 1 else 0}\t\
    {hex fl}\t{hex zs.toNat}\t{hex ms.toNat}\t{gprsStr regs}\t{pokeStr pokes}\t{r0}\t{r1}"

def main : IO Unit := do
  let per := ((← IO.getEnv "SK_PER").bind String.toNat?).getD 40
  let hot := ((← IO.getEnv "SK_HOT").bind String.toNat?).getD 5
  let census := (← IO.getEnv "SK_CENSUS").isSome
  let shard := ((← IO.getEnv "SK_SHARD").bind String.toNat?).getD 0
  let nshard := ((← IO.getEnv "SK_NSHARD").bind String.toNat?).getD 1
  let filt := ((← IO.getEnv "SK_FILTER").map (·.splitOn ",")).getD []
  -- SK_SKIPFILE: shapes with no bytes at all (census: no encoder bytes and no assembler accepts
  -- the printer's text for any of its representatives), one name per line
  let skipF ← IO.getEnv "SK_SKIPFILE"
  let skipL : Array String ← match skipF with
    | some f => IO.FS.lines f
    | none => pure #[]
  let skip : Std.HashSet String := Std.HashSet.ofList skipL.toList
  let ref ← IO.mkRef ({} : Mems)
  let mut si := 0
  for sh in shapes do
    si := si + 1
    if si % nshard != shard then continue
    if !filt.isEmpty && !filt.any (fun f => (sh.name.splitOn f).length > 1) then continue
    if !census && skip.contains sh.name then continue
    let n := if census then per else if sh.hot then per * hot else per
    for j in [0:n] do
      let seed := mix (mix (hash sh.name) + j.toUInt64)
      runCase ref sh j seed census

end SK

#eval SK.main
