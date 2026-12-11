import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs
import KrakenRefinement.Encoder.Vex

/-!
Round 4 stage P3: hardware cases for the memory forms with hand-written semantics.

The U2 harness (`test/hw/u2/EmitU2.lean`) with a data region. For every form this program draws
`HW_PER` cases (default 1000): the start state of the case seed (`startState`, the generator of
`p3_hw.c`: zmm0-31, the 16 general registers and the 512 data bytes at `DATA = 0x10000e00`,
which end on the 4 KiB page boundary `0x10001000`; the next page is unmapped), an operand shape,
a target address, and an immediate (the first 256 cases of an immediate form take every
immediate). The base (and index) register is then set so that the operand's effective address is
the target; the last column gives the general registers after that, which `p3_hw.c` loads. The bytes are `Enc.encodeAtX`'s at `pc0 = CODE = 0x10004000`; hint `disp` (32-bit
displacement where 8 bits would do) every fourth case, `vex3` every fifth.

Shapes (`shape` = case index mod 8): 0 `[b + d8]`, 1 `[b + d32]`, 2 `[b]` (the base cycles
through all 16 registers, so `rsp`/`r12` take a SIB byte and `rbp`/`r13` a zero `disp8`), 3
`[b + x*s + d8]`, 4 `[rip + d32]`, 5 `[x*s + d32]` (no base), 6 `[d32]` (absolute), 7
`[b + x*s + d32]`. Targets: inside the region and, for the forms the SDM requires aligned, 16-byte
aligned; every tenth case is a probe: for an aligned form a misaligned address inside the region
(class `mis`), for the others an access that straddles the region's end into the unmapped page
(class `end`).

For each case it runs Kraken (one `Instr.interp` step) and the model with manual semantics (one
`xstepM` step on `buildσ` of the same state with the region in memory, and whether `xstep` alone
fails), and prints

  name \t seed \t bytes \t class \t Kraken (hash of registers and region, or `fault`) \t manual \t
  model \t the 16 general registers of the start state (hex, encoding order)

`manual` is `ok` when `xstepM` reached Kraken's registers, region bytes, rip and rflags, `fault`
when both fail, and otherwise says what differs. `p3_hw.c` runs the same bytes on this CPU;
`check_p3.py` compares. Run from the repository root:

  HW_PER=1000 timeout 3600 lake env lean test/hw/r4-P3/EmitP3.lean > WORK/cases.tsv
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Manual Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out

def CODE : Nat := 0x10004000
def DATA : Nat := 0x10000e00
def DLEN : Nat := 512

/-! ## The start state (the same generator as `p3_hw.c`) -/

def next (s : UInt64) : UInt64 × UInt64 := let s := s + 0x9e3779b97f4a7c15; (mix s, s)

def mmOf (k : Nat) : RegMm :=
  #[RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
    .mm27, .mm28, .mm29, .mm30, .mm31].getD k .mm0

def gprOf (k : Nat) : Reg64 := Model.regOfIdx (BitVec.ofNat 4 k)

def setGpr (r : Reg64s) (k : Nat) (v : UInt64) : Reg64s :=
  match gprOf k with
  | .rax => { r with rax := v } | .rcx => { r with rcx := v } | .rdx => { r with rdx := v }
  | .rbx => { r with rbx := v } | .rsp => { r with rsp := v } | .rbp => { r with rbp := v }
  | .rsi => { r with rsi := v } | .rdi => { r with rdi := v } | .r8 => { r with r8 := v }
  | .r9 => { r with r9 := v } | .r10 => { r with r10 := v } | .r11 => { r with r11 := v }
  | .r12 => { r with r12 := v } | .r13 => { r with r13 := v } | .r14 => { r with r14 := v }
  | .r15 => { r with r15 := v }

/-- As `EmitU2.startState`, then the region: byte `j` is the low byte of `next` (one draw per
byte). -/
def startRegs (seed : UInt64) : MachineData × UInt64 := Id.run do
  let mut s := seed
  let mut z : RegZmms := {}
  for k in List.range 32 do
    let (sel, s1) := next s
    s := s1
    let mut v : Nat := 0
    for j in List.range 8 do
      let (w, s2) := next s
      s := s2
      let w : UInt64 := match sel % 8 with
        | 0 => 0 | 1 => 0xffffffffffffffff | 2 => w ||| 0x8080808080808080
        | 3 => w &&& 0x0f0f0f0f0f0f0f0f | _ => w
      v := v + w.toNat * 2 ^ (64 * j)
    z := z.set512 (mmOf k) (BitVec.ofNat 512 v)
  let mut r : Reg64s := {}
  for k in List.range 16 do
    let (sel, s1) := next s
    let (x, s2) := next s1
    s := s2
    r := setGpr r k (match sel % 4 with
      | 0 => x &&& 0xffffffff | 1 => x ||| 0x80000000 | _ => x)
  return ({ regs := r, zmms := z }, s)

def regionBytes (s : UInt64) : List UInt8 := Id.run do
  let mut s := s
  let mut out : Array UInt8 := #[]
  for _ in List.range DLEN do
    let (x, s') := next s
    s := s'
    out := out.push x.toUInt8
  return out.toList

def withRegion (d : MachineData) (bs : List UInt8) : MachineData :=
  { d with dmem := (List.range DLEN).foldl (fun m j =>
      m.insert (BitVec.ofNat 64 (DATA + j)) (bs.getD j 0)) d.dmem }

/-! ## Hash and output -/

def fnv (h : UInt64) (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) h

def le (v : Nat) (n : Nat) : List UInt8 := (List.range n).map fun j => (v / 2 ^ (8 * j)).toUInt8

/-- FNV-1a over zmm0..31, the 16 general registers, then the region bytes. -/
def hashAll (Z : Nat → BitVec 512) (G : Nat → BitVec 64) (D : Nat → UInt8) : UInt64 :=
  let h := (List.range 32).foldl (fun h k => fnv h (le (Z k).toNat 64)) 0xcbf29ce484222325
  let h := (List.range 16).foldl (fun h k => fnv h (le (G k).toNat 8)) h
  fnv h ((List.range DLEN).map D)

def hexN (v : Nat) (digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (digits - s.length) '0') ++ s

def hexBytes (bs : List UInt8) : String := String.join (bs.map fun b => hexN b.toNat 2)

/-! ## Running a case -/

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

def kraken (i : Instr) (d : MachineData) (len : Nat) : Except String MachineData :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  let p : Std.Rco Int64 := ⟨Int64.ofNat CODE, Int64.ofNat (CODE + len)⟩
  (·.data) <$> drive (i.interp d p (fun d' => Effects.done ⟨d', Int64.ofNat (CODE + len)⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

def runCase [SailChoice] (c : SailChoice.src.α) (name cls : String) (seed : UInt64)
    (d : MachineData) (i : Instr) (h : Enc.HintX) : IO Unit := do
  let some bs := Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ (Int64.ofNat CODE) h i
    | IO.println s!"{name}\tNOENC"
  let s : MachineState := ⟨d, Int64.ofNat CODE⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (CODE + j), bs.getD j 0)
  let L := (List.range DLEN).map fun j => BitVec.ofNat 64 (DATA + j)
  let σ := buildσ cl L s c
  let model := if (xstep σ).isNone then "model-fails" else "MODEL-RUNS"
  let kr := kraken i d bs.length
  let khash := match kr with
    | .error _ => "fault"
    | .ok d' => hexN (hashAll (fun k => d'.zmms.get512 (mmOf k)) (fun k => d'.regs.get64 (gprOf k))
        (fun j => (d'.dmem[BitVec.ofNat 64 (DATA + j)]?).getD 0)).toNat 16
  let manual := match xstepM σ, kr with
    | none, .error _ => "fault"
    | none, .ok _ => "NONE"
    | some _, .error _ => "MANUAL-RUNS"
    | some τ, .ok d' => Id.run do
      let some (Z : Vector (BitVec 512) 32) := τ.regs.get? .zmms | return "NOZMM"
      let mut bad : List String := []
      for k in List.range 32 do
        if Z.toList.getD k 0 != d'.zmms.get512 (mmOf k) then bad := bad ++ [s!"zmm{k}"]
      for k in List.range 16 do
        if xgpr τ (gprOf k) != some (d'.regs.get64 (gprOf k)) then bad := bad ++ [s!"gpr{k}"]
      for j in List.range DLEN do
        let a := BitVec.ofNat 64 (DATA + j)
        if τ.mem[memKey a]? != (d'.dmem[a]?).map (fun (b : UInt8) => b.toBitVec) then bad := bad ++ [s!"mem{j}"]
      if xrip τ != some (CODE + bs.length) then bad := bad ++ ["rip"]
      if xflags τ != xflags σ then bad := bad ++ ["rflags"]
      return if bad.isEmpty then "ok" else "DIFF:" ++ ",".intercalate (bad.take 6)
  let gprs := ",".intercalate ((List.range 16).map fun k => hexN (d.regs.get64 (gprOf k)).toNat 16)
  IO.println s!"{name}\t{hexN seed.toNat 16}\t{hexBytes bs}\t{cls}\t{khash}\t{manual}\t{model}\t\
    {gprs}"

/-! ## Operands -/

def scaleOf (k : Nat) : Width × Nat :=
  match k % 4 with | 0 => (.W8, 1) | 1 => (.W16, 2) | 2 => (.W32, 4) | _ => (.W64, 8)

def toU64 (x : Int) : UInt64 := (BitVec.ofInt 64 x).toNat.toUInt64

/-- The operand of shape `shape` with effective address `ea` (as `Int`), the registers set to
reach it, for instruction length `len` (the `rip`-relative displacement needs it): base `b`,
index `x` (different from `b`, never `rsp`), scale `sk`, displacement draw `dr`. -/
def operand (r : Reg64s) (shape b x sk : Nat) (dr : UInt64) (ea : Int) (len : Nat) :
    AddrExpr × Reg64s :=
  let d8 : Int := (dr % 256).toNat - 128
  let d32 : Int := (dr % 0x100000).toNat - 0x80000
  let x := if x == 4 || x == b then (if b == 1 then 2 else 1) else x
  let (sw, s) := scaleOf sk
  let xv : Int := ((dr >>> 32) % 0x10000).toNat
  match shape with
  | 0 => (⟨some (.reg (gprOf b)), none, .int64 (Int64.ofInt d8)⟩, setGpr r b (toU64 (ea - d8)))
  | 1 => (⟨some (.reg (gprOf b)), none, .int64 (Int64.ofInt d32)⟩, setGpr r b (toU64 (ea - d32)))
  | 2 => (⟨some (.reg (gprOf b)), none, .int64 0⟩, setGpr r b (toU64 ea))
  | 3 => (⟨some (.reg (gprOf b)), some ⟨gprOf x, sw⟩, .int64 (Int64.ofInt d8)⟩,
      setGpr (setGpr r x (toU64 xv)) b (toU64 (ea - d8 - xv * s)))
  | 4 => (⟨some .rip, none, .int64 (Int64.ofInt (ea - (CODE + len)))⟩, r)
  | 5 => (⟨none, some ⟨gprOf x, sw⟩, .int64 (Int64.ofInt (ea - xv * s))⟩, setGpr r x (toU64 xv))
  | 6 => (⟨none, none, .int64 (Int64.ofInt ea)⟩, r)
  | _ => (⟨some (.reg (gprOf b)), some ⟨gprOf x, sw⟩, .int64 (Int64.ofInt d32)⟩,
      setGpr (setGpr r x (toU64 xv)) b (toU64 (ea - d32 - xv * s)))

/-! ## The forms -/

/-- A memory form: name, access size, whether the SDM requires alignment, and the instruction for
an operand. -/
structure Form where
  name : String
  size : Nat
  aligned : Bool
  ins : RegMm → ConstExpr → AddrExpr → Instr

def forms : List Form :=
  let leg (op : AvxOperation .W128) : Instr := .avx .W64 .W128 op
  let x (m : RegMm) : AvxRegOrMem .W128 := .avx (.xmm m)
  [⟨"pshufb-m", 16, true, fun a _ A => leg (.pshufb (x a) (.mem A))⟩,
   ⟨"palignr-m", 16, true, fun a e A => leg (.palignr (x a) (.mem A) e)⟩,
   ⟨"pblendw-m", 16, true, fun a e A => leg (.pblendw (x a) (.mem A) e)⟩,
   ⟨"sha256rnds2-m", 16, true, fun a _ A => leg (.sha256rnds2 (x a) (.mem A))⟩,
   ⟨"sha256msg1-m", 16, true, fun a _ A => leg (.sha256msg1 (x a) (.mem A))⟩,
   ⟨"sha256msg2-m", 16, true, fun a _ A => leg (.sha256msg2 (x a) (.mem A))⟩,
   ⟨"vmovd-load", 4, false, fun a _ A => leg (.vmovIn .W32 (.xmm a) (.mem A))⟩,
   ⟨"vmovq-load", 8, false, fun a _ A => leg (.vmovIn .W64 (.xmm a) (.mem A))⟩,
   ⟨"vmovd-store", 4, false, fun a _ A => leg (.vmovOut .W32 (.mem A) (.xmm a))⟩,
   ⟨"vmovq-store", 8, false, fun a _ A => leg (.vmovOut .W64 (.mem A) (.xmm a))⟩]

def p3main : IO Unit := do
  let per := ((← IO.getEnv "HW_PER").bind String.toNat?).getD 1000
  runChoice "trivial" (mix 7) fun c => do
  let mut s : UInt64 := 0x0003_5eed
  for j in List.range per do
    for f in forms do
      let mut r : Array UInt64 := #[]
      for _ in List.range 8 do
        let (x, s') := next s
        s := s'
        r := r.push x
      let (seed, s') := next s
      s := s'
      let (d0, sr) := startRegs seed
      let region := regionBytes sr
      let imm : Int64 := Int64.ofNat (if j < 256 then j else (r[7]! % 256).toNat)
      let h : Enc.HintX := ({ disp := if j % 4 == 3 then Enc.Choice.long else Enc.Choice.auto : Enc.Hint },
        { vex3 := j % 5 == 2 : Enc.VexHint })
      let a := mmOf (r[0]! % 16).toNat
      let shape := j % 8
      let probe := j % 10 == 9
      let off : Nat :=
        if probe then
          (if f.aligned then ((r[1]! % (DLEN / 16).toUInt64).toNat * 16 + 1 +
              (r[2]! % 15).toNat) % (DLEN - f.size)
           else DLEN - f.size + 1 + (r[2]! % (f.size - 1).toUInt64).toNat)
        else if f.aligned then (r[1]! % (DLEN / 16).toUInt64).toNat * 16
        else (r[1]! % (DLEN - f.size + 1).toUInt64).toNat
      let cls := if probe then (if f.aligned then "mis" else "end") else "in"
      let ea : Int := DATA + off
      let b := (r[3]! % 16).toNat
      let x := (r[4]! % 16).toNat
      -- two passes for the `rip`-relative length: the displacement's size does not change it
      let (A0, _) := operand d0.regs shape b x (r[5]! % 4).toNat r[6]! ea 0
      let len0 := ((Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ (Int64.ofNat CODE) h
        (f.ins a (.int64 imm) A0)).map List.length).getD 0
      let (A, regs) := operand d0.regs shape b x (r[5]! % 4).toNat r[6]! ea len0
      let d := withRegion { d0 with regs } region
      runCase c s!"{f.name}-{j}" cls seed d (f.ins a (.int64 imm) A) h

#eval p3main
