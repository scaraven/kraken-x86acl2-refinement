import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs
import KrakenRefinement.Encoder.Vex

/-!
Hardware cases for the EVEX compressed displacement (`disp8*N`, ModRM.mod = 01) on the 21 proved
EVEX memory forms: `vmovdqu32`/`vmovdqa32` load and store, `vprord`, `vpsrld` and `vpternlogd`
with a memory source, at 128, 256 and 512 bits (N = 16, 32, 64).

The harness of `test/hw/r4-P3/EmitP3E.lean` and `EmitP3I.lean` (the same start state, data
region, hash, output columns, `p3_hw.c` runner and `check_p3.py` classes; the helpers below are
copied from them), with the operand chosen for the scaled displacement. Case `j` of a form has
displacement kind `j % 10`, scale N = the access size:
* 0-6: `N·c` with `c` = -128, 127, -1, 1, 0 (base `rbp` or `r13`, which need the displacement
  byte), and twice random in -128..127: the default hint gives ModRM.mod = 01 with byte `c`
  (mod = 00 for `c = 0` after another base); every third decade of cases uses the hint
  `disp := short` instead (`{disp8}`, the same bytes);
* 7: `N·c + δ`, 0 < δ < N (not a multiple of N: `disp32`);
* 8: 128·N or -129·N (a multiple outside the 8-bit range: `disp32`);
* 9: a probe (as in `EmitP3E`: `vmovdqa32` misaligned, `mis`; the others straddle the region's
  end, `end`), displacement `N·c` with `c` random.
The base is any general register (`rbp`/`r13` for kind 4); in odd decades an index register
(not `rsp`, not the base) at a random scale is added. The base (and index) registers are set so
that the effective address is the case's target. Run from the repository root:

  HW_PER=1000 timeout 3600 lake env lean test/hw/disp8n/EmitD8N.lean > WORK/cases.tsv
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

/-- The displacement of kind `kind` for scale `N` from draws `r1`, `r2`. -/
def dispOf (kind N : Nat) (r1 r2 : UInt64) : Int :=
  let c : Int := (r1 % 256).toNat - 128
  match kind with
  | 0 => -128 * N | 1 => 127 * N | 2 => -N | 3 => N | 4 => 0
  | 7 => N * c + (1 + (r2 % (N - 1).toUInt64).toNat)
  | 8 => if r2 % 2 == 0 then 128 * N else -129 * N
  | _ => N * c

/-- Operand `[base + index·scale + disp]` (index when `idx`) with effective address `ea`, and the
registers set to reach it. -/
def operand (r : Reg64s) (idx : Bool) (b x sk : Nat) (xr : UInt64) (disp ea : Int) :
    AddrExpr × Reg64s :=
  let x := if x == 4 || x == b then (if b == 1 then 2 else 1) else x
  let (sw, s) := scaleOf sk
  let xv : Int := (xr % 0x10000).toNat
  if idx then
    (⟨some (.reg (gprOf b)), some ⟨gprOf x, sw⟩, .int64 (Int64.ofInt disp)⟩,
      setGpr (setGpr r x (toU64 xv)) b (toU64 (ea - disp - xv * s)))
  else (⟨some (.reg (gprOf b)), none, .int64 (Int64.ofInt disp)⟩, setGpr r b (toU64 (ea - disp)))

/-! ## The forms -/

/-- A memory form: name, access size, whether the SDM requires alignment, and the instruction for
a register, an immediate and an operand. -/
structure Form where
  name : String
  size : Nat
  aligned : Bool
  ins : RegMm → ConstExpr → AddrExpr → Instr

def forms : List Form :=
  let src2 (a : RegMm) : RegMm := mmOf ((11 * Enc.mmNum a + 5) % 32)
  let mk (w : AvxWidth) (ctor : RegMm → AvxReg w) (wn : String) (sz : Nat) : List Form :=
    [⟨s!"vmovdqu32-{wn}-load", sz, false, fun a _ A => .avx .W64 w (.vmovdqu32 (.avx (ctor a)) (.mem A))⟩,
     ⟨s!"vmovdqu32-{wn}-store", sz, false, fun a _ A => .avx .W64 w (.vmovdqu32 (.mem A) (.avx (ctor a)))⟩,
     ⟨s!"vmovdqa32-{wn}-load", sz, true, fun a _ A => .avx .W64 w (.vmovdqa32 (.avx (ctor a)) (.mem A))⟩,
     ⟨s!"vmovdqa32-{wn}-store", sz, true, fun a _ A => .avx .W64 w (.vmovdqa32 (.mem A) (.avx (ctor a)))⟩,
     ⟨s!"vprord-{wn}", sz, false, fun a e A => .avx .W64 w (.vprord (.avx (ctor a)) (.mem A) e)⟩,
     ⟨s!"vpsrld-{wn}", sz, false, fun a e A => .avx .W64 w (.vpsrld (.avx (ctor a)) (.mem A) e)⟩,
     ⟨s!"vpternlogd-{wn}", sz, false,
       fun a e A => .avx .W64 w (.vpternlogd (.avx (ctor a)) (.avx (ctor (src2 a))) (.mem A) e)⟩]
  mk .W128 .xmm "x" 16 ++ mk .W256 .ymm "y" 32 ++ mk .W512 .zmm "z" 64

def d8main : IO Unit := do
  let per := ((← IO.getEnv "HW_PER").bind String.toNat?).getD 1000
  runChoice "trivial" (mix 7) fun c => do
  let mut s : UInt64 := 0x00d8_5eed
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
      let kind := j % 10
      let short := kind < 7 && (j / 10) % 3 == 2
      let h : Enc.HintX :=
        ({ disp := if short then Enc.Choice.short else Enc.Choice.auto : Enc.Hint }, {})
      let a := mmOf (r[0]! % 32).toNat
      let probe := kind == 9
      let blk := (r[1]! % (DLEN / f.size).toUInt64).toNat * f.size
      let off : Nat :=
        if probe then
          (if f.aligned then
             (if 16 < f.size && r[2]! % 2 == 0 then
                (r[1]! % (DLEN / f.size - 1).toUInt64).toNat * f.size +
                  16 * (1 + ((r[2]! / 2) % (f.size / 16 - 1).toUInt64).toNat)
              else ((r[1]! % (DLEN / 16).toUInt64).toNat * 16 + 1 +
                (r[2]! % 15).toNat) % (DLEN - f.size))
           else DLEN - f.size + 1 + (r[2]! % (f.size - 1).toUInt64).toNat)
        else if f.aligned then blk
        else (r[1]! % (DLEN - f.size + 1).toUInt64).toNat
      let cls := if probe then (if f.aligned then "mis" else "end") else "in"
      let ea : Int := DATA + off
      let b := if kind == 4 then (if r[3]! % 2 == 0 then 5 else 13) else (r[3]! % 16).toNat
      let disp := dispOf kind f.size r[5]! r[6]!
      let (A, regs) := operand d0.regs ((j / 10) % 2 == 1) b (r[4]! % 16).toNat
        ((r[4]! / 16) % 4).toNat (r[6]! >>> 32) disp ea
      let d := withRegion { d0 with regs } region
      runCase c s!"{f.name}-{j}" cls seed d (f.ins a (.int64 imm) A) h

#eval d8main
