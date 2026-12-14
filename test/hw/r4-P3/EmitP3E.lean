import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs
import KrakenRefinement.Encoder.Vex

/-!
Round 4 stage P3, pass 2: hardware cases for the EVEX memory forms with hand-written semantics,
`vmovdqu32`/`vmovdqa32` loads and stores at 128, 256 and 512 bits (12 forms).

The harness of `EmitP3.lean` (same start state, data region, operand shapes, output columns and
`p3_hw.c` runner; see that file), with these changes:
* the register is any of xmm/ymm/zmm 0-31 (`r[0] % 32`);
* `in` targets: anywhere in the region for `vmovdqu32`; aligned to the access size (16, 32, 64)
  for `vmovdqa32`;
* probes (every tenth case): `vmovdqa32` misaligned (`mis`): for 32- and 64-byte forms half of
  the probes are 16-byte aligned but not aligned to the access size, the others odd; `vmovdqu32`
  straddling the region's end into the unmapped page (`end`).
When this file was written the encoder gave these forms a 32-bit displacement after a base
register; it now gives the scaled 8-bit displacement (`disp8*N`) when the displacement is a
multiple of the access size N in -128·N..127·N, so some `d8` cases have ModRM.mod = 01
(`test/hw/disp8n/` aims at those). Run from the repository root:

  HW_PER=1000 timeout 3600 lake env lean test/hw/r4-P3/EmitP3E.lean > WORK/cases.tsv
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
  let mk (w : AvxWidth) (ctor : RegMm → AvxReg w) (wn : String) (sz : Nat) : List Form :=
    [⟨s!"vmovdqu32-{wn}-load", sz, false, fun a _ A => .avx .W64 w (.vmovdqu32 (.avx (ctor a)) (.mem A))⟩,
     ⟨s!"vmovdqu32-{wn}-store", sz, false, fun a _ A => .avx .W64 w (.vmovdqu32 (.mem A) (.avx (ctor a)))⟩,
     ⟨s!"vmovdqa32-{wn}-load", sz, true, fun a _ A => .avx .W64 w (.vmovdqa32 (.avx (ctor a)) (.mem A))⟩,
     ⟨s!"vmovdqa32-{wn}-store", sz, true, fun a _ A => .avx .W64 w (.vmovdqa32 (.mem A) (.avx (ctor a)))⟩]
  mk .W128 .xmm "x" 16 ++ mk .W256 .ymm "y" 32 ++ mk .W512 .zmm "z" 64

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
      let a := mmOf (r[0]! % 32).toNat
      let shape := j % 8
      let probe := j % 10 == 9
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
