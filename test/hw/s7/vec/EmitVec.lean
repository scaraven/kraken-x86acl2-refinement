import Lockstep3.Core
import KrakenRefinement.Ext.LayoutX

/-!
Stage S7 (pass 2) hardware cases: the vector and VEX memory forms under `Enc.encX` (legacy SSE
`movups`/`movaps`/`movdqu`/`movdqa` load and store, `paddd`, `pshufd`; VEX `vmovups`/`vmovdqu`
xmm/ymm load and xmm store, `vpaddd` xmm/ymm; `mulx` r64/r32) with operands that are not
`[b + ix + e]`:

* `rip`: `[rip + d]`, `d` = the data address minus the end of the instruction (the encoder's
  length; `pshufd` has its immediate after the displacement);
* `abs`: `[d]`, no base, no index (ModRM r/m 100, SIB base 101 index 100);
* `rcx8`: `[rcx*8 + d]`, rcx = 2;
* `r9x1`: `[r9*1 + 0]`, r9 = the data address (REX.X / VEX.X);
* `r12x2`: `[r12*2 + d]`, r12 = data - 0x20 (index field 100 with REX.X / VEX.X), `d` negative.

The code is at 0x401000 and the 64-byte buffer at 0x10000 (`sse_any_hw.c` maps both there), so
the rip-relative and absolute displacements are the same on the CPU, Kraken and the model. Each
case runs at buffer offsets 0 and 4 (`movaps`/`movdqa` at 4: #GP on the CPU, `gp_unaligned` in
Kraken, the model's missing alignment check, issue I-9). One line per case: name, bytes, offset,
Kraken's result, the model's result; a result is `ok`, zmm0..zmm15 (64 bytes each), the 64
buffer bytes, then rsi rdi r12 rcx r13 rdx r8 r9 (16 hex digits each), or `fault ...`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Programs KrakenRefinement.Check KrakenRefinement.Exec
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Lockstep3

namespace HwS7Vec

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def gout : List Reg64 := [.rsi, .rdi, .r12, .rcx, .r13, .rdx, .r8, .r9]

def hexB (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

def hex64 (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 ((List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0)

def seed : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (seedVal k)) {}

def bytesHex (v : BitVec 512) : String :=
  String.join ((List.range 64).map fun j => hexB (UInt8.ofNat ((v.toNat >>> (8 * j)) % 256)))

def base : Nat := 0x10000
def pc0 : Nat := 0x401000

def buf0 : List UInt8 := (List.range 64).map fun j => (j * 13 + 5).toUInt8

def regs0 (off : Nat) : Reg64s :=
  { rsi := UInt64.ofNat (base + off), rdi := UInt64.ofNat (base + off + 8),
    r12 := UInt64.ofNat (base + off - 0x20), rcx := 2,
    r9 := UInt64.ofNat (base + off), r13 := UInt64.ofNat (base + off),
    r8 := UInt64.ofNat (base + off - 0x10), rdx := UInt64.ofNat (base + off - 0x1000) }

def start (off : Nat) : MachineData :=
  { regs := regs0 off, zmms := seed, dmem := buf0.At (BitVec.ofNat 64 base) }

/-- The operand of mode `m` addressing `base + off`; `len` is the instruction length (rip). -/
def operand (m : String) (off len : Nat) : AddrExpr :=
  let t : Int := base + off
  match m with
  | "rip" => ⟨some .rip, none, .int64 (Int64.ofInt (t - (pc0 + len)))⟩
  | "abs" => ⟨none, none, .int64 (Int64.ofInt t)⟩
  | "rcx8" => ⟨none, some ⟨.rcx, .W64⟩, .int64 (Int64.ofInt (t - 16))⟩
  | "r9x1" => ⟨none, some ⟨.r9, .W8⟩, .int64 0⟩
  | _ => ⟨none, some ⟨.r12, .W16⟩, .int64 (Int64.ofInt (t - 2 * (t - 0x20)))⟩

def modes : List String := ["rip", "abs", "rcx8", "r9x1", "r12x2"]

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"unimplemented-{m}"
  | .gp_unaligned .. => .error "gp_unaligned"
  | _ => .error "other"

def showData (z : RegZmms) (mem : Nat → Option UInt8) (g : Reg64 → Option Nat) : String :=
  let zs := String.intercalate " " (regs.map fun r => bytesHex (z.get512 r))
  let ms := String.join ((List.range 64).map fun j => match mem (base + j) with
    | some b => hexB b | none => "??")
  let gs := String.intercalate " " (gout.map fun r => match g r with
    | some v => hex64 v | none => "?")
  s!"ok {zs} {ms} {gs}"

abbrev L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

def krakenAfter (i : Instr) (off len : Nat) : String :=
  letI : Labels := L0
  let e : Int64 := Int64.ofNat (pc0 + len)
  match drive (i.interp (start off) ⟨Int64.ofNat pc0, e⟩ (fun d' => Effects.done ⟨d', e⟩)
      (fun pc d' => Effects.done ⟨d', pc⟩)) with
  | .ok s =>
    if s.pc != e then "fault pc" else
    showData s.data.zmms (fun a => s.data.dmem[(BitVec.ofNat 64 a)]?)
      (fun r => some (s.data.regs.get64 r).toNat)
  | .error e => s!"fault {e}"

def modelAfter (bs : List UInt8) (off : Nat) : String :=
  letI : SailChoice := ⟨trivialChoiceSource⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (pc0 + j), bs.getD j 0)
  let L := (List.range 64).map fun j => BitVec.ofNat 64 (base + j)
  let σ := buildσ cl L ⟨start off, Int64.ofNat pc0⟩ ()
  match runModel 1 σ with
  | .ok σ' =>
    if xrip σ' != some (pc0 + bs.length) then "fault rip" else
    match σ'.regs.get? .zmms with
    | some Z =>
      let z : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (Z[k]!)) {}
      showData z (fun a => (σ'.mem[memKey (BitVec.ofNat 64 a)]?).map fun b => b.toNat.toUInt8)
        (fun r => (xgpr σ' r).map (·.toNat))
    | none => "fault no-zmms"
  | .error e => s!"fault {e.replace " " "_"}"

/-- Encode `mk A` twice: once to learn the length (the rip displacement is always 4 bytes), then
with the operand for that length. -/
def line (name : String) (mk : AddrExpr → Instr) (m : String) (off : Nat) : IO Unit := do
  let enc (A : AddrExpr) := Enc.encodeAtX L0 (Int64.ofNat pc0) hintX0 (mk A)
  match enc (operand m off 0) with
  | none => IO.eprintln s!"no encoding: {name}"
  | some bs0 =>
    match enc (operand m off bs0.length) with
    | none => IO.eprintln s!"no encoding: {name}"
    | some bs =>
      if bs.length != bs0.length then IO.eprintln s!"length changed: {name}" else
      IO.println s!"{name}\t{String.join (bs.map hexB)}\t{off}\t{krakenAfter (mk (operand m off bs.length)) off bs.length}\t{modelAfter bs off}"

def x (n : Nat) : AvxRegOrMem .W128 := .avx (.xmm (regs.getD n .mm0))
def y (n : Nat) : AvxRegOrMem .W256 := .avx (.ymm (regs.getD n .mm0))

def forms : List (String × (AddrExpr → Instr)) :=
  [("movups-ld", fun A => .avx .W64 .W128 (.movups (x 9) (.mem A))),
   ("movaps-ld", fun A => .avx .W64 .W128 (.movaps (x 3) (.mem A))),
   ("movdqu-ld", fun A => .avx .W64 .W128 (.movdqu (x 9) (.mem A))),
   ("movdqa-ld", fun A => .avx .W64 .W128 (.movdqa (x 3) (.mem A))),
   ("movups-st", fun A => .avx .W64 .W128 (.movups (.mem A) (x 3))),
   ("movaps-st", fun A => .avx .W64 .W128 (.movaps (.mem A) (x 9))),
   ("movdqu-st", fun A => .avx .W64 .W128 (.movdqu (.mem A) (x 3))),
   ("movdqa-st", fun A => .avx .W64 .W128 (.movdqa (.mem A) (x 9))),
   ("paddd", fun A => .avx .W64 .W128 (.paddd (x 10) (.mem A))),
   ("pshufd", fun A => .avx .W64 .W128 (.pshufd (x 2) (.mem A) (.int64 0x1b))),
   ("vmovups-ldx", fun A => .avx .W64 .W128 (.vmovups (x 9) (.mem A))),
   ("vmovdqu-ldx", fun A => .avx .W64 .W128 (.vmovdqu (x 3) (.mem A))),
   ("vmovups-ldy", fun A => .avx .W64 .W256 (.vmovups (y 3) (.mem A))),
   ("vmovdqu-ldy", fun A => .avx .W64 .W256 (.vmovdqu (y 9) (.mem A))),
   ("vmovups-stx", fun A => .avx .W64 .W128 (.vmovups (.mem A) (x 9))),
   ("vmovdqu-stx", fun A => .avx .W64 .W128 (.vmovdqu (.mem A) (x 3))),
   ("vpaddd-x", fun A => .avx .W64 .W128 (.vpaddd (x 3) (x 9) (.mem A))),
   ("vpaddd-y", fun A => .avx .W64 .W256 (.vpaddd (y 11) (y 4) (.mem A))),
   ("mulx64", fun A => .regular .W64 .W64 (.mulx (.low .rsi .W64) (.low .r13 .W64) (.mem A))),
   ("mulx32", fun A => .regular .W64 .W32 (.mulx (.low .rdi .W32) (.low .rcx .W32) (.mem A)))]

def emit : IO Unit := do
  for (fn, mk) in forms do
    for m in modes do
      for off in [0, 4] do
        line s!"{fn}-{m}-off{off}" mk m off

end HwS7Vec

#eval HwS7Vec.emit
