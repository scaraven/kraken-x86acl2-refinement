import Lockstep3.Core
import KrakenRefinement.Ext.LayoutX

/-!
Stage T2 (item 3) hardware cases: every `Enc.encX` memory form at address size 32 (`67` prefix,
`Instr.avx .W32 …`, `Instr.regular .W32 …`): S7's 20 cells (legacy SSE moves, `paddd`, `pshufd`,
`vmovups`/`vmovdqu`, `vpaddd`, `mulx`) and this stage's `vmovaps`/`vmovdqa` loads and xmm stores
(ymm stores observed, I-7) and `shlx`/`shrx`/`sarx`/`rorx`. Same harness idea as
`test/hw/t2/vec/EmitT2.lean` (code at 0x401000, buffer at 0x10000), with the address registers
carrying garbage in their upper halves (`a32_hw.c` sets the same values) so that the truncation
to 32 bits matters. Operands (b = 0x10000 + off):

* `a32b`: `[esi]`, rsi = 0x5a5a5a5a_00000000 + b;
* `a32bix`: `[r13d + ecx*8 - 16]`, r13 = 0x5a5a5a5a_00000000 + b, rcx = 0xffffffff_00000002;
* `a32n`: `[disp32]` (no base, no index);
* `a32x`: `[r9d*1 + b + 0x100]`, r9 = 0x12345678_ffffff00: the 32-bit sum wraps past 2^32;
* `a32xx`: `[r12d*2 + 0x40 - b]`, r12 = 0xa5a5a5a5_00000000 + b - 0x20 (SIB index 100, REX.X/VEX.X).

Each case at buffer offsets 0, 4, 16 and 32. One line per case: name, bytes, offset, Kraken's
result, the model's result (as in EmitT2.lean).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Programs KrakenRefinement.Check KrakenRefinement.Exec
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Lockstep3

namespace HwT2A32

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

def hiA : Nat := 0x5a5a5a5a00000000
def hiB : Nat := 0xa5a5a5a500000000

def regs0 (off : Nat) : Reg64s :=
  { rsi := UInt64.ofNat (hiA + base + off), rdi := UInt64.ofNat (base + off + 8),
    r12 := UInt64.ofNat (hiB + base + off - 0x20), rcx := UInt64.ofNat 0xffffffff00000002,
    r9 := UInt64.ofNat 0x12345678ffffff00, r13 := UInt64.ofNat (hiA + base + off),
    r8 := UInt64.ofNat (base + off - 0x10), rdx := UInt64.ofNat (base + off - 0x1000) }

def start (off : Nat) : MachineData :=
  { regs := regs0 off, zmms := seed, dmem := buf0.At (BitVec.ofNat 64 base) }

/-- The operand of mode `m` addressing `base + off` at address size 32. -/
def operand (m : String) (off _len : Nat) : AddrExpr :=
  let t : Int := base + off
  match m with
  | "a32b" => ⟨some (.reg .rsi), none, .int64 0⟩
  | "a32bix" => ⟨some (.reg .r13), some ⟨.rcx, .W64⟩, .int64 (-16)⟩
  | "a32n" => ⟨none, none, .int64 (Int64.ofInt t)⟩
  | "a32x" => ⟨none, some ⟨.r9, .W8⟩, .int64 (Int64.ofInt (t + 0x100))⟩
  | _ => ⟨none, some ⟨.r12, .W16⟩, .int64 (Int64.ofInt (0x40 - t))⟩

def modes : List String := ["a32b", "a32bix", "a32n", "a32x", "a32xx"]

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
def line (name : String) (mk : AddrExpr → Instr) (m : String) (off : Nat)
    (h : Enc.HintX := hintX0) : IO Unit := do
  let enc (A : AddrExpr) := Enc.encodeAtX L0 (Int64.ofNat pc0) h (mk A)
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
  [("movups-ld", fun A => .avx .W32 .W128 (.movups (x 9) (.mem A))),
   ("movaps-ld", fun A => .avx .W32 .W128 (.movaps (x 3) (.mem A))),
   ("movdqu-ld", fun A => .avx .W32 .W128 (.movdqu (x 9) (.mem A))),
   ("movdqa-ld", fun A => .avx .W32 .W128 (.movdqa (x 3) (.mem A))),
   ("movups-st", fun A => .avx .W32 .W128 (.movups (.mem A) (x 3))),
   ("movaps-st", fun A => .avx .W32 .W128 (.movaps (.mem A) (x 9))),
   ("movdqu-st", fun A => .avx .W32 .W128 (.movdqu (.mem A) (x 3))),
   ("movdqa-st", fun A => .avx .W32 .W128 (.movdqa (.mem A) (x 9))),
   ("paddd", fun A => .avx .W32 .W128 (.paddd (x 10) (.mem A))),
   ("pshufd", fun A => .avx .W32 .W128 (.pshufd (x 2) (.mem A) (.int64 0x1b))),
   ("vmovups-ldx", fun A => .avx .W32 .W128 (.vmovups (x 9) (.mem A))),
   ("vmovdqu-ldx", fun A => .avx .W32 .W128 (.vmovdqu (x 3) (.mem A))),
   ("vmovups-ldy", fun A => .avx .W32 .W256 (.vmovups (y 3) (.mem A))),
   ("vmovdqu-ldy", fun A => .avx .W32 .W256 (.vmovdqu (y 9) (.mem A))),
   ("vmovups-stx", fun A => .avx .W32 .W128 (.vmovups (.mem A) (x 9))),
   ("vmovdqu-stx", fun A => .avx .W32 .W128 (.vmovdqu (.mem A) (x 3))),
   ("vpaddd-x", fun A => .avx .W32 .W128 (.vpaddd (x 3) (x 9) (.mem A))),
   ("vpaddd-y", fun A => .avx .W32 .W256 (.vpaddd (y 11) (y 4) (.mem A))),
   ("mulx64", fun A => .regular .W32 .W64 (.mulx (.low .rsi .W64) (.low .r13 .W64) (.mem A))),
   ("mulx32", fun A => .regular .W32 .W32 (.mulx (.low .rdi .W32) (.low .rcx .W32) (.mem A))),
   ("vmovaps-ldx", fun A => .avx .W32 .W128 (.vmovaps (x 9) (.mem A))),
   ("vmovdqa-ldx", fun A => .avx .W32 .W128 (.vmovdqa (x 3) (.mem A))),
   ("vmovaps-ldy", fun A => .avx .W32 .W256 (.vmovaps (y 3) (.mem A))),
   ("vmovdqa-ldy", fun A => .avx .W32 .W256 (.vmovdqa (y 9) (.mem A))),
   ("vmovaps-stx", fun A => .avx .W32 .W128 (.vmovaps (.mem A) (x 9))),
   ("vmovdqa-stx", fun A => .avx .W32 .W128 (.vmovdqa (.mem A) (x 3))),
   ("vmovaps-sty", fun A => .avx .W32 .W256 (.vmovaps (.mem A) (y 9))),
   ("vmovdqa-sty", fun A => .avx .W32 .W256 (.vmovdqa (.mem A) (y 3))),
   ("shlx64", fun A => .regular .W32 .W64 (.shlx (.low .rdi .W64) (.mem A) (.low .rdx .W64))),
   ("shrx64", fun A => .regular .W32 .W64 (.shrx (.low .r12 .W64) (.mem A) (.low .r8 .W64))),
   ("sarx64", fun A => .regular .W32 .W64 (.sarx (.low .rsi .W64) (.mem A) (.low .rcx .W64))),
   ("shlx32", fun A => .regular .W32 .W32 (.shlx (.low .r8 .W32) (.mem A) (.low .r8 .W32))),
   ("shrx32", fun A => .regular .W32 .W32 (.shrx (.low .rdi .W32) (.mem A) (.low .rdx .W32))),
   ("sarx32", fun A => .regular .W32 .W32 (.sarx (.low .rdx .W32) (.mem A) (.low .rcx .W32))),
   ("rorx64i0", fun A => .regular .W32 .W64 (.rorx (.low .rdi .W64) (.mem A) (.int64 0))),
   ("rorx64i37", fun A => .regular .W32 .W64 (.rorx (.low .r9 .W64) (.mem A) (.int64 37))),
   ("rorx64i200", fun A => .regular .W32 .W64 (.rorx (.low .rsi .W64) (.mem A) (.int64 200))),
   ("rorx32i1", fun A => .regular .W32 .W32 (.rorx (.low .r12 .W32) (.mem A) (.int64 1))),
   ("rorx32i31", fun A => .regular .W32 .W32 (.rorx (.low .rdi .W32) (.mem A) (.int64 31))),
   ("rorx32i45", fun A => .regular .W32 .W32 (.rorx (.low .r13 .W32) (.mem A) (.int64 45)))]

def emit : IO Unit := do
  for (fn, mk) in forms do
    for m in modes do
      for off in [0, 4, 16, 32] do
        line s!"{fn}-{m}-off{off}" mk m off

end HwT2A32

#eval HwT2A32.emit
