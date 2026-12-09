import Lockstep3.Core
import KrakenRefinement.Ext.LayoutX

/-!
Stage E14 hardware cases: legacy SSE `paddd xmm, m128` and `pshufd xmm, m128, imm8` (`SseArithM`),
after E13b's `EmitMem.lean` (same start state, addressing forms and offsets; run by
`test/hw/sse/mem/sse_mem_hw.c`). For each case (`paddd`, `pshufd` with the immediates 0x1b and
0x39), xmm register (xmm3; xmm9, which needs REX.R),
addressing form (`[rsi]`, `[rdi - 8]`, `[r12 + rcx*8 + 0x10]`; `[rbp]` and `[r13]`, which force a
zero disp8; `[rsp + 0x10]`, which forces a SIB byte; `[rdi + rcx*1 - 10]`; `[rdx + 0x1000]`, a
disp32) and offset of the accessed address
from a 64-byte aligned buffer (0: aligned; 4 and 8: not 16-byte aligned), one line: name, the
bytes `Enc.encodeAtX` emits, the offset, then Kraken's result and the model's result, each either
`ok` followed by zmm0..zmm15 (64 bytes each, byte 0 first) and the 64 buffer bytes, or `fault`
with a reason.

Start state (the same as `sse_mem_hw.c`): zmm k byte j = k*53 + j*7 + 1, buffer byte j = j*13 + 5,
rsi = B + off, rdi = B + off + 8, r12 = B + off - 0x20, rcx = 2, rbp = r9 = r13 = B + off,
rsp = r8 = B + off - 0x10, rdx = B + off - 0x1000, where B is the buffer's address (0x10000 here,
64-byte aligned on the CPU; there rbp and rsp are set from r9 and r8 by a prologue around the
instruction, see `sse_mem_hw.c`). Kraken runs one step (`Instr.interp`, executed); the
model runs one `x86_fetch_decode_execute` (`runModel 1`) from `buildσ` with the instruction bytes
at 0x401000 and the 64 buffer bytes as data memory. The model's result is reported as `ok` only if
its rip after the step is 0x401000 + length and its rflags are unchanged (as `ModelArith.lean`
checks for the register forms); otherwise it is `fault model-rip` or `fault model-rflags`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Programs KrakenRefinement.Check KrakenRefinement.Exec
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Lockstep3

namespace HwSseArithMem

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def hexB (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 ((List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0)

def seed : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (seedVal k)) {}

def bytesHex (v : BitVec 512) : String :=
  String.join ((List.range 64).map fun j => hexB (UInt8.ofNat ((v.toNat >>> (8 * j)) % 256)))

def base : Nat := 0x10000

def buf0 : List UInt8 := (List.range 64).map fun j => (j * 13 + 5).toUInt8

def regs0 (off : Nat) : Reg64s :=
  { rsi := UInt64.ofNat (base + off), rdi := UInt64.ofNat (base + off + 8),
    r12 := UInt64.ofNat (base + off - 0x20), rcx := 2,
    rbp := UInt64.ofNat (base + off), r9 := UInt64.ofNat (base + off),
    r13 := UInt64.ofNat (base + off), rsp := UInt64.ofNat (base + off - 0x10),
    r8 := UInt64.ofNat (base + off - 0x10), rdx := UInt64.ofNat (base + off - 0x1000) }

def start (off : Nat) : MachineData :=
  { regs := regs0 off, zmms := seed, dmem := buf0.At (BitVec.ofNat 64 base) }

def forms : List (String × AddrExpr) :=
  [("rsi", ⟨some (.reg .rsi), none, .int64 0⟩),
   ("rdi-8", ⟨some (.reg .rdi), none, .int64 (-8)⟩),
   ("r12+rcx8+16", ⟨some (.reg .r12), some ⟨.rcx, .W64⟩, .int64 0x10⟩),
   ("rbp", ⟨some (.reg .rbp), none, .int64 0⟩),
   ("r13", ⟨some (.reg .r13), none, .int64 0⟩),
   ("rsp+16", ⟨some (.reg .rsp), none, .int64 0x10⟩),
   ("rdi+rcx1-10", ⟨some (.reg .rdi), some ⟨.rcx, .W8⟩, .int64 (-10)⟩),
   ("rdx+4096", ⟨some (.reg .rdx), none, .int64 0x1000⟩)]

/-- The cases: a name and the instruction for destination `r` and source `m`. -/
def mnems : List (String × (AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)) :=
  [("paddd", .paddd), ("pshufd1b", fun d m => .pshufd d m (.int64 0x1b)),
   ("pshufd39", fun d m => .pshufd d m (.int64 0x39))]

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"unimplemented-{m}"
  | .gp_unaligned .. => .error "gp_unaligned"
  | _ => .error "other"

def showData (z : RegZmms) (mem : Nat → Option UInt8) : String :=
  let zs := String.intercalate " " (regs.map fun r => bytesHex (z.get512 r))
  let ms := String.join ((List.range 64).map fun j => match mem (base + j) with
    | some b => hexB b | none => "??")
  s!"ok {zs} {ms}"

def krakenAfter (i : Instr) (off : Nat) : String :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  match drive (i.interp (start off) ⟨0x401000, 0x401010⟩ (fun d' => Effects.done ⟨d', 0x401010⟩)
      (fun pc d' => Effects.done ⟨d', pc⟩)) with
  | .ok s => showData s.data.zmms fun a => s.data.dmem[(BitVec.ofNat 64 a)]?
  | .error e => s!"fault {e}"

def modelAfter (bs : List UInt8) (off : Nat) : String :=
  letI : SailChoice := ⟨trivialChoiceSource⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (0x401000 + j), bs.getD j 0)
  let L := (List.range 64).map fun j => BitVec.ofNat 64 (base + j)
  let σ := buildσ cl L ⟨start off, 0x401000⟩ ()
  match runModel 1 σ with
  | .ok σ' =>
    if xrip σ' != some (0x401000 + bs.length) then "fault model-rip" else
    if xflags σ' != xflags σ then "fault model-rflags" else
    match σ'.regs.get? .zmms with
    | some Z =>
      let z : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (Z[k]!)) {}
      showData z fun a => (σ'.mem[memKey (BitVec.ofNat 64 a)]?).map fun b => b.toNat.toUInt8
    | none => "fault no-zmms"
  | .error e => s!"fault {e.replace " " "_"}"

def emit : IO Unit := do
  for (nm, mk) in mnems do
    for x in [3, 9] do
      for (fn, m) in forms do
        for off in [0, 4, 8] do
          let i : Instr := .avx .W64 .W128 (mk (.avx (.xmm (regs.getD x .mm0))) (.mem m))
          match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 hintX0 i with
          | some bs =>
            IO.println (s!"{nm}-ld-x{x}-{fn}-off{off}\t{String.join (bs.map hexB)}\t{off}\t" ++
              s!"{krakenAfter i off}\t{modelAfter bs off}")
          | none => IO.eprintln s!"no encoding: {nm} {x} {fn}"

end HwSseArithMem

#eval HwSseArithMem.emit
