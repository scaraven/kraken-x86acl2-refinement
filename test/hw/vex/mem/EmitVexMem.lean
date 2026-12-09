import Lockstep3.Core
import KrakenRefinement.Ext.LayoutX

/-!
Stage E15 hardware cases: the VEX moves with a memory operand, `vmovups`/`vmovdqu` (`VexMovLoad`,
`VexMovStore`), and, as evidence for the I-7 exclusion, the ymm stores, which are not in
`S_extX`. For each mnemonic, width (xmm, ymm), direction, register (3; 9, which needs VEX.R),
addressing form (those of `test/hw/sse/mem/EmitMem.lean`, plus `[rcx + r9*1 - 2]`, whose index
r9 needs VEX.X and so the three-byte prefix) and offset of the accessed address from a 64-byte
aligned buffer (0, 4, 8), one line: name, the bytes `Enc.encodeAtX` emits, the offset, then
Kraken's result and the model's result, in the format of `EmitMem.lean`.

The start state, the Kraken and model runners and the CPU runner (`test/hw/sse/mem/sse_mem_hw.c`,
reused unchanged) are those of stage E13b; `regs0` and `forms` here are copies of `EmitMem.lean`'s,
with one form added.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Programs KrakenRefinement.Check KrakenRefinement.Exec
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Lockstep3

namespace HwVexMem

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
   ("rdx+4096", ⟨some (.reg .rdx), none, .int64 0x1000⟩),
   ("rcx+r9x1-2", ⟨some (.reg .rcx), some ⟨.r9, .W8⟩, .int64 (-2)⟩)]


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
    match σ'.regs.get? .zmms with
    | some Z =>
      let z : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (Z[k]!)) {}
      showData z fun a => (σ'.mem[memKey (BitVec.ofNat 64 a)]?).map fun b => b.toNat.toUInt8
    | none => "fault no-zmms"
  | .error e => s!"fault {e.replace " " "_"}"

def line (name : String) (i : Instr) (off : Nat) : IO Unit :=
  match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 hintX0 i with
  | some bs =>
    IO.println s!"{name}\t{String.join (bs.map hexB)}\t{off}\t{krakenAfter i off}\t{modelAfter bs off}"
  | none => IO.eprintln s!"no encoding: {name}"

def emit : IO Unit := do
  for (nm, u) in [("vmovups", true), ("vmovdqu", false)] do
    for (dir, st) in [("ld", false), ("st", true)] do
      for x in [3, 9] do
        for (fn, m) in forms do
          for off in [0, 4, 8] do
            let r := regs.getD x .mm0
            let rx : AvxRegOrMem .W128 := .avx (.xmm r)
            let ry : AvxRegOrMem .W256 := .avx (.ymm r)
            let ix : Instr := .avx .W64 .W128 (match u, st with
              | true, false => .vmovups rx (.mem m) | true, true => .vmovups (.mem m) rx
              | false, false => .vmovdqu rx (.mem m) | false, true => .vmovdqu (.mem m) rx)
            let iy : Instr := .avx .W64 .W256 (match u, st with
              | true, false => .vmovups ry (.mem m) | true, true => .vmovups (.mem m) ry
              | false, false => .vmovdqu ry (.mem m) | false, true => .vmovdqu (.mem m) ry)
            line s!"{nm}-{dir}-x{x}-{fn}-off{off}" ix off
            line s!"{nm}-{dir}-y{x}-{fn}-off{off}" iy off

end HwVexMem

#eval HwVexMem.emit
