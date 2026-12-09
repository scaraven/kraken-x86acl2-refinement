import KrakenRefinement.Ext.LayoutX

/-!
Stage E13a hardware cases for `vpaddd` with three registers (`VexPaddRR`), xmm and ymm, both
source orders the encoder emits (`swap`) and both prefix hints (`vex3`), on register triples
with low registers, VEX.R, VEX.B (ModRM.rm ≥ 8), VEX.vvvv ≥ 8, and repeated registers. A case
whose bytes repeat an earlier case is skipped; each case is named by the prefix byte emitted.
One line per case, in the format of `test/hw/vex/Emit.lean` (run by `test/hw/sse/sse_hw.c`):
name, hex bytes, destination, first source, second source, then Kraken's result zmm0..zmm15
(64 bytes each) after one step of `Instr.interp` (executed) from the start registers `seed`.
The width is encoded in the name (`-x`/`-y`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Programs

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def reg (k : Nat) : RegMm := regs.getD k .mm0

def hex (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 ((List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0)

def seed : RegZmms := (List.range 16).foldl (fun z k => z.set512 (reg k) (seedVal k)) {}

def bytesHex (v : BitVec 512) : String :=
  String.join ((List.range 64).map fun j => hex (UInt8.ofNat ((v.toNat >>> (8 * j)) % 256)))

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

def krakenAfter (i : Instr) : Except String RegZmms :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.zmms) <$> drive (i.interp { zmms := seed } ⟨0, 4⟩
    (fun d' => Effects.done ⟨d', 4⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

def triples : List (Nat × Nat × Nat) :=
  [(1, 2, 3), (9, 2, 3), (1, 10, 3), (1, 2, 11), (12, 13, 14), (4, 4, 5), (6, 7, 6), (8, 8, 8),
   (0, 15, 7)]

def main : IO Unit := do
  let seen ← IO.mkRef ([] : List (List UInt8))
  for (wn, w) in [("x", AvxWidth.W128), ("y", .W256)] do
    for (a, b, c) in triples do
      for sw in [false, true] do
        for v3 in [false, true] do
          let i : Instr := match w with
            | .W128 => .avx .W64 .W128 (.vpaddd (.avx (.xmm (reg a))) (.avx (.xmm (reg b)))
                (.avx (.xmm (reg c))))
            | _ => .avx .W64 .W256 (.vpaddd (.avx (.ymm (reg a))) (.avx (.ymm (reg b)))
                (.avx (.ymm (reg c))))
          let nm := s!"vpaddd-{wn}{a}-{b}-{c}-{if sw then "sw" else "ns"}"
          match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 ({ swap := sw }, { vex3 := v3 }) i,
              krakenAfter i with
          | some bs, .ok z => do
            if (← seen.get).contains bs then continue
            seen.modify (bs :: ·)
            let zs := String.intercalate "\t" (regs.map fun r => bytesHex (z.get512 r))
            IO.println s!"{nm}-{hex (bs.headD 0)}\t{String.join (bs.map hex)}\t{a}\t{b}\t{c}\t{zs}"
          | none, _ => IO.eprintln s!"no encoding: {nm}"
          | _, .error e => IO.eprintln s!"{nm}: {e}"
