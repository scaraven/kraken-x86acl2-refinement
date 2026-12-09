import KrakenRefinement.Ext.LayoutX

/-!
Stage E10 hardware cases: the bytes `Enc.encodeAtX` emits for every `SseMovRR` mnemonic, with
and without the hint's `swap` (load or store opcode), on a few register pairs (low, REX.R, REX.B,
both, and destination = source). One line per case: name, hex bytes, destination, source, then
Kraken's result: zmm0..zmm15 (64 bytes each, byte 0 first) after one step of the instruction
(`Instr.interp`, executed) from the start registers `seed` that `sse_hw.c` also loads.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Programs

def mnems : List (String × (RegMm → RegMm → AvxOperation .W128)) :=
  [("movups", fun a b => .movups (.avx (.xmm a)) (.avx (.xmm b))),
   ("movaps", fun a b => .movaps (.avx (.xmm a)) (.avx (.xmm b))),
   ("movdqu", fun a b => .movdqu (.avx (.xmm a)) (.avx (.xmm b))),
   ("movdqa", fun a b => .movdqa (.avx (.xmm a)) (.avx (.xmm b)))]

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def pairs : List (Nat × Nat) := [(1, 2), (9, 2), (3, 12), (14, 15), (5, 5), (0, 7)]

def hex (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

/-- Byte `j` of register `k` at the start (the same formula as `sse_hw.c`). -/
def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 ((List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0)

def seed : RegZmms := (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (seedVal k)) {}

def bytesHex (v : BitVec 512) : String :=
  String.join ((List.range 64).map fun j => hex (UInt8.ofNat ((v.toNat >>> (8 * j)) % 256)))

/-- Follow Kraken's effect tree to its result, granting the access checks; any other node (an
undefined value, a fault, an unimplemented instruction) is an error. -/
partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

/-- Kraken's vector registers after one step of `i` from `seed`, or an error message. -/
def krakenAfter (i : Instr) : Except String RegZmms :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.zmms) <$> drive (i.interp { zmms := seed } ⟨0, 4⟩ (fun d' => Effects.done ⟨d', 4⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

def main : IO Unit := do
  for (nm, mk) in mnems do
    for (d, s) in pairs do
      for sw in [false, true] do
        let h : Enc.HintX := ({ swap := sw }, {})
        let i : Instr := .avx .W64 .W128 (mk (regs.getD d .mm0) (regs.getD s .mm0))
        match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 h i, krakenAfter i with
        | some bs, .ok z =>
          let zs := String.intercalate "\t" (regs.take 16 |>.map fun r => bytesHex (z.get512 r))
          IO.println s!"{nm}-x{d}-x{s}-{if sw then "st" else "ld"}\t{String.join (bs.map hex)}\t{d}\t{s}\t{zs}"
        | none, _ => IO.eprintln s!"no encoding: {nm} {d} {s} {sw}"
        | _, .error e => IO.eprintln s!"{nm} {d} {s}: {e}"
