import KrakenRefinement.Ext.LayoutX

/-!
Stage E14 hardware cases for the legacy SSE `paddd xmm, xmm` and `pshufd xmm, xmm, imm8`
(`SseArithRR`): register pairs with low registers, REX.R (destination ≥ 8), REX.B (source ≥ 8),
both, and repeated registers; for `pshufd` twelve immediates (identity, reversal, broadcasts,
rotations, and immediates written as negative values or label-free expressions, which the encoder
truncates to a byte; every immediate here denotes a distinct byte, and `emit` skips any case whose
bytes were already emitted). One line per case, in the format of `test/hw/vex/EmitPadd.lean` (run by
`test/hw/sse/sse_hw.c`): name, hex bytes, destination, source, the immediate byte (0 for `paddd`),
then Kraken's result zmm0..zmm15 (64 bytes each) after one step of `Instr.interp` (executed) from
the start registers `seed`. The bytes are those `Enc.encodeAtX` emits under the default hint.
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

def krakenAfter (i : Instr) (len : Nat) : Except String RegZmms :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.zmms) <$> drive (i.interp { zmms := seed } ⟨0, Int64.ofNat len⟩
    (fun d' => Effects.done ⟨d', Int64.ofNat len⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

def pairs : List (Nat × Nat) :=
  [(1, 2), (9, 2), (1, 10), (12, 13), (4, 4), (8, 8), (0, 15), (15, 0)]

/-- Immediates as Kraken constant expressions, with the byte they denote. -/
def imms : List (ConstExpr × Nat) :=
  [(.int64 0x00, 0x00), (.int64 0x1b, 0x1b), (.int64 0xe4, 0xe4), (.int64 0xff, 0xff),
   (.int64 0x4e, 0x4e), (.int64 0xb1, 0xb1), (.int64 0x39, 0x39), (.int64 0x93, 0x93),
   (.int64 0x27, 0x27), (.int64 (-2), 0xfe), (.int64 (-128), 0x80),
   (.sub (.int64 0x100) (.int64 0x8d), 0x73)]

def emit (seen : IO.Ref (List (List UInt8))) (nm : String) (i : Instr) (a b ib : Nat) :
    IO Unit := do
  match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 ({}, {}) i with
  | none => IO.eprintln s!"no encoding: {nm}"
  | some bs =>
    if (← seen.get).contains bs then return
    seen.modify (bs :: ·)
    match krakenAfter i bs.length with
    | .error e => IO.eprintln s!"{nm}: {e}"
    | .ok z =>
      let zs := String.intercalate "\t" (regs.map fun r => bytesHex (z.get512 r))
      IO.println s!"{nm}\t{String.join (bs.map hex)}\t{a}\t{b}\t{ib}\t{zs}"

def main : IO Unit := do
  let seen ← IO.mkRef ([] : List (List UInt8))
  for (a, b) in pairs do
    emit seen s!"paddd-{a}-{b}"
      (.avx .W64 .W128 (.paddd (.avx (.xmm (reg a))) (.avx (.xmm (reg b))))) a b 0
    for (e, ib) in imms do
      emit seen s!"pshufd-{a}-{b}-{hex (UInt8.ofNat ib)}"
        (.avx .W64 .W128 (.pshufd (.avx (.xmm (reg a))) (.avx (.xmm (reg b))) e)) a b ib
