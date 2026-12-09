import KrakenRefinement.Ext.LayoutX

/-!
Stage E12 hardware cases: the bytes `Enc.encodeAtX` emits for every `VexMovRR` row (`vmovups`
and `vmovdqu`, xmm and ymm) with the load and the store opcode (`swap`) and the `C5` and `C4`
prefixes (`vex3`), on a few register pairs (low, VEX.R, VEX.B, both, destination = source), and
for `vzeroupper` (`C5` and `C4`). A case whose bytes repeat an earlier case is skipped
(ModRM.rm ≥ 8 forces `C4`; the two `vzeroupper` width tags share their bytes), and each case is
named by the prefix byte emitted. One line per case: name, hex bytes, destination, source, width
in bytes of the move (0 for `vzeroupper`), then Kraken's result: zmm0..zmm15 (64 bytes each,
byte 0 first) after one step of the instruction (`Instr.interp`, executed) from the start
registers `seed` that `test/hw/sse/sse_hw.c` also loads.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Programs

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def reg (k : Nat) : RegMm := regs.getD k .mm0

/-- Name, width in bytes, and the instruction for destination `a`, source `b`. -/
def moves : List (String × Nat × (Nat → Nat → Instr)) :=
  [("vmovups-x", 16, fun a b =>
      .avx .W64 .W128 (.vmovups (.avx (.xmm (reg a))) (.avx (.xmm (reg b))))),
   ("vmovdqu-x", 16, fun a b =>
      .avx .W64 .W128 (.vmovdqu (.avx (.xmm (reg a))) (.avx (.xmm (reg b))))),
   ("vmovups-y", 32, fun a b =>
      .avx .W64 .W256 (.vmovups (.avx (.ymm (reg a))) (.avx (.ymm (reg b))))),
   ("vmovdqu-y", 32, fun a b =>
      .avx .W64 .W256 (.vmovdqu (.avx (.ymm (reg a))) (.avx (.ymm (reg b)))))]

def pairs : List (Nat × Nat) := [(1, 2), (9, 2), (3, 12), (14, 15), (5, 5), (0, 7)]

def hex (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

/-- Byte `j` of register `k` at the start (the same formula as `sse_hw.c`). -/
def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 ((List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0)

def seed : RegZmms := (List.range 16).foldl (fun z k => z.set512 (reg k) (seedVal k)) {}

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
  (·.data.zmms) <$> drive (i.interp { zmms := seed } ⟨0, 4⟩
    (fun d' => Effects.done ⟨d', 4⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

/-- Print one case, named by the prefix byte actually emitted (`c5` or `c4`; ModRM.rm ≥ 8 forces
`c4`), unless its bytes were already printed (`seen`). -/
def emit (seen : IO.Ref (List (List UInt8))) (nm : String) (h : Enc.HintX) (i : Instr)
    (d s w : Nat) : IO Unit :=
  match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 h i, krakenAfter i with
  | some bs, .ok z => do
    if (← seen.get).contains bs then return
    seen.modify (bs :: ·)
    let zs := String.intercalate "\t" (regs.map fun r => bytesHex (z.get512 r))
    let pre := hex (bs.headD 0)
    IO.println s!"{nm}-{pre}\t{String.join (bs.map hex)}\t{d}\t{s}\t{w}\t{zs}"
  | none, _ => IO.eprintln s!"no encoding: {nm}"
  | _, .error e => IO.eprintln s!"{nm}: {e}"

/-- Every case of `moves` × `pairs` × both opcodes × both prefix hints, then `vzeroupper` under
both prefix hints and both width tags; byte strings already printed are skipped. -/
def main : IO Unit := do
  let seen ← IO.mkRef []
  for (nm, w, mk) in moves do
    for (d, s) in pairs do
      for sw in [false, true] do
        for v3 in [false, true] do
          emit seen s!"{nm}{d}-{s}-{if sw then "st" else "ld"}"
            ({ swap := sw }, { vex3 := v3 }) (mk d s) d s w
  for v3 in [false, true] do
    for aw in [AvxWidth.W128, .W256] do
      emit seen "vzeroupper" ({}, { vex3 := v3 }) (.avx .W64 aw .vzeroupper) 0 0 0
