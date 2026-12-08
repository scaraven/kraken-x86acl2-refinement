import KrakenRefinement.Ext.LayoutX

/-!
Stage E10 hardware cases: the bytes `Enc.encodeAtX` emits for every `SseMovRR` mnemonic, with
and without the hint's `swap` (load or store opcode), on a few register pairs (low, REX.R, REX.B,
both, and destination = source). One line per case: name, hex bytes, destination, source.
-/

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

def main : IO Unit := do
  for (nm, mk) in mnems do
    for (d, s) in pairs do
      for sw in [false, true] do
        let h : Enc.HintX := ({ swap := sw }, {})
        match Enc.encodeAtX ⟨fun _ => 0, fun _ => 0⟩ 0 h (.avx .W64 .W128 (mk (regs.getD d .mm0) (regs.getD s .mm0))) with
        | some bs =>
          IO.println s!"{nm}-x{d}-x{s}-{if sw then "st" else "ld"}\t{String.join (bs.map hex)}\t{d}\t{s}"
        | none => IO.eprintln s!"no encoding: {nm} {d} {s} {sw}"
