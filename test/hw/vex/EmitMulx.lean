import KrakenRefinement.Ext.LayoutX

/-!
Stage E13a hardware cases for `mulx hi, lo, src` with a register source (`MulxRR`), 64 and 32
bits, both prefix hints (`Enc.encodeAtX` always emits C4 for map 0F38, so the hint changes
nothing and the repeated bytes are skipped), on register triples with low registers, REX-range
registers in each field, `hi = lo`, and `src = rdx`; `rsp` is never used. Operand values are the
edges 0, 1, 2^32 - 1, 2^63, 2^64 - 1 and two mixed values, with nonzero upper halves at 32 bits.
One line per case: name, hex bytes, then the sixteen GPRs before (in encoding order rax rcx rdx
rbx rsp rbp rsi rdi r8..r15, `rsp` written as 0 and not used), then the sixteen after one step
of Kraken's `Instr.interp` (executed). Run by `vex_gpr_hw.c`, checked by `check_mulx.py`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Programs

def gprs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11,
  .r12, .r13, .r14, .r15]

def gpr (k : Nat) : Reg64 := gprs.getD k .rax

def hex64 (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 (v % 2 ^ 64))
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def hex (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

/-- Start registers: register `k` holds `fill k`, then `rdx` and `src` get the case values. -/
def fill (k : Nat) : Nat := (0x0123456789abcdef * (k + 3) + 0x1111 * k) % 2 ^ 64

def start (src x y : Nat) : Reg64s :=
  let r := (List.range 16).foldl (fun r k => if k = 4 then r else
    r.set64 (gpr k) (BitVec.ofNat 64 (fill k))) ({} : Reg64s)
  (r.set64 .rdx (BitVec.ofNat 64 x)).set64 (gpr src) (BitVec.ofNat 64 y)

def krakenAfter (i : Instr) (r : Reg64s) : Except String Reg64s :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.regs) <$> drive (i.interp { regs := r } ⟨0, 4⟩
    (fun d' => Effects.done ⟨d', 4⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

/-- (hi, lo, src) as encoding numbers. -/
def triples : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (8, 1, 3), (1, 9, 3), (1, 3, 10), (12, 13, 14), (5, 5, 6), (7, 6, 2), (2, 0, 2),
   (15, 2, 11), (2, 2, 2)]

def vals : List (Nat × Nat) :=
  [(0, 0xffffffffffffffff), (1, 0xfedcba9876543210), (0xffffffff, 0xffffffff),
   (0x8000000000000000, 2), (0xffffffffffffffff, 0xffffffffffffffff),
   (0x123456789abcdef0, 0x0fedcba987654321), (0xdeadbeef00000003, 0xcafef00d80000001)]

def main : IO Unit := do
  let seen ← IO.mkRef ([] : List (List UInt8))
  let mut n := 0
  for (wn, w) in [("q", Width.W64), ("d", .W32)] do
    for (a, b, c) in triples do
      for v3 in [false, true] do
        for (x, y) in vals do
          n := n + 1
          let i : Instr := match w with
            | .W64 => .regular .W64 .W64 (.mulx (.low (gpr a) .W64) (.low (gpr b) .W64)
                (.reg (.low (gpr c) .W64)))
            | _ => .regular .W64 .W32 (.mulx (.low (gpr a) .W32) (.low (gpr b) .W32)
                (.reg (.low (gpr c) .W32)))
          let nm := s!"mulx{wn}-{a}-{b}-{c}-v{n}"
          let r := start c x y
          match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 ({}, { vex3 := v3 }) i,
              krakenAfter i r with
          | some bs, .ok r' => do
            if v3 && (← seen.get).contains bs then continue
            seen.modify (bs :: ·)
            let before := String.intercalate "\t" ((List.range 16).map fun k =>
              if k = 4 then hex64 0 else hex64 (r.get64 (gpr k)).toNat)
            let after := String.intercalate "\t" ((List.range 16).map fun k =>
              if k = 4 then hex64 0 else hex64 (r'.get64 (gpr k)).toNat)
            IO.println s!"{nm}\t{String.join (bs.map hex)}\t{before}\t{after}"
          | none, _ => IO.eprintln s!"no encoding: {nm}"
          | _, .error e => IO.eprintln s!"{nm}: {e}"
