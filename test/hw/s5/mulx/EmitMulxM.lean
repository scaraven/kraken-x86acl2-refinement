import KrakenRefinement.Ext.LayoutX

/-!
Stage S5 hardware cases for `mulx hi, lo, [m]` (`S_mulxMem`), 64 and 32 bits, with the operand
`[rsi + 8]` (no SIB byte) or `[r12 + r9*8 - 8]` (SIB, disp8), on register pairs with low and
REX-range registers in each field and `hi = lo`. The 16 data bytes live at `dataAddr`; the operand
is the 8 (or 4) bytes at `dataAddr + 8`. rsi = dataAddr, r12 = dataAddr + 8, r9 = 1, so both
forms read the same bytes. Values: the edges 0, 1, 2^32 - 1, 2^63, 2^64 - 1 and mixed values,
with nonzero upper halves at 32 bits. One line per case: name, hex bytes (`Enc.encodeAtX`), the
sixteen GPRs before (encoding order, rsp written as 0), the sixteen after one step of Kraken's
`Instr.interp` (executed, data memory included), then the 16 data bytes in hex. Run by
`mulx_mem_hw.c`, checked by `check_mulx_mem.py`, the model by `ModelMulxM.lean`.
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

def dataAddr : Nat := 0x7ffe00002000

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

def fill (k : Nat) : Nat := (0x0123456789abcdef * (k + 3) + 0x1111 * k) % 2 ^ 64

def start (x : Nat) : Reg64s :=
  let r := (List.range 16).foldl (fun r k => if k = 4 then r else
    r.set64 (gpr k) (BitVec.ofNat 64 (fill k))) ({} : Reg64s)
  (((r.set64 .rdx (BitVec.ofNat 64 x)).set64 .rsi (BitVec.ofNat 64 dataAddr)).set64 .r12
    (BitVec.ofNat 64 (dataAddr + 8))).set64 .r9 1#64

/-- The 16 data bytes: 8 filler bytes, then `y` little-endian. -/
def dataBytes (y : Nat) : List UInt8 :=
  (List.range 8).map (fun j => (0xa0 + j).toUInt8) ++
    (List.range 8).map fun j => ((y >>> (8 * j)) % 256).toUInt8

def krakenAfter (i : Instr) (r : Reg64s) (y : Nat) : Except String Reg64s :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.regs) <$> drive (i.interp
    { regs := r, dmem := (dataBytes y).At (BitVec.ofNat 64 dataAddr) } ⟨0, 8⟩
    (fun d' => Effects.done ⟨d', 8⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

/-- (hi, lo) as encoding numbers; never rsp, rsi, r9 or r12 (the address registers). -/
def pairs : List (Nat × Nat) :=
  [(0, 1), (8, 3), (1, 10), (13, 14), (5, 5), (2, 0), (7, 2), (15, 11), (2, 2)]

def mems : List (String × AddrExpr) :=
  [("b", ⟨some (.reg .rsi), none, .int64 8⟩),
   ("ix", ⟨some (.reg .r12), some ⟨.r9, .W64⟩, .int64 (-8)⟩)]

def vals : List (Nat × Nat) :=
  [(0, 0xffffffffffffffff), (1, 0xfedcba9876543210), (0xffffffff, 0xffffffff),
   (0x8000000000000000, 2), (0xffffffffffffffff, 0xffffffffffffffff),
   (0xdeadbeef00000003, 0xcafef00d80000001)]

def main : IO Unit := do
  let mut n := 0
  for (wn, w) in [("q", Width.W64), ("d", .W32)] do
    for (a, b) in pairs do
      for (mn, m) in mems do
        for (x, y) in vals do
          n := n + 1
          let i : Instr := match w with
            | .W64 => .regular .W64 .W64 (.mulx (.low (gpr a) .W64) (.low (gpr b) .W64) (.mem m))
            | _ => .regular .W64 .W32 (.mulx (.low (gpr a) .W32) (.low (gpr b) .W32) (.mem m))
          let nm := s!"mulx{wn}-{a}-{b}-{mn}-v{n}"
          let r := start x
          match Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ 0 ({}, {}) i,
              krakenAfter i r y with
          | some bs, .ok r' => do
            let before := String.intercalate "\t" ((List.range 16).map fun k =>
              if k = 4 then hex64 0 else hex64 (r.get64 (gpr k)).toNat)
            let after := String.intercalate "\t" ((List.range 16).map fun k =>
              if k = 4 then hex64 0 else hex64 (r'.get64 (gpr k)).toNat)
            IO.println
              s!"{nm}\t{String.join (bs.map hex)}\t{before}\t{after}\t{String.join ((dataBytes y).map hex)}"
          | none, _ => IO.eprintln s!"no encoding: {nm}"
          | _, .error e => IO.eprintln s!"{nm}: {e}"
