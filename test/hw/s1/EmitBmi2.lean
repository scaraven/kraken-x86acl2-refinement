import KrakenRefinement.Ext.LayoutX

/-!
Stage S1 hardware cases for the BMI2 operations `rorx d, src, imm8` and `shlx`/`shrx`/`sarx d,
src, cnt` with a register source, at 32 and 64 bits, both prefix hints where they give different
bytes (`Enc.encodeAtX`; map 0F38/0F3A always takes C4, so the hint changes nothing and the
repeated bytes are skipped). Register triples (dst, src, cnt) cover low and REX-range registers
in each field and every coincidence (dst = src, dst = cnt, src = cnt, all three); `rsp` is never
used. Source values: sign bit set or clear, nonzero upper half at 32 bits; counts and immediates:
0, 1, width - 1, width, width + 1, 63, 64, 255 and values with bits above the mask.
One line per case, as `test/hw/vex/EmitMulx.lean`: name, hex bytes, the sixteen GPRs before (in
encoding order, `rsp` as 0), the sixteen after one step of Kraken's `Instr.interp` (executed).
Run by `test/hw/vex/vex_gpr_hw.c`, checked by `check_bmi2.py`, and on the model by
`test/hw/vex/ModelMulx.lean` (which compares any GPR-only instruction's model result with the
line's Kraken result). Run from the repository root:

  timeout 600 lake env lean --run test/hw/s1/EmitBmi2.lean > WORKDIR/bmi2.tsv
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

def fill (k : Nat) : Nat := (0x0123456789abcdef * (k + 3) + 0x1111 * k) % 2 ^ 64

/-- Start registers: register `k` holds `fill k`, then `cnt` gets `c` and `src` gets `x`
(so when they coincide the source value wins). -/
def start (src cnt x c : Nat) : Reg64s :=
  let r := (List.range 16).foldl (fun r k => if k = 4 then r else
    r.set64 (gpr k) (BitVec.ofNat 64 (fill k))) ({} : Reg64s)
  (r.set64 (gpr cnt) (BitVec.ofNat 64 c)).set64 (gpr src) (BitVec.ofNat 64 x)

def krakenAfter (i : Instr) (r : Reg64s) : Except String Reg64s :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  (·.data.regs) <$> drive (i.interp { regs := r } ⟨0, 4⟩
    (fun d' => Effects.done ⟨d', 4⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

/-- (dst, src, cnt) as encoding numbers. -/
def triples : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (9, 1, 3), (1, 10, 3), (1, 3, 11), (12, 13, 14), (5, 5, 6), (7, 6, 7), (2, 0, 0),
   (15, 2, 8), (2, 2, 2)]

def srcs : List Nat := [0x8000000000000001, 0xfedcba9876543210, 0x00000000c0000005,
  0x123456789abcdef0]

def counts : List Nat := [0, 1, 31, 32, 33, 63, 64, 255, 0xffffffffffffffe1]

def main : IO Unit := do
  let seen ← IO.mkRef ([] : List (List UInt8))
  let mut n := 0
  for (wn, w) in [("q", Width.W64), ("d", .W32)] do
    for op in ["rorx", "shlx", "shrx", "sarx"] do
      for (a, b, c) in triples do
        for v3 in [false, true] do
          for (x, k) in srcs.zip counts ++ counts.map ((0xfedcba9876543210, ·)) do
            n := n + 1
            let d : Reg w := .low (gpr a) w
            let s : RegOrMem w := .reg (.low (gpr b) w)
            let cr : Reg w := .low (gpr c) w
            let i : Instr := .regular .W64 w (match op with
              | "rorx" => .rorx d s (.int64 (Int64.ofNat (k % 256)))
              | "shlx" => .shlx d s cr
              | "shrx" => .shrx d s cr
              | _ => .sarx d s cr)
            let imm := if op = "rorx" then k % 256 else 0
            let nm := s!"{op}{wn}-{a}-{b}-{c}-{imm}-v{n}"
            -- rorx reads no count register: `c` is only a third register seeded with `k`
            let r := start b c x k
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
