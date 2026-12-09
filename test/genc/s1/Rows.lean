import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for stage S1: the encoder arms for the operations upstream Kraken added

Prints one line `text|bytes|alternatives` per row: Kraken's AT&T text (`ATT.instr`; with
`{vex3}` in front when the row uses the `vex3` hint), `encodeAtX`'s bytes (which is `encodeAt`
outside `isVexB`) under the row's hint (the default hint, or `vex3` for the `{vex3}` rows), and
the bytes under the other hints `swap`, `noAcc`, `vex3`, `swap` with `vex3`, separated by `;`.
`check.py` assembles every text with GNU as and LLVM MC and compares (test/genc/README.md,
"Stage S1").

Rows: `tzcnt lzcnt popcnt bsr` at W16/W32/W64 with register and memory sources; `xchg` at
W8-W64, register-register and with a memory operand; `rorx shlx shrx sarx` at W32/W64 with
register and memory sources; `vmovaps`/`vmovdqa` xmm/ymm register-register (both opcodes),
loads and stores. Registers 0-15 in every field, memory operands with every displacement class,
SIB with each scale, `rsp`/`rbp`/`r12`/`r13` bases, and address size 32 (`67`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def mem (b : Reg64) (i : Option (Reg64 × Width)) (d : Int64) : AddrExpr :=
  ⟨some (.reg b), i.map fun p => ⟨p.1, p.2⟩, .int64 d⟩

private def mems : List AddrExpr :=
  [mem .rdi none 0, mem .rsp none 8, mem .rbp none 0, mem .r13 none 0x100, mem .r12 none (-4),
   mem .rax (some (.rcx, .W32)) (-8), mem .r9 (some (.r14, .W64)) 0x12345,
   mem .rsi (some (.r8, .W8)) 0, mem .rbx (some (.rdx, .W16)) 127]

private def gpr : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10,
  .r11, .r12, .r13, .r14, .r15]

/-- Register pairs: every register in each position at least once, plus equal registers. -/
private def pairs : List (Reg64 × Reg64) :=
  (gpr.zip (gpr.reverse)) ++ [(.rax, .rax), (.r9, .r9), (.rcx, .r10)]

private def triples : List (Reg64 × Reg64 × Reg64) :=
  (gpr.zip ((gpr.drop 5 ++ gpr.take 5).zip (gpr.drop 11 ++ gpr.take 11))) ++
    [(.rax, .rax, .rax), (.r8, .rdx, .r8)]

private def mms : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9,
  .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]

private def dflt : HintX := ({}, {})
private def swp : HintX := ({ swap := true }, {})
private def v3 : HintX := ({}, { vex3 := true })
private def alts : List HintX :=
  [swp, ({ noAcc := true }, {}), v3, ({ swap := true }, { vex3 := true })]

private def bitRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for w in [Width.W16, .W32, .W64] do
    let mk (d : Reg64) (s : RegOrMem w) : List Instr :=
      [.regular .W64 w (.tzcnt (.low d w) s), .regular .W64 w (.lzcnt (.low d w) s),
       .regular .W64 w (.popcnt (.low d w) s), .regular .W64 w (.bsr (.low d w) s)]
    for (d, s) in pairs do
      out := out ++ (mk d (.reg (.low s w))).map ((dflt, ·))
    for (m, d) in mems.zip gpr do
      out := out ++ (mk d (.mem m)).map ((dflt, ·))
    -- address size 32
    out := out ++ [(dflt, .regular .W32 w (.tzcnt (.low .r11 w) (.mem (mem .rax none 4)))),
      (dflt, .regular .W32 w (.bsr (.low .rcx w) (.mem (mem .r8 (some (.rdi, .W32)) 0))))]
  return out

private def xchgRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for w in [Width.W16, .W32, .W64] do
    for (d, s) in pairs do
      out := out ++ [(dflt, .regular .W64 w (.xchg (.reg (.low d w)) (.low s w)))]
    for (m, s) in mems.zip gpr do
      out := out ++ [(dflt, .regular .W64 w (.xchg (.mem m) (.low s w)))]
  let r8 : List (Reg .W8) := [.low .rax .W8, .low .rcx .W8, .ah, .ch, .dh, .bh, .low .rsi .W8,
    .low .rdi .W8, .low .r8 .W8, .low .r15 .W8, .low .rbx .W8]
  for a in r8 do
    for b in r8 do
      out := out ++ [(dflt, .regular .W64 .W8 (.xchg (.reg a) b))]
  out := out ++ [(dflt, .regular .W64 .W8 (.xchg (.mem (mem .rdi none 1)) (.low .rsi .W8))),
    (dflt, .regular .W64 .W8 (.xchg (.mem (mem .rdi none 1)) .ah))]
  return out

private def bmi2Rows : List (HintX × Instr) := Id.run do
  let mut out := []
  for w in [Width.W32, .W64] do
    let mk (d s c : Reg64) (x : RegOrMem w) : List Instr :=
      [.regular .W64 w (.rorx (.low d w) x (.int64 (Int64.ofNat ((regNum s * 7) % 64)))),
       .regular .W64 w (.shlx (.low d w) x (.low c w)),
       .regular .W64 w (.shrx (.low d w) x (.low c w)),
       .regular .W64 w (.sarx (.low d w) x (.low c w))]
    for (d, s, c) in triples do
      out := out ++ (mk d s c (.reg (.low s w))).map ((dflt, ·))
    for (m, d) in mems.zip gpr do
      out := out ++ (mk d .rdx .r11 (.mem m)).map ((dflt, ·))
    out := out ++ (mk .rcx .rdx .rbx (.reg (.low .rdx w))).map ((v3, ·))
    out := out ++ [(dflt, .regular .W32 w (.shlx (.low .r9 w) (.mem (mem .rax none 4)) (.low .rbx w)))]
  out := out ++ [(dflt, .regular .W64 .W64 (.rorx (.low .rax .W64) (.reg (.low .rcx .W64)) (.int64 255))),
    (dflt, .regular .W64 .W32 (.rorx (.low .rax .W32) (.reg (.low .rcx .W32)) (.int64 (-1))))]
  return out

private def vmovRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (a, b) in mms.zip mms.reverse ++ [(.mm3, .mm3)] do
    out := out ++ [(dflt, .avx .W64 .W128 (.vmovaps (.avx (.xmm a)) (.avx (.xmm b)))),
      (dflt, .avx .W64 .W128 (.vmovdqa (.avx (.xmm a)) (.avx (.xmm b)))),
      (dflt, .avx .W64 .W256 (.vmovaps (.avx (.ymm a)) (.avx (.ymm b)))),
      (dflt, .avx .W64 .W256 (.vmovdqa (.avx (.ymm a)) (.avx (.ymm b))))]
  for (m, a) in mems.zip mms do
    out := out ++ [(dflt, .avx .W64 .W128 (.vmovaps (.avx (.xmm a)) (.mem m))),
      (dflt, .avx .W64 .W128 (.vmovdqa (.avx (.xmm a)) (.mem m))),
      (dflt, .avx .W64 .W256 (.vmovaps (.avx (.ymm a)) (.mem m))),
      (dflt, .avx .W64 .W256 (.vmovdqa (.avx (.ymm a)) (.mem m))),
      (dflt, .avx .W64 .W128 (.vmovaps (.mem m) (.avx (.xmm a)))),
      (dflt, .avx .W64 .W128 (.vmovdqa (.mem m) (.avx (.xmm a)))),
      (dflt, .avx .W64 .W256 (.vmovaps (.mem m) (.avx (.ymm a)))),
      (dflt, .avx .W64 .W256 (.vmovdqa (.mem m) (.avx (.ymm a))))]
  out := out ++ [(v3, .avx .W64 .W128 (.vmovaps (.avx (.xmm .mm1)) (.avx (.xmm .mm2)))),
    (v3, .avx .W64 .W256 (.vmovdqa (.avx (.ymm .mm1)) (.mem (mem .rdi none 0))))]
  return out

#eval do
  for ((h : HintX), (i : Instr)) in bitRows ++ xchgRows ++ bmi2Rows ++ vmovRows do
    let t := Kraken.X64.ATT.instr i
    let t := if h.2.vex3 then "{vex3} " ++ t else t
    let enc (h : HintX) := (encodeAtX L0 0 h i).map hex |>.getD "none"
    IO.println s!"{t}|{enc h}|{";".intercalate (alts.map enc)}"
