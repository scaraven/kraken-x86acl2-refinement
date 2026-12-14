import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for the EVEX compressed displacement (`disp8*N`)

The format of `test/genc/r4-P3/Rows.lean` (one line `text|bytes|alternatives` per row);
`python3 -I test/genc/r4-P3/check.py WORK $PWD/test/genc/disp8n/RowsN.lean` assembles every text
with GNU as and LLVM MC and compares.

Rows: the 21 proved EVEX memory forms (`vmovdqu32`/`vmovdqa32` load and store, `vprord`, `vpsrld`
and `vpternlogd`, each at 128, 256 and 512 bits, so N = 16, 32, 64) at address size 64 under the
default hint, over operands whose displacement is chosen per N: multiples of N inside the 8-bit
range (±N, -128·N, 127·N, 3·N, -77·N), just outside it (128·N, -129·N), not multiples of N (N/2,
N + 4, 1, -1), 0 after every base (`rbp` and `r13` need a displacement byte, `rsp` and `r12` a
SIB byte), with an index register, `rip`-relative and with no base. Then the same forms under
`{disp8}` (hint `disp := short`: `disp8*N`, else a 32-bit displacement) on multiples of N in the
8-bit range (including 0 after `r9`, where `{disp8}` gives mod = 01 with byte 00 instead of
mod = 00), and on displacements where both assemblers fall back to a 32-bit displacement (not
multiples of N, or multiples outside the range); and under `{disp32}` on two operands. Last, the
21 forms at address size 32 (`67`) under the default hint on four operands (the encoder's
`disp8*N` there too; these cells are not proved). The alternatives are the
encoder's bytes under the other hints of `Rows.lean`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def gpr : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10,
  .r11, .r12, .r13, .r14, .r15]

private def scales : List Width := [.W8, .W16, .W32, .W64]

/-- Displacements for scale `N`. -/
private def dispsN (N : Int) : List Int :=
  [N, -N, -128 * N, 127 * N, 3 * N, -77 * N, 128 * N, -129 * N, N / 2, N + 4, 1, -1, 0]

/-- Memory operands for scale `N`. -/
private def memsN (N : Int) : List AddrExpr := Id.run do
  let mut out := []
  let ds := dispsN N
  for (d, k) in ds.zip (List.range 100) do
    out := out ++ [⟨some (.reg (gpr.getD ((3 * k) % 16) .rax)), none, .int64 (Int64.ofInt d)⟩]
  for b in [Reg64.rbp, .r13, .rsp, .r12, .rax] do
    out := out ++ [⟨some (.reg b), none, .int64 0⟩, ⟨some (.reg b), none, .int64 (Int64.ofInt N)⟩]
  for (x, k) in (gpr.filter (· != .rsp)).zip (List.range 15) do
    let b := gpr.getD ((k + 5) % 16) .rax
    out := out ++ [⟨some (.reg b), some ⟨x, scales.getD (k % 4) .W8⟩,
      .int64 (Int64.ofInt (ds.getD (k % ds.length) 0))⟩]
  out := out ++ [⟨some .rip, none, .int64 (Int64.ofInt N)⟩, ⟨none, some ⟨.r9, .W64⟩,
    .int64 (Int64.ofInt N)⟩, ⟨none, none, .int64 (Int64.ofInt (2 * N))⟩]
  return out

private def dflt : HintX := ({}, {})
private def d8 : HintX := ({ disp := .short }, {})
private def d32 : HintX := ({ disp := .long }, {})
private def alts : List HintX :=
  [({ swap := true }, {}), ({ noAcc := true }, {}), ({}, { vex3 := true }),
   ({ swap := true }, { vex3 := true })]

private def mm32 : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9,
  .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23,
  .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]

/-- The seven forms at address size `aw`, width `w` with registers `a`, `b`, operand `m`,
immediate `e`. -/
private def ops (aw : Width) (w : AvxWidth) (ctor : RegMm → AvxReg w) (a b : RegMm) (m : AddrExpr)
    (e : ConstExpr) : List Instr :=
  [.avx aw w (.vmovdqu32 (.avx (ctor a)) (.mem m)), .avx aw w (.vmovdqu32 (.mem m) (.avx (ctor a))),
   .avx aw w (.vmovdqa32 (.avx (ctor a)) (.mem m)), .avx aw w (.vmovdqa32 (.mem m) (.avx (ctor a))),
   .avx aw w (.vprord (.avx (ctor a)) (.mem m) e), .avx aw w (.vpsrld (.avx (ctor a)) (.mem m) e),
   .avx aw w (.vpternlogd (.avx (ctor a)) (.avx (ctor b)) (.mem m) e)]

private def opsAW (aw : Width) (w : AvxWidth) : RegMm → RegMm → AddrExpr → ConstExpr → List Instr :=
  match w with
  | .W128 => ops aw .W128 .xmm
  | .W256 => ops aw .W256 .ymm
  | .W512 => ops aw .W512 .zmm

private def opsW (w : AvxWidth) := opsAW .W64 w

private def rows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (w, N) in [(AvxWidth.W128, (16 : Int)), (.W256, 32), (.W512, 64)] do
    for (m, k) in (memsN N).zip (List.range 1000) do
      let is := opsW w (mm32.getD ((7 * k) % 32) .mm0) (mm32.getD ((11 * k + 5) % 32) .mm0) m
        (.int64 (Int64.ofNat ((13 * k) % 256)))
      out := out ++ is.map fun i => (dflt, i)
    for (d, k) in [N, -N, -128 * N, 127 * N, 5 * N, 0].zip (List.range 6) do
      let m : AddrExpr := ⟨some (.reg (gpr.getD (k + 4) .rax)), none, .int64 (Int64.ofInt d)⟩
      out := out ++ (opsW w (mm32.getD (31 - k) .mm0) .mm2 m (.int64 7)).map fun i => (d8, i)
    for (d, k) in [N + 4, N / 2, 1, 128 * N, -129 * N].zip (List.range 5) do
      let m : AddrExpr := ⟨some (.reg (gpr.getD (k + 9) .rax)), none, .int64 (Int64.ofInt d)⟩
      out := out ++ (opsW w (mm32.getD (26 - k) .mm0) .mm4 m (.int64 5)).map fun i => (d8, i)
    for d in [N, -128 * N] do
      let m : AddrExpr := ⟨some (.reg .rdx), none, .int64 (Int64.ofInt d)⟩
      out := out ++ (opsW w .mm9 .mm2 m (.int64 7)).map fun i => (d32, i)
    -- address size 32 (`67`), default hint: not proved, recorded as encoder evidence only
    for (m, k) in [(⟨some (.reg .rax), none, .int64 (Int64.ofInt N)⟩ : AddrExpr),
        ⟨some (.reg .r13), none, .int64 0⟩, ⟨some (.reg .rsp), some ⟨.r10, .W32⟩,
          .int64 (Int64.ofInt (-128 * N))⟩, ⟨some (.reg .rbx), none, .int64 (Int64.ofInt (N + 4))⟩
        ].zip (List.range 4) do
      out := out ++
        (opsAW .W32 w (mm32.getD (20 + k) .mm0) .mm3 m (.int64 9)).map fun i => (dflt, i)
  return out

#eval do
  for ((h : HintX), (i : Instr)) in rows do
    let t := Kraken.X64.ATT.instr i
    let t := if h.1.disp == Choice.long then "{disp32} " ++ t
      else if h.1.disp == Choice.short then "{disp8} " ++ t else t
    let enc (h : HintX) := (encodeAtX L0 0 h i).map hex |>.getD "none"
    IO.println s!"{t}|{enc h}|{";".intercalate (alts.map enc)}"
