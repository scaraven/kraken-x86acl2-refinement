import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for round 4 stage P3, pass 2: the EVEX memory forms of `vmovdqu32`/`vmovdqa32`

The format and helpers of `Rows.lean` (one line `text|bytes|alternatives` per row; `check.py
WORK RowsE.lean` assembles every text with GNU as and LLVM MC). Every row has the hint
`disp := long`, so its text starts with `{disp32}`: when these rows were written the encoder
gave these forms a 32-bit displacement after every base register, as both assemblers do under
`{disp32}`. The default hint now gives the scaled 8-bit displacement (`disp8*N`) as the
assemblers do; those rows are in `test/genc/disp8n/RowsN.lean`.

Rows: `vmovdqu32` and `vmovdqa32`, load (`6f`) and store (`7f`), at 128, 256 and 512 bits, over the
operands `mems` of `Rows.lean` with the register cycling through 0-31 (EVEX.R̄' and R̄), at address
size 64; the same over three operands at address size 32 (`67` prefix); control rows the encoder
rejects: a memory-to-memory form (Kraken's syntax admits it) and `vprord`/`vpternlogd`/`vpsrld`
with a memory source (not intercepted).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def mms : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9,
  .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]

private def gpr : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10,
  .r11, .r12, .r13, .r14, .r15]

private def scales : List Width := [.W8, .W16, .W32, .W64]
private def disps : List Int64 := [0, 8, -128, 127, 128, -129, 0x12345678, -0x80000000]

/-- Memory operands: every base with each displacement, every index (not `rsp`) at every scale
with a base, `rip`-relative, no base with an index, absolute. -/
private def mems : List AddrExpr := Id.run do
  let mut out := []
  for (b, k) in gpr.zip (List.range 16) do
    for d in [disps.getD (k % 8) 0, disps.getD ((k + 3) % 8) 0] do
      out := out ++ [⟨some (.reg b), none, .int64 d⟩]
  for (x, k) in (gpr.filter (· != .rsp)).zip (List.range 15) do
    let b := gpr.getD ((k + 5) % 16) .rax
    out := out ++ [⟨some (.reg b), some ⟨x, scales.getD (k % 4) .W8⟩, .int64 (disps.getD (k % 8) 0)⟩]
  out := out ++ [⟨some .rip, none, .int64 0x40⟩, ⟨some .rip, none, .int64 (-0x1000)⟩,
    ⟨none, some ⟨.r9, .W64⟩, .int64 0x100⟩, ⟨none, some ⟨.rbp, .W8⟩, .int64 0⟩,
    ⟨none, none, .int64 0x1000⟩, ⟨none, none, .int64 0x7ffffff0⟩]
  return out

private def mems32 : List AddrExpr :=
  [⟨some (.reg .rax), none, .int64 0⟩, ⟨some (.reg .r13), none, .int64 8⟩,
   ⟨some (.reg .rsp), some ⟨.r10, .W32⟩, .int64 0x100⟩]

private def dflt : HintX := ({}, {})
private def v3 : HintX := ({}, { vex3 := true })
private def d32 : HintX := ({ disp := .long }, {})
private def alts : List HintX :=
  [({ swap := true }, {}), ({ noAcc := true }, {}), v3, ({ swap := true }, { vex3 := true })]

private def mm32 : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9,
  .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23,
  .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]

/-- The twelve EVEX memory forms with register `a` and operand `m` at address size `aw`. -/
private def evexOps (aw : Width) (a : RegMm) (m : AddrExpr) : List Instr :=
  let f (w : AvxWidth) (ctor : RegMm → AvxReg w) : List Instr :=
    [.avx aw w (.vmovdqu32 (.avx (ctor a)) (.mem m)), .avx aw w (.vmovdqu32 (.mem m) (.avx (ctor a))),
     .avx aw w (.vmovdqa32 (.avx (ctor a)) (.mem m)), .avx aw w (.vmovdqa32 (.mem m) (.avx (ctor a)))]
  f .W128 .xmm ++ f .W256 .ymm ++ f .W512 .zmm

private def evexRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (m, k) in mems.zip (List.range 1000) do
    out := out ++ (evexOps .W64 (mm32.getD ((7 * k) % 32) .mm0) m).map fun i => (d32, i)
  for (m, k) in mems32.zip (List.range 4) do
    out := out ++ (evexOps .W32 (mm32.getD (31 - k) .mm0) m).map fun i => (d32, i)
  return out

private def mem0 : AddrExpr := ⟨some (.reg .rdi), none, .int64 8⟩

private def controlRows : List (HintX × Instr) :=
  [(d32, .avx .W64 .W512 (.vmovdqu32 (.mem mem0) (.mem mem0))),
   (dflt, .avx .W64 .W256 (.vprord (.avx (.ymm .mm1)) (.mem mem0) (.int64 3))),
   (dflt, .avx .W64 .W512 (.vpternlogd (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) (.mem mem0)
     (.int64 3))),
   (dflt, .avx .W64 .W512 (.vpsrld (.avx (.zmm .mm1)) (.mem mem0) (.int64 3)))]

#eval do
  for ((h : HintX), (i : Instr)) in evexRows ++ controlRows do
    let t := Kraken.X64.ATT.instr i
    let t := if h.2.vex3 then "{vex3} " ++ t else t
    let t := if h.1.disp == Choice.long then "{disp32} " ++ t else t
    let enc (h : HintX) := (encodeAtX L0 0 h i).map hex |>.getD "none"
    IO.println s!"{t}|{enc h}|{";".intercalate (alts.map enc)}"
