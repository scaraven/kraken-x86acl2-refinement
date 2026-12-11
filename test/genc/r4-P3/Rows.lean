import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for round 4 stage P3: the memory forms of the stage-U2 operations

Prints one line `text|bytes|alternatives` per row, as `test/genc/u2/Rows.lean` does: Kraken's AT&T
text (`{vex3}` in front for the `vex3` rows, `{disp32}` for the rows under the hint `disp := long`),
`encodeAtX`'s bytes under the row's hint, and the bytes under the hints `swap`, `noAcc`, `vex3`,
`swap` with `vex3`. `check.py` (the U2 script) assembles every text with GNU as and LLVM MC.

Rows:
* `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` with an `m128` source,
  `vmovd`/`vmovq` from and to `m32`/`m64`, every one over the operands `mems` (all 16 base
  registers with no, 8-bit and 32-bit displacements, every index register but `rsp` at every
  scale, `rip`-relative, no base with an index, absolute) and xmm0-15, at address size 64;
* the same over three operands at address size 32 (`67` prefix; not an absolute operand, which
  Kraken's AT&T printer writes without an address-size mark, so the text is the 64-bit form);
* `{disp32}` rows (the hint `disp := long`) and `{vex3}` rows (VEX forms only);
* control rows the encoder rejects: EVEX memory forms (not intercepted), a memory destination of a
  legacy operation, `vmovq` between an xmm register and memory through `.vmovq`. Since pass 2 the
  first three (`vmovdqu32`/`vmovdqa32` with memory) are emitted and agree; their rows are in
  `RowsE.lean`.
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

private def x (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

/-- The ten memory forms with destination/source register `a`, operand `m`, immediate `i`. -/
private def ops (a : RegMm) (m : AddrExpr) (i : ConstExpr) : List (AvxOperation .W128) :=
  [.pshufb (x a) (.mem m), .palignr (x a) (.mem m) i, .pblendw (x a) (.mem m) i,
   .sha256rnds2 (x a) (.mem m), .sha256msg1 (x a) (.mem m), .sha256msg2 (x a) (.mem m),
   .vmovIn .W32 (.xmm a) (.mem m), .vmovIn .W64 (.xmm a) (.mem m),
   .vmovOut .W32 (.mem m) (.xmm a), .vmovOut .W64 (.mem m) (.xmm a)]

private def memRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (m, k) in mems.zip (List.range 1000) do
    let a := mms.getD (k % 16) .mm0
    let i : ConstExpr := .int64 (Int64.ofNat ((k * 37) % 256))
    let h := if k % 9 = 4 then v3 else if k % 9 = 7 then d32 else dflt
    -- `{vex3}` only on the VEX forms (the last four)
    out := out ++ ((ops a m i).zip (List.range 10)).map fun (op, j) =>
      (if h.2.vex3 && j < 6 then dflt else h, .avx .W64 .W128 op)
  for (m, k) in mems32.zip (List.range 4) do
    let a := mms.getD (15 - k) .mm0
    out := out ++ (ops a m (.int64 3)).map fun op => (dflt, .avx .W32 .W128 op)
  return out

private def mem0 : AddrExpr := ⟨some (.reg .rdi), none, .int64 8⟩

private def controlRows : List (HintX × Instr) :=
  [(dflt, .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm1)) (.mem mem0))),
   (dflt, .avx .W64 .W512 (.vmovdqa32 (.mem mem0) (.avx (.zmm .mm1)))),
   (dflt, .avx .W64 .W128 (.vmovdqu32 (.avx (.xmm .mm1)) (.mem mem0))),
   (dflt, .avx .W64 .W256 (.vprord (.avx (.ymm .mm1)) (.mem mem0) (.int64 3))),
   (dflt, .avx .W64 .W512 (.vpternlogd (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) (.mem mem0)
     (.int64 3))),
   (dflt, .avx .W64 .W128 (.vpsrld (x .mm1) (.mem mem0) (.int64 3)))]

#eval do
  for ((h : HintX), (i : Instr)) in memRows ++ controlRows do
    let t := Kraken.X64.ATT.instr i
    let t := if h.2.vex3 then "{vex3} " ++ t else t
    let t := if h.1.disp == Choice.long then "{disp32} " ++ t else t
    let enc (h : HintX) := (encodeAtX L0 0 h i).map hex |>.getD "none"
    IO.println s!"{t}|{enc h}|{";".intercalate (alts.map enc)}"
