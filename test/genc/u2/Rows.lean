import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for stage U2: the encoder arms of the operations with hand-written semantics

Prints one line `text|bytes|alternatives` per row, as `test/genc/s1/Rows.lean` does: Kraken's
AT&T text (`ATT.instr`, with `{vex3}` in front for the `vex3` rows), `encodeAtX`'s bytes under
the row's hint, and the bytes under the hints `swap`, `noAcc`, `vex3`, `swap` with `vex3`.
`check.py` (the S1 script, given this file) assembles every text with GNU as and LLVM MC.

Rows (register operands; `encodeAtX` covers no memory form of these operations):
* `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2`: xmm0-15 in both
  fields (pairs (k, 15-k) and (k, (k+5) mod 16)), immediates 0, 1, 15, 16, 31, 32, 255;
* `vmovd`/`vmovq` in both directions with all 16 general registers and xmm0-15, `vmovq xmm, xmm`,
  `vpsrld` xmm/ymm with immediates, and `{vex3}` rows;
* EVEX `vmovdqu32`, `vmovdqa32` (both opcodes), `vprord`, `vpternlogd`, at 128/256/512 bits, and
  `vpsrld` zmm, with registers 0-31 in every field;
* EVEX `vmovdqu32`, `vmovdqa32` register to register under the `swap` hint (the `7F` form), as
  `vmovdqu32.s`/`vmovdqa32.s`, the store-form spelling both assemblers accept;
* control rows the encoder rejects: memory operands, xmm16+ in a VEX-only form, `vpsrld` xmm16.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def mmAll : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9,
  .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22,
  .mm23, .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]
private def mms : List RegMm := mmAll.take 16

private def gpr : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10,
  .r11, .r12, .r13, .r14, .r15]

private def rot {α} (l : List α) (k : Nat) : List α := l.drop k ++ l.take k

/-- Pairs of registers: each register in each position, with several partners. -/
private def pairs {α} (l : List α) : List (α × α) :=
  l.zip l.reverse ++ l.zip (rot l 5) ++ l.zip l

private def dflt : HintX := ({}, {})
private def v3 : HintX := ({}, { vex3 := true })
private def alts : List HintX :=
  [({ swap := true }, {}), ({ noAcc := true }, {}), v3, ({ swap := true }, { vex3 := true })]

private def imms : List Int64 := [0, 1, 15, 16, 31, 32, 255]
private def ci (k : Int64) : ConstExpr := .int64 k

private def x (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

private def legacyRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for ((a, b), k) in (pairs mms).zip (List.range 48) do
    let i := ci (imms.getD (k % 7) 0)
    out := out ++ [.pshufb (x a) (x b), .palignr (x a) (x b) i, .pblendw (x a) (x b) i,
      .sha256rnds2 (x a) (x b), .sha256msg1 (x a) (x b), .sha256msg2 (x a) (x b)].map
      fun op => (dflt, .avx .W64 .W128 op)
  return out

private def vexRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for ((r, a), k) in (gpr.zip mms ++ gpr.zip mms.reverse).zip (List.range 32) do
    let h := if k % 8 = 7 then v3 else dflt
    out := out ++ [(h, .avx .W64 .W128 (.vmovIn .W32 (.xmm a) (.reg (.low r .W32)))),
      (h, .avx .W64 .W128 (.vmovIn .W64 (.xmm a) (.reg (.low r .W64)))),
      (h, .avx .W64 .W128 (.vmovOut .W32 (.reg (.low r .W32)) (.xmm a))),
      (h, .avx .W64 .W128 (.vmovOut .W64 (.reg (.low r .W64)) (.xmm a)))]
  for ((a, b), k) in (pairs mms).zip (List.range 48) do
    let h := if k % 8 = 7 then v3 else dflt
    let i := ci (imms.getD (k % 7) 0)
    out := out ++ [(h, .avx .W64 .W128 (.vmovq (.xmm a) (.xmm b))),
      (h, .avx .W64 .W128 (.vpsrld (x a) (x b) i)),
      (h, .avx .W64 .W256 (.vpsrld (.avx (.ymm a)) (.avx (.ymm b)) i))]
  return out

private def evexRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (((a, b), c), k) in ((pairs mmAll).zip (rot mmAll 11 ++ rot mmAll 3 ++ mmAll)).zip
      (List.range 96) do
    let i := ci (imms.getD (k % 7) 0)
    let ops (w : AvxWidth) (mk : RegMm → AvxReg w) : List Instr :=
      [.avx .W64 w (.vmovdqu32 (.avx (mk a)) (.avx (mk b))),
       .avx .W64 w (.vmovdqa32 (.avx (mk a)) (.avx (mk b))),
       .avx .W64 w (.vprord (.avx (mk a)) (.avx (mk b)) i),
       .avx .W64 w (.vpternlogd (.avx (mk a)) (.avx (mk b)) (.avx (mk c)) i)]
    out := out ++ (ops .W128 .xmm ++ ops .W256 .ymm ++ ops .W512 .zmm).map ((dflt, ·)) ++
      [(dflt, .avx .W64 .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) i))]
  return out

private def swp : HintX := ({ swap := true }, {})

/-- The `7F` (store-form) encoding of the register moves, selected by `swap`. -/
private def swapRows : List (HintX × Instr) := Id.run do
  let mut out := []
  for (a, b) in (pairs mmAll).take 32 do
    out := out ++ [(swp, .avx .W64 .W128 (.vmovdqu32 (.avx (.xmm a)) (.avx (.xmm b)))),
      (swp, .avx .W64 .W128 (.vmovdqa32 (.avx (.xmm a)) (.avx (.xmm b)))),
      (swp, .avx .W64 .W256 (.vmovdqu32 (.avx (.ymm a)) (.avx (.ymm b)))),
      (swp, .avx .W64 .W256 (.vmovdqa32 (.avx (.ymm a)) (.avx (.ymm b)))),
      (swp, .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm a)) (.avx (.zmm b)))),
      (swp, .avx .W64 .W512 (.vmovdqa32 (.avx (.zmm a)) (.avx (.zmm b))))]
  return out

private def mem0 : AddrExpr := ⟨some (.reg .rdi), none, .int64 8⟩

private def controlRows : List (HintX × Instr) :=
  [(dflt, .avx .W64 .W128 (.pshufb (x .mm1) (.mem mem0))),
   (dflt, .avx .W64 .W128 (.sha256rnds2 (x .mm1) (.mem mem0))),
   (dflt, .avx .W64 .W128 (.vmovIn .W64 (.xmm .mm1) (.mem mem0))),
   (dflt, .avx .W64 .W128 (.vmovOut .W32 (.mem mem0) (.xmm .mm1))),
   (dflt, .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm1)) (.mem mem0))),
   (dflt, .avx .W64 .W512 (.vmovdqa32 (.mem mem0) (.avx (.zmm .mm1)))),
   (dflt, .avx .W64 .W128 (.vmovq (.xmm .mm17) (.xmm .mm1))),
   (dflt, .avx .W64 .W128 (.vpsrld (x .mm17) (x .mm1) (ci 3))),
   (dflt, .avx .W64 .W128 (.vmovIn .W32 (.xmm .mm20) (.reg (.low .rax .W32))))]

#eval do
  for ((h : HintX), (i : Instr)) in legacyRows ++ vexRows ++ evexRows ++ controlRows ++ swapRows do
    let t := Kraken.X64.ATT.instr i
    -- the `swap` rows: `vmovdqa32 %x, %y` -> `vmovdqa32.s %x, %y`
    let t := if h.1.swap then (t.splitOn " ").head! ++ ".s " ++ " ".intercalate (t.splitOn " ").tail
      else t
    let t := if h.2.vex3 then "{vex3} " ++ t else t
    let enc (h : HintX) := (encodeAtX L0 0 h i).map hex |>.getD "none"
    IO.println s!"{t}|{enc h}|{";".intercalate (alts.map enc)}"
