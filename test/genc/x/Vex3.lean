import KrakenRefinement.Encoder.Vex
import KrakenRefinement.Encoder.Hints

/-!
# G-enc mode x, fixed rows the random gate cannot reach (stage E9)

Assemblers never choose the three-byte `c4` prefix where `c5` would do, and the mode-x generator
draws `pshufd` immediates in 0..255 only. Each line printed here is `text|bytes`: the AT&T text
(with `{vex3}` when the row uses the `vex3` hint) and `encodeAtX`'s bytes. `vex3_check.py`
assembles every text with GNU as and LLVM MC and compares (README, "Mode x").
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
private def v3 : HintX := ({}, { vex3 := true })
/-- A memory operand: base, index with scale (as a `Width`: W8 is ×1, W64 is ×8), displacement. -/
private def mem (b : Option Reg64) (i : Option (Reg64 × Width)) (d : Int64) : AddrExpr :=
  ⟨b.map .reg, i.map fun p => ⟨p.1, p.2⟩, .int64 d⟩

private def rows : List (String × HintX × Instr) := [
  ("{vex3} vmovdqu (%rdi),%ymm0", v3,
    .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm0)) (.mem (mem (some .rdi) none 0)))),
  ("{vex3} vpaddd %ymm2,%ymm1,%ymm0", v3,
    .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))),
  ("{vex3} vzeroupper", v3, .avx .W64 .W128 .vzeroupper),
  ("{vex3} vmovups %xmm1,%xmm0", v3,
    .avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))),
  ("{vex3} vmovdqu %xmm3,16(%rsp)", v3,
    .avx .W64 .W128 (.vmovdqu (.mem (mem (some .rsp) none 16)) (.avx (.xmm .mm3)))),
  ("{vex3} vpaddd (%rbp),%ymm15,%ymm8", v3,
    .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm8)) (.avx (.ymm .mm15))
      (.mem (mem (some .rbp) none 0)))),
  ("{vex3} vmovdqu %ymm15,8(%r13,%r12,4)", v3,
    .avx .W64 .W256 (.vmovdqu (.mem (mem (some .r13) (some (.r12, .W32)) 8))
      (.avx (.ymm .mm15)))),
  ("{vex3} vmovups %xmm9,%xmm14", v3,
    .avx .W64 .W128 (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm .mm9)))),
  ("{vex3} mulx %r11d,%r10d,%r9d", v3,
    .regular .W64 .W32 (.mulx (.low .r9 .W32) (.low .r10 .W32) (.reg (.low .r11 .W32)))),
  ("{vex3} mulx -64(%rax,%r8,2),%rbx,%r12", v3,
    .regular .W64 .W64 (.mulx (.low .r12 .W64) (.low .rbx .W64)
      (.mem (mem (some .rax) (some (.r8, .W16)) (-64))))),
  ("pshufd $-1,%xmm1,%xmm0", ({}, {}),
    .avx .W64 .W128 (.pshufd (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.int64 (-1)))),
  ("pshufd $-128,(%rsi),%xmm12", ({}, {}),
    .avx .W64 .W128 (.pshufd (.avx (.xmm .mm12)) (.mem (mem (some .rsi) none 0))
      (.int64 (-128))))]

#eval do
  for (t, h, i) in rows do
    IO.println s!"{t}|{(encodeAtX L0 0 h i).map hex |>.getD "none"}"
